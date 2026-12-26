module

public import Passage.Targets
public import Passage.Product
public import Passage.Lists

@[expose] public section

/-!
# Local geometric hypotheses for the grouped comparison

All hypotheses on changes concern individual configurations and paths.
They are stated for unpriced changes. A price will be imposed later.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

/-- Ambient data for changes in groups of at least G. A marked configuration
has a designated path. The predicate near can allow a larger excess than
that of the designated path. -/
structure GroupData (X Ω P L : Type*) (G : ℕ) where
  hG : 2 ≤ G
  cfg : X → Ω
  path : X → P
  hit : P → L → Prop
  near : Ω → P → Prop
  axis : L → ℝ
  gap : ℝ
  hgap : 0 < gap
  T : Ω → ℝ
  price : Prices

namespace GroupData

variable {X Ω P L Ξ Υ : Type*} {G : ℕ} (g : GroupData X Ω P L G)

/-- What counts as a visit. -/
def view : View X Ω L := visitView g.cfg g.path g.hit

/-- Decrease in time with the indicated right witness. -/
def drop (z : X) (y : Ω) : ℝ := g.T (g.cfg z) - g.T y

/-- Markers used in the comparison, with their matching and forcing rules. -/
def markers (lists : Finset (Fin G → L)) : Markers X Ω (Fin G → L) :=
  listMarkers g.hG lists g.axis g.hit g.path g.near

/-- A priced change on the given block. -/
abbrev ask (B : Block X Ω L Ξ) (b : ℝ) (r : ℕ) :=
  g.price.ask g.cfg g.T B b r

/-- The different labels for the two operations at a common cut. -/
structure Window (B C : Block X Ω L Ξ) (Υ : Type*) where
  c : Cut Ω L Ξ
  ca : Cut Ω L Ξ
  hc : c ∈ B.cuts
  hca : ca ∈ B.cuts
  keys : ca.key = c.key
  split : Split c Υ
  refine : ∀ c' ∈ C.cuts, (∀ p, c'.allowed p → c.allowed p) ∧
    ∀ y z, c.key y = c.key z → c'.key y = c'.key z

/-- Geometric assumptions on three subblocks. Middle and right changes
are usable at the parent. An earlier change can be copied on suffixes
whose right states see a common location. A splice of paths at a shared
location preserves earlier visits on one side. The assignment lift
need only have the stated properties on edges of the later change. -/
structure Step (B A C D : Block X Ω L Ξ) (Υ : Type*) where
  hA : B.Child A
  hC : B.Child C
  hD : B.Child D
  win : Window B C Υ
  lists : Finset (Fin G → L)
  allowed : ∀ q ∈ lists, ∀ i, win.ca.allowed (q i)
  separated : ∀ q ∈ lists, ∀ i j, i < j → g.axis (q i) + g.gap ≤ g.axis (q j)
  middle : ∀ x, B.accepts x → ∀ z, B.accepts z → ∀ y, C.raw x z y → B.raw x z y
  right : ∀ x, B.accepts x → ∀ z, B.accepts z → ∀ y, D.raw x z y →
    B.raw x z y ∧ win.c.key (g.cfg x) = win.c.key y ∧
    ∃ π, g.near y π ∧ ∀ q ∈ lists, ∀ i, g.hit π (q i) → g.hit (g.path x) (q i)
  copy : ∀ x, B.accepts x → ∀ z, B.accepts z → ∀ y, A.raw x z y →
    ∃ q ∈ lists, win.split.tail y = win.split.tail (g.cfg z) ∧
    ∀ p, win.c.allowed p → g.hit (g.path z) p →
    ∀ z', B.accepts z' → win.c.key (g.cfg z') = win.c.key (g.cfg z) → g.hit (g.path z') p →
      let y' := win.split.join y (g.cfg z')
      B.raw x z' y' ∧ forced g.hit q (g.near y') ∧
        |g.drop z' y' - g.drop z y| ≤ g.price.margin
  splice : ∀ a, B.accepts a → ∀ z, B.accepts z → ∀ y, B.raw a z y →
    ∃ π, g.near y π ∧ ∀ x, B.accepts x → win.c.key (g.cfg x) = win.c.key y →
    ∀ q ∈ lists, ∀ k, g.hit π (q k) → g.hit (g.path x) (q k) →
      ∃ ρ, g.near y ρ ∧ ∀ w, g.axis w + g.gap ≤ g.axis (q k) →
        g.hit ρ w → g.hit (g.path x) w
  lift : Edge X Ω → X
  inherit : ∀ e, B.accepts e.left → B.accepts e.right → D.raw e.left e.right e.out →
    g.cfg (lift e) = e.out ∧ C.accepts (lift e) ∧
    ∀ c ∈ C.cuts, c.key (g.cfg e.left) = c.key (g.cfg (lift e)) ∧
      ∀ p, c.allowed p → g.hit (g.path (lift e)) p → g.hit (g.path e.left) p
  combine : ∀ e, B.accepts e.left → B.accepts e.right → D.raw e.left e.right e.out →
    ∀ e', B.accepts e'.left → B.accepts e'.right → D.raw e'.left e'.right e'.out →
    ∀ y, C.raw (lift e) (lift e') y → g.drop e'.right y ≤ g.price.top → B.raw e.left e'.right y

end GroupData

end Passage
