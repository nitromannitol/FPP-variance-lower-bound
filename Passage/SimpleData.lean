module

public import Passage.GroupedData
public import Passage.Insertions
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Local hypotheses with a prescribed number of patches

The family F h uses a block with exactly h changes. Its acceptance rule
can already reserve h slots for these changes. The middle and right
children have the same prescription. The earlier one uses one fewer
patch, followed by an insertion in the strip.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage.Simple

variable {X Ω L Ξ Υ : Type*} [Fintype Ω] {o : View X Ω L} {c : Insertion}
  {B A C D : Block X Ω L Ξ}

/-- A single regular insertion yields a permitted unit change forcing the location. -/
def UnitRule (o : View X Ω L) (c : Insertion) (B : Block X Ω L Ξ) : Prop :=
  ∃ a : Strip o B c, ∀ j ∈ a.domain, ∀ x, B.accepts x →
    ∀ z ∈ (a.plane j).post x (o.cfg x),
      B.raw x x z ∧ (a.plane j).forces ((a.plane j).loc x) z

/-- A spatial step without reducing the number of patches by half. -/
structure Step (o : View X Ω L) (c : Insertion) (B A C D : Block X Ω L Ξ) (Υ : Type*) where
  hA : B.Child A
  hC : B.Child C
  hD : B.Child D
  win : GroupData.Window B C Υ
  strip : Strip o B c
  allow : ∀ j ∈ strip.domain, ∀ q ∈ (strip.plane j).labels, win.ca.allowed q
  observe : ∀ x, B.accepts x → ∃ p, win.c.allowed p ∧ o.sees x p
  middle : ∀ x, B.accepts x → ∀ z, B.accepts z → ∀ y, C.raw x z y → B.raw x z y
  right : ∀ x, B.accepts x → ∀ z, B.accepts z → ∀ y, D.raw x z y →
    B.raw x z y ∧ win.c.key (o.cfg x) = win.c.key y ∧
    ∀ j ∈ strip.domain, (strip.plane j).loc x ∈ (strip.plane j).hits y
  extend : ∀ x, B.accepts x → ∀ z, B.accepts z → ∀ y, A.raw x z y →
    ∀ j ∈ strip.domain, ∀ w ∈ (strip.plane j).post z y,
      win.split.tail w = win.split.tail (o.cfg z) ∧
      ∀ p, win.c.allowed p → o.sees z p →
      ∀ z', B.accepts z' → win.c.key (o.cfg z') = win.c.key (o.cfg z) → o.sees z' p →
        let w' := win.split.join w (o.cfg z')
        B.raw x z' w' ∧ (strip.plane j).forces ((strip.plane j).loc z) w'

/-- The two parts of a change are made in spatially separated children.
The second relation acts on assigned states produced by the first. -/
structure Composition (o : View X Ω L) (B C D : Block X Ω L Ξ) where
  hD : B.Child D
  depth : C.depth = B.depth + 1
  cuts : C.cuts ⊆ B.cuts
  lift : Edge X Ω → X
  inherit : ∀ e, B.accepts e.left → B.accepts e.right → D.raw e.left e.right e.out →
    o.cfg (lift e) = e.out ∧ C.accepts (lift e) ∧
    ∀ c ∈ C.cuts, c.key (o.cfg e.left) = c.key (o.cfg (lift e)) ∧
      ∀ p, c.allowed p → o.sees (lift e) p → o.sees e.left p
  combine : ∀ e, B.accepts e.left → B.accepts e.right → D.raw e.left e.right e.out →
    ∀ e', B.accepts e'.left → B.accepts e'.right → D.raw e'.left e'.right e'.out →
    ∀ y, C.raw (lift e) (lift e') y → B.raw e.left e'.right y

/-- The elementary geometry of the simple scheme up to depth J. -/
structure Scheme (o : View X Ω L) (c : Insertion) (Ξ Υ : Type*) (N : ℝ) (J : ℕ) where
  F : ℕ → Set (Block X Ω L Ξ)
  positive : ∀ h, ∀ B ∈ F h, 0 < h
  cover : ∀ h, ∀ B ∈ F h, B.Covered o N
  unit : ∀ B ∈ F 1, UnitRule o c B
  step : ∀ h, 2 ≤ h → ∀ B ∈ F h, B.depth < J →
    ∃ A ∈ F (h - 1), ∃ C ∈ F h, ∃ D ∈ F h, Nonempty (Step o c B A C D Υ)
  split : ∀ h, 2 ≤ h → ∀ B ∈ F h, B.depth < J →
    ∃ D ∈ F (h / 2), ∃ C ∈ F (h - h / 2), Nonempty (Composition o B C D)

/-- Every extension forces a visit to its centre already for the original suffix. -/
theorem Step.force_self (s : Step o c B A C D Υ)
    {x z : X} {y w : Ω} (hx : B.accepts x) (hz : B.accepts z) (hy : A.raw x z y)
    {j : ℕ} (hj : j ∈ s.strip.domain) (hw : w ∈ (s.strip.plane j).post z y) :
    (s.strip.plane j).forces ((s.strip.plane j).loc z) w := by
  obtain ⟨p, hp, hsee⟩ := s.observe z hz
  obtain ⟨htail, h⟩ := s.extend x hx z hz y hy j hj w hw
  have h' := (h p hp hsee z hz rfl hsee).2
  rw [s.win.split.join_same htail] at h'
  exact h'

/-- A shorter prescription does not increase the rank. A half prescription
strictly reduces it even in the odd case. -/
theorem smaller_rank {h : ℕ} (hh : 2 ≤ h) :
    Nat.clog 2 (h / 2) < Nat.clog 2 h ∧ Nat.clog 2 (h - h / 2) < Nat.clog 2 h := by
  have hpos := Nat.clog_pos (by decide : 1 < 2) hh
  have hle := Nat.le_pow_clog (by decide : 1 < 2) h
  generalize Nat.clog 2 h = k at *
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ] at hle
    exact ⟨Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (by omega)),
      Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (by omega))⟩

end Passage.Simple
