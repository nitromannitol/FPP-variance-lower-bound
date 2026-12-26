module

public import Passage.Composition
public import Passage.Descent

@[expose] public section

/-!
# Families of marked inputs and their numerical observations

A region specifies which marks can be used at a block, the prefix observations
available there and the modifications with two witnesses. Regions can also
record a smaller prescribed decrease on the same block.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

/-- A block and its prescription, through their action on marked configurations. -/
structure Region (X Ω L Ξ : Type*) where
  /-- Depth of the block in the subdivision. -/
  depth : ℕ
  /-- Number of target reductions still available. -/
  rank : ℕ
  /-- Allowed marks, including the location of the endpoint of the designated path. -/
  accepts : X → Prop
  /-- Cuts at which to bound completions. -/
  cuts : Set (Cut Ω L Ξ)
  /-- Outputs allowed by the prescription, from two witnesses. -/
  change : Link X Ω

namespace Region

variable {X Ω L Ξ : Type*} {b a : Region X Ω L Ξ}
    {o : View X Ω L} {u u' : Finset X} {m : ℝ}

/-- An ordinary child allows the previous marks and observes fewer cuts. -/
def Child (b a : Region X Ω L Ξ) : Prop :=
  a.depth = b.depth + 1 ∧ a.rank ≤ b.rank ∧ a.cuts ⊆ b.cuts ∧
    ∀ x, b.accepts x → a.accepts x

/-- One accepted path per underlying configuration present. -/
def Admissible (b : Region X Ω L Ξ) (o : View X Ω L) (u : Finset X) : Prop :=
  Set.InjOn o.cfg ↑u ∧ ∀ x ∈ u, b.accepts x

theorem Admissible.restrict (h : b.Admissible o u) (ha : b.Child a) (hu : u' ⊆ u) :
    a.Admissible o u' :=
  ⟨h.1.mono hu, fun x hx => ha.2.2.2 x (h.2 x (hu hx))⟩

variable [Fintype Ω] {F : Set (Region X Ω L Ξ)}

/-- The bound on marked completions at every cut of a block. -/
def Bound (b : Region X Ω L Ξ) (o : View X Ω L) (u : Finset X) (m : ℝ) : Prop :=
  ∀ c ∈ b.cuts, c.Cap o u m

/-- The numerical observations corresponding to this marked set. -/
def stage (b : Region X Ω L Ξ) (u : Finset X) (m : ℝ) : Stage :=
  ⟨b.depth, b.rank, m, mass u, mass (b.change.outputs u)⟩

/-- The set of all numerical observations attainable with admissible marked sets. -/
def records (o : View X Ω L) (F : Set (Region X Ω L Ξ)) : Set Stage :=
  {p | ∃ b ∈ F, ∃ u m, b.Admissible o u ∧ b.Bound o u m ∧ 0 < m ∧ p = b.stage u m}

theorem stage_mem (hb : b ∈ F) (ha : b.Admissible o u) (hc : b.Bound o u m)
    (hm : 0 < m) : b.stage u m ∈ records o F :=
  ⟨b, hb, u, m, ha, hc, hm, rfl⟩

theorem initial (hb : b ∈ F) (h : b.Admissible o u) : b.stage u 1 ∈ records o F :=
  stage_mem hb h (fun c _ => Cut.cap_one h.1 c) zero_lt_one

theorem Bound.restrict (h : b.Bound o u m) (hm : 0 ≤ m) (ha : b.Child a) (hu : u' ⊆ u) :
    a.Bound o u' m :=
  fun c hc => (h c (ha.2.2.1 hc)).restrict hm hu

/-- Restricting the old family gives a valid numerical record for a child. -/
theorem record_subset (ha : a ∈ F) (hchild : b.Child a) (h : b.Admissible o u)
    (hb : b.Bound o u m) (hm : 0 < m) (hu : u' ⊆ u) : a.stage u' m ∈ records o F :=
  stage_mem ha (h.restrict hchild hu) (hb.restrict hm.le hchild hu) hm

variable [Fintype Ξ]

/-- A single strong cut for the middle child suffices for all of its later tests. -/
theorem improve_bound (hm : 0 ≤ m) (c : Cut Ω L Ξ)
    (hcoarse : ∀ c' ∈ a.cuts, (∀ p, c'.allowed p → c.allowed p) ∧
      ∀ y z, c.key y = c.key z → c'.key y = c'.key z) :
    a.Bound o (u \ u.filter (c.popular o u m)) m := by
  have h : c.Cap o (u \ u.filter (c.popular o u m)) m := by
    apply Cut.cap_of_not_popular hm sdiff_subset
    intro x hx hp
    obtain ⟨hxu, hno⟩ := mem_sdiff.mp hx
    exact hno (mem_filter.mpr ⟨hxu, hp⟩)
  exact fun c' hc' => h.coarsen (hcoarse c' hc').1 (hcoarse c' hc').2

/-- Bounding the number of locations on one plane bounds every potential at that block. -/
theorem record_bound {p : Stage} {cap : ℝ} (hp : p ∈ records o F)
    (hcover : ∀ b ∈ F, ∃ c ∈ b.cuts, ∃ t : Finset L, mass t ≤ cap ∧
      (∀ l ∈ t, c.allowed l) ∧ ∀ x, b.accepts x → ∃ l ∈ t, o.sees x l) :
    p.m * p.u ≤ cap * mass (univ : Finset Ω) ∧ 0 ≤ p.v := by
  obtain ⟨b, hb, u, m, ha, h, hm, rfl⟩ := hp
  obtain ⟨c, hc, t, ht, ht', hobs⟩ := hcover b hb
  have h1 := (h c hc).total hm.le t ht' (fun x hx => hobs x (ha.2 x hx))
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right ht (mass_nonneg _)), mass_nonneg _⟩

end Region

end Passage
