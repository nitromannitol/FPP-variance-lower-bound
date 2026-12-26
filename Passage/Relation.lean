module

public import Passage.Markers

@[expose] public section

/-!
# Relations with two witnesses

An input is marked with a path. The left witness and right witness for an
output are allowed to differ. A copy on the left of a cut transfers
distinct completions to distinct completions at a new prefix. A change on
the right preserves the observations of its left witness.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

/-- A relation between a pair of marked inputs and an output configuration. -/
abbrev Link (X Ω : Type*) := X → X → Ω → Prop

variable {X Ω L Ξ I : Type*}

namespace Link

variable [Fintype Ω]

/-- Distinct configurations attainable using witnesses from the given sets. -/
def reach (r : Link X Ω) (l u : Finset X) : Finset Ω :=
  univ.filter fun y => ∃ x ∈ l, ∃ z ∈ u, r x z y

/-- Full image using both witnesses from the same set. -/
def outputs (r : Link X Ω) (u : Finset X) : Finset Ω := r.reach u u

variable {r r' : Link X Ω} {u u' l : Finset X} {y : Ω}

@[simp] theorem mem_reach : y ∈ r.reach l u ↔ ∃ x ∈ l, ∃ z ∈ u, r x z y := by
  simp only [reach, mem_filter, mem_univ, true_and]

@[simp] theorem mem_outputs : y ∈ r.outputs u ↔ ∃ x ∈ u, ∃ z ∈ u, r x z y :=
  mem_reach

theorem outputs_sub_reach (h : u' ⊆ u) : r.outputs u' ⊆ r.reach u' u := by
  intro y hy
  obtain ⟨x, hx, z, hz, hr⟩ := mem_outputs.mp hy
  exact mem_reach.mpr ⟨x, hx, z, h hz, hr⟩

theorem outputs_subset (h : u' ⊆ u)
    (hr : ∀ x ∈ u, ∀ z ∈ u, ∀ y, r' x z y → r x z y) :
    r'.outputs u' ⊆ r.outputs u := by
  intro y hy
  obtain ⟨x, hx, z, hz, hy'⟩ := mem_outputs.mp hy
  exact mem_outputs.mpr ⟨x, h hx, z, h hz, hr _ (h hx) _ (h hz) _ hy'⟩

end Link

namespace Markers

/-- The same change on all admissible suffixes for a right witness.
The map need only be injective on the relevant completions. -/
def Copies (a : Markers X Ω I) (c : Cut Ω L Ξ) (o : View X Ω L)
    (u : Finset X) (v : Finset Ω) (z : X) (p : L) (y : Ω) : Prop :=
  ∃ i ∈ a.labels, a.forces i y ∧ y ∈ v ∧
    ∃ f : X → Ω, Set.InjOn f ↑(c.atPoint o u (c.key (o.cfg z)) p) ∧
      ∀ x ∈ c.atPoint o u (c.key (o.cfg z)) p, f x ∈ a.sectionOut c v (c.key y) i

variable [Fintype Ω]

/-- Every nonempty prefix class has the same size. -/
def UniformCut (c : Cut Ω L Ξ) : Prop :=
  ∀ y z, mass (c.fiber univ (c.key y)) = mass (c.fiber univ (c.key z))

variable {a : Markers X Ω I} {c : Cut Ω L Ξ} {o : View X Ω L} {u : Finset X}
    {v : Finset Ω} {z : X} {y : Ω} {m : ℝ} {p : L} {r r' : Link X Ω}

theorem charged_of_copies (hc : UniformCut c) (hm : 0 ≤ m)
    (hpop : mass (c.fiber univ (c.key (o.cfg z))) <
      m * mass (c.atPoint o u (c.key (o.cfg z)) p))
    (h : a.Copies c o u v z p y) : y ∈ a.charged c v m := by
  obtain ⟨i, hi, hforce, hy, f, hinj, hf⟩ := h
  refine mem_charged.mpr ⟨hy, i, mem_eligible.mpr ⟨hi, ?_⟩, hforce⟩
  rw [hc y (o.cfg z)]
  exact hpop.trans_le (mul_le_mul_of_nonneg_left (mass_inject f hf hinj) hm)

/-- When changes in the first child transfer directly, its image is already charged. -/
theorem left_inclusion (hc : UniformCut c) (hm : 0 ≤ m)
    (hcopy : ∀ x ∈ u, ∀ z ∈ u, ∀ y, r' x z y →
      ∀ p, c.allowed p → o.sees z p → a.Copies c o u (r.outputs u) z p y) :
    r'.outputs (u.filter (c.popular o u m)) ⊆ a.charged c (r.outputs u) m := by
  intro y hy
  obtain ⟨x, hx, z, hz, hlink⟩ := Link.mem_outputs.mp hy
  obtain ⟨hzu, p, hp, hzp, hpop⟩ := mem_filter.mp hz
  exact charged_of_copies hc hm hpop (hcopy x (mem_filter.mp hx).1 z hzu y hlink p hp hzp)

/-- A change to the right of the cut from an unaffected left state avoids every charge. -/
theorem right_inclusion
    (hkeep : ∀ x ∈ u, ∀ z ∈ u, ∀ y, r' x z y →
      r x z y ∧ c.key (o.cfg x) = c.key y ∧
      ∀ i ∈ a.labels, a.forces i y → a.matchesPath i x) (m : ℝ) :
    r'.outputs (u \ a.affected c o u (r.outputs u) m) ⊆
      r.outputs u \ a.charged c (r.outputs u) m := by
  intro y hy
  obtain ⟨x, hx, z, hz, hlink⟩ := Link.mem_outputs.mp hy
  obtain ⟨hxu, hnon⟩ := mem_sdiff.mp hx
  have hzu := (mem_sdiff.mp hz).1
  obtain ⟨hr, hkey, hf⟩ := hkeep x hxu z hzu y hlink
  refine mem_sdiff.mpr ⟨Link.mem_outputs.mpr ⟨x, hxu, z, hzu, hr⟩, ?_⟩
  intro h
  obtain ⟨-, i, hi, hforce⟩ := mem_charged.mp h
  apply hnon
  refine mem_affected.mpr ⟨hxu, i, ?_, hf i (mem_eligible.mp hi).1 hforce⟩
  rw [hkey]
  exact hi

end Markers

end Passage
