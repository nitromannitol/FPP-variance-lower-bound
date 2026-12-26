module

public import Passage.Product
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Extending a change across a cut

An output in the first child may be used as it stands, or extended by
several possible fillings. The degree bounds for these extensions and
preservation of compatible suffixes control the image of the popular states.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω L Ξ I Υ : Type*}

/-- A counting estimate for extensions with a bound on the mean number of
choices and a pointwise bound on the number of preimages. -/
theorem count_extensions (s t : Finset Ω) (post : Ω → Finset Ω)
    {α K : ℝ} (ha : 0 < α)
    (hforward : α * mass s ≤ ∑ x ∈ s, mass (post x))
    (hback : ∀ y ∈ t, mass (s.filter fun x => y ∈ post x) ≤ K * α)
    (hsub : ∀ x ∈ s, post x ⊆ t) :
    mass s ≤ K * mass t := by
  have heq : ∀ x ∈ s, post x = t.filter (fun y => y ∈ post x) := by
    intro x hx
    ext y
    exact ⟨fun hy => mem_filter.mpr ⟨hsub x hx hy, hy⟩, fun h => (mem_filter.mp h).2⟩
  apply le_of_mul_le_mul_left _ ha
  calc
    _ ≤ ∑ x ∈ s, mass (post x) := hforward
    _ = ∑ x ∈ s, mass (t.filter fun y => y ∈ post x) :=
      sum_congr rfl (fun x hx => congrArg mass (heq x hx))
    _ = ∑ y ∈ t, mass (s.filter fun x => y ∈ post x) := by
      convert sum_mass_filter s t (fun x y => y ∈ post x) using 1
      all_goals
        refine sum_congr rfl fun _ _ => congrArg mass ?_
        ext z
        simp only [mem_filter]
    _ ≤ ∑ _ ∈ t, K * α := sum_le_sum hback
    _ = α * (K * mass t) := by rw [sum_mass_const, mul_comm, mul_comm K α, mul_assoc]

namespace Markers

variable {a : Markers X Ω I} {c : Cut Ω L Ξ} {o : View X Ω L}
    {u : Finset X} {v s : Finset Ω} {m κ α : ℝ}

/-- One relaxed visit is charged by a finite collection of allowed locations. -/
theorem cost_of_visits [Fintype Ω] (hm : 0 < m) (hκ : 0 ≤ κ) (hc : c.Cap o u m)
    (hcover : ∀ i ∈ a.labels, ∃ P : Finset L, P.Nonempty ∧ (∀ p ∈ P, c.allowed p) ∧
      ∀ x ∈ u, a.covers i x → mass P ≤ κ * mass (P.filter (o.sees x))) :
    a.Cost c o u m κ := by
  intro ξ i hi
  obtain ⟨P, hp, ha, h⟩ := hcover i hi
  let A := (c.states o u ξ).filter (a.covers i)
  have hl : ∀ x ∈ A, mass P ≤ κ * mass (P.filter (o.sees x)) := by
    intro x hx
    obtain ⟨hs, hx'⟩ := mem_filter.mp hx
    exact h x (Cut.mem_states.mp hs).1 hx'
  have hr : ∀ p ∈ P, m * mass (A.filter (fun x => o.sees x p)) ≤
      mass (c.fiber univ ξ) := by
    intro p hp'
    refine le_trans (mul_le_mul_of_nonneg_left (mass_mono ?_) hm.le) (hc p (ha p hp') ξ)
    intro x hx
    obtain ⟨hxa, hxp⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hxa).1, hxp⟩
  have hl' := sum_le_sum hl
  rw [sum_mass_const, ← mul_sum, sum_mass_filter A P o.sees] at hl'
  have hr' := sum_le_sum hr
  rw [← mul_sum, sum_mass_const] at hr'
  apply le_of_mul_le_mul_left _ (mass_pos.mpr hp)
  change mass P * (m * mass A) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl' hm.le, mul_le_mul_of_nonneg_left hr' hκ]

variable [Fintype Ω]

/-- Control the left image directly from the local extension rule on suffixes. -/
theorem left_extensions {K : ℝ}
    (d : Split c Υ) (post : Ω → Finset Ω) (hm : 0 ≤ m) (ha : 0 < α)
    (hinj : Set.InjOn o.cfg ↑u)
    (hforward : α * mass s ≤ ∑ y ∈ s, mass (post y))
    (hback : ∀ z, mass (s.filter fun y => z ∈ post y) ≤ K * α)
    (hcopy : ∀ y ∈ s, ∀ z ∈ post y, ∃ x ∈ u.filter (c.popular o u m),
      ∃ i ∈ a.labels, d.tail z = d.tail (o.cfg x) ∧
        ∀ p, c.allowed p → o.sees x p →
          ∀ x' ∈ u, c.key (o.cfg x') = c.key (o.cfg x) → o.sees x' p →
          d.join z (o.cfg x') ∈ v ∧ a.forces i (d.join z (o.cfg x'))) :
    mass s ≤ K * mass (a.charged c v m) := by
  refine count_extensions _ _ post ha hforward (fun z _ => hback z) ?_
  intro y hy z hz
  obtain ⟨x, hx, i, hi, ht, h⟩ := hcopy y hy z hz
  obtain ⟨hxu, p, hp, hpx, hpop⟩ := mem_filter.mp hx
  have hcopies := d.copies hi hinj hxu hpx ht (h p hp hpx)
  exact charged_of_copies d.uniform hm hpop hcopies

end Markers

end Passage
