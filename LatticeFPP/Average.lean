module

public import LatticeFPP.Mixture
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# From configuration counts to product probabilities
-/

open Finset Passage MeasureTheory Filter
open scoped Classical

noncomputable section

namespace LatticeFPP

variable {E : Type*} [Fintype E] [DecidableEq E] {s : Set (E → ℝ)} {a b : ℝ}

/-- Integrate the estimate for each fixed collection of remainders. -/
theorem average (Q : ℕ) [NeZero Q] (hs : MeasurableSet s)
    (h : ∀ u : E → ℝ, (∀ e, 0 ≤ u e) →
      a * mass ((univ : Finset (E → Fin Q)).filter fun x => fill x u ∈ s) ≤
      b * mass (univ : Finset (E → Fin Q))) :
    a * (uniforms E).real s ≤ b := by
  let μ := remainders E
  let f := fun x : E → Fin Q => (fill x ⁻¹' s).indicator (1 : (E → ℝ) → ℝ)
  let N := (Fintype.card (E → Fin Q) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hi : ∀ x ∈ (univ : Finset (E → Fin Q)), Integrable (f x) μ :=
    fun x _ => (integrable_const (1:ℝ)).indicator (hs.preimage (measurable_fill _))
  have hpoint : ∀ᵐ u ∂μ, a * (∑ x, f x u) ≤ b * N := by
    filter_upwards [remainders_nonneg E] with u hu
    have he : (∑ x, f x u) =
        mass ((univ : Finset (E → Fin Q)).filter fun x => fill x u ∈ s) := by
      rw [mass, ← sum_boole]
      apply sum_congr rfl
      intro x _
      by_cases hx : fill x u ∈ s
      · exact (Set.indicator_of_mem (show u ∈ fill x ⁻¹' s from hx) _).trans (ite_eq_left hx).symm
      · exact (Set.indicator_of_notMem (show u ∉ fill x ⁻¹' s from hx) _).trans (ite_eq_right hx).symm
    rw [he]
    have hc := h u hu
    rw [show mass (univ : Finset (E → Fin Q)) = N by rw [mass, card_univ]] at hc
    exact hc
  have hmean := integral_mono_ae ((integrable_finsetSum _ hi).const_mul a)
    (integrable_const (b*N)) hpoint
  have hsum : ∑ x, ∫ u, f x u ∂μ = N * (uniforms E).real s := by
    rw [show N * (uniforms E).real s = _ from (sum_probability Q hs).symm]
    exact sum_congr rfl fun x _ => integral_indicator_one (hs.preimage (measurable_fill x))
  rw [integral_const_mul, integral_finsetSum _ hi, hsum,
    integral_const, probReal_univ, one_smul] at hmean
  apply le_of_mul_le_mul_right _ hN
  linarith only [hmean]

/-- Uniform product weights in the actual lattice box. -/
theorem box_power (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin d) (Q : ℕ) [NeZero Q], (4 * (2*d))^2 ≤ Q → ∀ v : ℝ,
    (n : ℝ) ^ exponent (d+1) * (uniforms (Sym2 (Box d n))).real
      {w | |boxTime i n w - v| ≤ (n : ℝ) ^ exponent (d+1)} ≤ factor d Q := by
  filter_upwards [offset_bound d hd] with n h
  intro i Q _ hQ v
  have hm : Measurable (fun w => |boxTime i n w - v|) :=
    continuous_abs.measurable.comp ((measurable_boxTime i n).sub_const v)
  refine average Q (measurableSet_le hm measurable_const) ?_
  intro u hu
  exact same_count (h i Q hQ u hu v)

end LatticeFPP
