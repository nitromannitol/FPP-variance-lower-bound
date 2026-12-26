module

public import LatticeFPP.Uniform

@[expose] public section

/-!
# Finite products of uniform edge weights

The product of the one-dimensional mixtures is an equal mixture indexed
by the full configurations. The proof checks the equality of measures on
measurable rectangles, then applies it to every measurable event.
-/

open Finset MeasureTheory
open scoped Classical ENNReal

noncomputable section

namespace LatticeFPP

variable {E : Type*} {Q : ℕ}

theorem measurable_fill (x : E → Fin Q) : Measurable (fill x) :=
  Measurable.of_eval (fun e => (measurable_digit _).comp (measurable_pi_apply e))

theorem fill_preimage (x : E → Fin Q) (s : E → Set ℝ) :
    fill x ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun e => digit (x e) ⁻¹' s e) := rfl

variable [Fintype E]

abbrev remainders (E : Type*) [Fintype E] := Measure.pi (fun _ : E => remainderLaw)
abbrev uniforms (E : Type*) [Fintype E] := Measure.pi (fun _ : E => uniform)

theorem remainders_nonneg (E : Type*) [Fintype E] :
    ∀ᵐ u ∂remainders E, ∀ e, 0 ≤ u e := by
  refine ae_all_iff.mpr (fun e => ?_)
  have ht : Filter.Tendsto (Function.eval e) (ae (remainders E)) (ae remainderLaw) :=
    Measure.tendsto_eval_ae_ae
  have hx : ∀ᵐ x ∂remainderLaw, x ∈ Set.Ico 0 1 := ae_restrict_mem measurableSet_Ico
  exact ht.eventually (hx.mono fun _ h => h.1)

variable [DecidableEq E] [NeZero Q]

theorem digit_config_count (E : Type*) [Fintype E] [DecidableEq E] (Q : ℕ) :
    (Fintype.card (E → Fin Q) : ℝ≥0∞) = (Q:ℝ≥0∞) ^ Fintype.card E := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem rectangle_sum (Q : ℕ) [NeZero Q] (s : E → Set ℝ) (hs : ∀ e, MeasurableSet (s e)) :
    ∑ x : E → Fin Q, ((remainders E).map (fill x)) (Set.pi Set.univ s) =
      (Fintype.card (E → Fin Q) : ℝ≥0∞) * ∏ e, uniform (s e) := by
  have hsets := MeasurableSet.univ_pi hs
  calc
    _ = ∑ x : E → Fin Q, ∏ e, remainderLaw (digit (x e) ⁻¹' s e) := by
      apply sum_congr rfl
      intro x _
      rw [Measure.map_apply (measurable_fill _) hsets, fill_preimage, remainders, Measure.pi_pi]
    _ = ∏ e, ∑ j : Fin Q, remainderLaw (digit j ⁻¹' s e) :=
      (Fintype.prod_sum (fun (e : E) (j : Fin Q) => remainderLaw (digit j ⁻¹' s e))).symm
    _ = ∏ e, ((Q:ℝ≥0∞) * uniform (s e)) :=
      prod_congr rfl (fun e _ => digit_sum Q (hs e))
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, digit_config_count]

theorem mixture (E : Type*) [Fintype E] [DecidableEq E] (Q : ℕ) [NeZero Q] :
    uniforms E = (Fintype.card (E → Fin Q) : ℝ≥0∞)⁻¹ •
      ∑ x : E → Fin Q, (remainders E).map (fill x) := by
  apply Measure.pi_eq
  intro s hs
  have hN : (Fintype.card (E → Fin Q) : ℝ≥0∞) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, rectangle_sum Q s hs]
  exact ENNReal.inv_mul_cancel_left hN (ENNReal.natCast_ne_top _)

/-- The sum over all digit configurations is the product probability
times the exact number of configurations. -/
theorem sum_probability (Q : ℕ) [NeZero Q] {s : Set (E → ℝ)} (hs : MeasurableSet s) :
    ∑ x : E → Fin Q, (remainders E).real (fill x ⁻¹' s) =
      (Fintype.card (E → Fin Q) : ℝ) * (uniforms E).real s := by
  let m := (Fintype.card (E → Fin Q) : ℝ≥0∞)
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h : ∑ x : E → Fin Q, remainders E (fill x ⁻¹' s) = m * uniforms E s := by
    rw [mixture E Q, Measure.smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hm (ENNReal.natCast_ne_top _), one_mul, Measure.finsetSum_apply]
    exact sum_congr rfl fun x _ => (Measure.map_apply (measurable_fill x) hs).symm
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ENNReal.toReal_mul] at he
  unfold m at he
  rw [ENNReal.toReal_natCast] at he
  exact he

end LatticeFPP
