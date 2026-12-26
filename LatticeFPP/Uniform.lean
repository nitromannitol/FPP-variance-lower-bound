module

public import LatticeFPP.Offsets
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# Uniform edge weight as a mixture of digits

Write [1,2) as the disjoint union of Q equal half-open intervals.
The uniform law on each such interval is an affine image of the
uniform law on [0,1). Endpoints do not affect the law.
-/

open MeasureTheory
open scoped Classical ENNReal

noncomputable section

namespace LatticeFPP

/-- Uniform law for the remainder. -/
def remainderLaw : Measure ℝ := volume.restrict (Set.Ico 0 1)

/-- Uniform law on [1,2). -/
def uniform : Measure ℝ := volume.restrict (Set.Ico 1 2)

instance remainder_probability : IsProbabilityMeasure remainderLaw := by
  constructor
  rw [remainderLaw, Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  rw [uniform, Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

variable {Q : ℕ}

theorem measurable_digit (j : Fin Q) : Measurable (digit j) := by
  unfold digit
  fun_prop

def wall (Q k : ℕ) := ((Q:ℝ) + k) / Q

theorem digit_preimage [NeZero Q] (j : Fin Q) (s : Set ℝ) :
    remainderLaw (digit j ⁻¹' s) =
      (Q:ℝ≥0∞) * volume (s ∩ Set.Ico (wall Q j.val) (wall Q (j.val+1))) := by
  have hp : (0:ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hstrip : digit j ⁻¹' Set.Ico (wall Q j.val) (wall Q (j.val+1)) = Set.Ico 0 1 := by
    ext u
    rw [Set.mem_preimage, Set.mem_Ico, Set.mem_Ico, wall, wall, digit,
      div_le_div_iff_of_pos_right hp, div_lt_div_iff_of_pos_right hp, Nat.cast_add, Nat.cast_one]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  let t := s ∩ Set.Ico (wall Q j.val) (wall Q (j.val+1))
  have hpre : digit j ⁻¹' t =
      (fun x : ℝ => x + ((Q:ℝ) + j.val)) ⁻¹' ((fun x => x * (Q:ℝ)⁻¹) ⁻¹' t) := by
    ext x
    simp only [Set.mem_preimage, digit, div_eq_mul_inv, add_comm (Q:ℝ) x, add_assoc]
  rw [remainderLaw, Measure.restrict_apply' measurableSet_Ico, ← hstrip, ← Set.preimage_inter]
  change volume (digit j ⁻¹' t) = (Q:ℝ≥0∞) * volume t
  rw [hpre, measure_preimage_add_right, Real.volume_preimage_mul_right (inv_ne_zero hp.ne'),
    inv_inv, abs_of_pos hp, ENNReal.ofReal_natCast]

theorem wall_sum (Q : ℕ) [NeZero Q] {s : Set ℝ} (hs : MeasurableSet s) (m : ℕ) :
    ∑ j ∈ Finset.range m, volume (s ∩ Set.Ico (wall Q j) (wall Q (j+1))) =
      volume (s ∩ Set.Ico 1 (wall Q m)) := by
  have hp : (0:ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  induction m with
  | zero =>
    have hw : wall Q 0 = 1 := by rw [wall, Nat.cast_zero, add_zero, div_self hp.ne']
    simp [hw]
  | succ m ih =>
    have hl : 1 ≤ wall Q m := by
      rw [wall, le_div_iff₀ hp, one_mul]
      exact le_add_of_nonneg_right (Nat.cast_nonneg m)
    have hu : wall Q m ≤ wall Q (m+1) := by
      rw [wall, wall, div_le_div_iff_of_pos_right hp, Nat.cast_add, Nat.cast_one]
      linarith
    have hd : Disjoint (Set.Ico 1 (wall Q m)) (Set.Ico (wall Q m) (wall Q (m+1))) :=
      Set.Ico_disjoint_Ico.mpr ((min_le_left _ _).trans (le_max_right _ _))
    have ht : Disjoint (s ∩ Set.Ico 1 (wall Q m)) (s ∩ Set.Ico (wall Q m) (wall Q (m+1))) :=
      hd.mono Set.inter_subset_right Set.inter_subset_right
    rw [Finset.sum_range_succ, ih, ← measure_union ht (hs.inter measurableSet_Ico),
      ← Set.inter_union_distrib_left, Set.Ico_union_Ico_eq_Ico hl hu]

/-- The sum over the digit is Q times the desired probability. -/
theorem digit_sum (Q : ℕ) [NeZero Q] {s : Set ℝ} (hs : MeasurableSet s) :
    ∑ j : Fin Q, remainderLaw (digit j ⁻¹' s) = (Q:ℝ≥0∞) * uniform s := by
  have hp : (0:ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hw : wall Q Q = 2 := by rw [wall, div_eq_iff hp.ne']; ring
  simp_rw [digit_preimage]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun j => volume (s ∩ Set.Ico (wall Q j) (wall Q (j+1)))) Q,
    wall_sum Q hs, hw, uniform, Measure.restrict_apply hs]

end LatticeFPP
