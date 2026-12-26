module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Intervals for controlling decreases in time

The width coefficient may depend on the total size of the ambient problem.
The individual bin of one change determines the target for the other change.
-/

namespace Passage

noncomputable section

/-- Width with all factors independent of the target in the coefficient. -/
def width (W b : ℝ) : ℝ := W * b ^ (1 / 6 : ℝ)

/-- Acceptable time decreases at step i. -/
def band (W P : ℝ) (i : ℕ) (b s : ℝ) : Prop :=
  b + i * P ≤ s ∧ s ≤ b + width W b - i * P

/-- A common remaining target for one bin of the first decrease. -/
def residual (b₀ W b : ℝ) (j : Fin 16) : ℝ :=
  max (b / 2 - j.val * width W b / 16) (b₀ / 16 ^ 6)

variable {W P b b₀ s t z : ℝ} {i : ℕ}

theorem band_of_close (h : band W P (i + 1) b s) (hclose : |t - s| ≤ P) :
    band W P i b t := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
  unfold band at h
  rw [Nat.cast_add, Nat.cast_one] at h
  constructor <;> linarith only [h.1, h.2, hlo, hhi]

theorem width_shrink (hw : 0 ≤ W) (hz : 0 ≤ z) (hb : z ≤ b / 2) :
    width W z ≤ 891 / 1000 * width W b := by
  have hpow : ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ≤ 891 / 1000 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)
      (by norm_num) (by decide : (6 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hb' : 0 ≤ b := by linarith only [hz, hb]
  have hle := Real.rpow_le_rpow hz hb (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [div_eq_inv_mul b 2, ← one_div, Real.mul_rpow (by norm_num) hb'] at hle
  unfold width
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hle.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hb' _))) hw

theorem width_floor (hw : 0 ≤ W) (hz : 0 ≤ b₀) (hb : b₀ ≤ b) :
    width W (b₀ / 16 ^ 6) ≤ width W b / 16 := by
  have hpow : ((1 / 16 ^ 6 : ℝ) ^ (1 / 6 : ℝ)) = 1 / 16 := by
    rw [← one_pow 6 (M := ℝ), ← div_pow, ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  unfold width
  rw [div_eq_inv_mul, ← one_div, Real.mul_rpow (by norm_num) hz, hpow]
  have hle := Real.rpow_le_rpow hz hb (by norm_num : (0 : ℝ) ≤ 1 / 6)
  linarith only [mul_le_mul_of_nonneg_left hle hw]

theorem residual_bounds (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hw : 0 ≤ W) (j : Fin 16) :
    b₀ / 16 ^ 6 ≤ residual b₀ W b j ∧ residual b₀ W b j ≤ b / 2 := by
  have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val)
    (mul_nonneg hw (Real.rpow_nonneg (hb₀.trans hb) (1 / 6 : ℝ)))
  refine ⟨le_max_right _ _, max_le ?_ ?_⟩
  · unfold width
    linarith only [hpos]
  · linarith only [hb₀, hb]

/-- The binning covers the full width of the half target. -/
theorem exists_bin (hw : 0 < width W b) (hds : 0 ≤ s - b / 2) (hlt : s - b / 2 < width W b) :
    ∃ j : Fin 16, j.val * width W b ≤ (s - b / 2) * 16 ∧
      (s - b / 2) * 16 < (j.val + 1 : ℝ) * width W b := by
  let r := (s - b / 2) * 16 / width W b
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hds (by norm_num)) hw.le
  have hr' : r < ((16 : ℕ) : ℝ) := by
    apply (div_lt_iff₀ hw).mpr
    norm_num
    linarith only [hlt]
  exact ⟨⟨⌊r⌋₊, (Nat.floor_lt hr).mpr hr'⟩, (le_div_iff₀ hw).mp (Nat.floor_le hr),
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one r)⟩

/-- The clipped case needs an estimate on the residual width in place of
the estimate on the excess above the target coming from the upper bin edge. -/
theorem residual_sum (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hw : 0 ≤ W)
    (hwide : 0 < width W b) (hs : s ≤ b / 2 + width W (b / 2))
    (j : Fin 16) (hu : (s - b / 2) * 16 < (j.val + 1 : ℝ) * width W b) :
    s + residual b₀ W b j + width W (residual b₀ W b j) ≤ b + width W b := by
  obtain ⟨hlb, hub⟩ := residual_bounds hb₀.le hb hw j
  have hnon : 0 ≤ residual b₀ W b j :=
    le_trans (by linarith only [hb₀] : 0 ≤ b₀ / 16 ^ 6) hlb
  have he : residual b₀ W b j = b / 2 - j.val * width W b / 16 ∨
      residual b₀ W b j = b₀ / 16 ^ 6 := max_choice _ _
  rcases he with hnorm | hclip
  · have hwres := width_shrink hw hnon hub
    linarith only [hnorm, hu, hwres, hwide]
  · have hwres : width W (residual b₀ W b j) ≤ width W b / 16 := by
      rw [hclip]
      exact width_floor hw hb₀.le hb
    have hsm := width_shrink hw (by linarith only [hb₀, hb] : 0 ≤ b / 2) le_rfl
    linarith only [hs, hub, hwres, hsm, hwide]

/-- Sixteen bins suffice for every target. Every decrease in one bin works
with every admissible second decrease for the corresponding residual target. -/
theorem split_band (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hw : 0 < W)
    (hp : 0 ≤ P) (h : band W P (i + 1) (b / 2) s) :
    ∃ j : Fin 16, ∀ t, band W P (i + 1) (residual b₀ W b j) t → band W P i b (s + t) := by
  have hw' : 0 < width W b := mul_pos hw (Real.rpow_pos_of_pos (hb₀.trans_le hb) _)
  have hsm := width_shrink hw.le (by linarith only [hb₀, hb] : 0 ≤ b / 2) le_rfl
  have hm : 0 ≤ ((i + 1 : ℕ) : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hp
  have hds : 0 ≤ s - b / 2 := by linarith only [h.1, hm]
  have hlt : s - b / 2 < width W b := by linarith only [h.2, hm, hsm, hw']
  obtain ⟨j, hl, hu⟩ := exists_bin hw' hds hlt
  have hlow : b ≤ s + residual b₀ W b j := by
    have he : b / 2 - j.val * width W b / 16 ≤ residual b₀ W b j := le_max_left _ _
    linarith only [hl, he]
  have hhigh := residual_sum hb₀ hb hw.le hw' (s := s) (by linarith only [h.2, hm]) j hu
  refine ⟨j, fun t ht => ?_⟩
  unfold band at ht
  rw [Nat.cast_add, Nat.cast_one] at ht
  constructor
  · linarith only [hlow, ht.1, hp]
  · linarith only [hhigh, ht.2, hp]

end

end Passage
