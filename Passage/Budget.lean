module

public import Passage.Trial

@[expose] public section

/-!
# Accounting for reductions

Every reduction uses one unit of a natural rank. It resets the slack to
one. A uniform bound on the allowed slack is needed only at rank zero.
-/

noncomputable section

namespace Passage

/-- Loss allowed in the potential on a reduction step. -/
def loss (K D : ℕ) (R : ℝ) : ℝ := 64 / R * (256 / R) ^ degree K D

/-- A reduction also forgoes one ordinary gain. -/
def fee (K D : ℕ) (R : ℝ) : ℝ := gain D * loss K D R

variable {K D J k j : ℕ} {R S m u v s u' : ℝ}

theorem slack_base (hr : 0 < R) (hr' : R ≤ 1) : 1 ≤ 256 / R := by
  rw [le_div_iff₀ hr]
  linarith only [hr']

theorem loss_one_le (K D : ℕ) (hr : 0 < R) (hr' : R ≤ 1) : 1 ≤ loss K D R := by
  refine one_le_mul_of_one_le_of_one_le (b := (256 / R) ^ degree K D)
    ?_ (one_le_pow₀ (slack_base hr hr'))
  rw [le_div_iff₀ hr]
  linarith only [hr']

theorem fee_one_le (K D : ℕ) (hr : 0 < R) (hr' : R ≤ 1) : 1 ≤ fee K D R :=
  one_le_mul_of_one_le_of_one_le (gain_one_le D) (loss_one_le K D hr hr')

theorem reduction_test (hr : 0 < R) (hv : 0 ≤ v)
    (h : (1 + s) * v ≤ R * u) (hs : 128 ≤ R * s) :
    128 * v ≤ R ^ 2 * u := by
  linarith only [mul_le_mul_of_nonneg_right hs hv, mul_le_mul_of_nonneg_left h hr.le,
    mul_nonneg hr.le hv]

theorem reduction_loss (K D : ℕ) (hm : 0 ≤ m) (hu : 0 ≤ u) (hr : 0 < R)
    (hs : 0 ≤ s) (hb : s ≤ 256 / R) (hsize : R * u ≤ 64 * u') :
    potential K D m u s ≤ loss K D R * potential K D m u' 1 := by
  have hu' : u ≤ 64 / R * u' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm u R]
    exact hsize
  have hpow := pow_le_pow_left₀ hs hb (degree K D)
  have ht := mul_le_mul hu' hpow (pow_nonneg hs _) (hu.trans hu')
  unfold loss potential
  rw [one_pow]
  linarith only [mul_le_mul_of_nonneg_left ht hm]

theorem ordinary_limit (hr : 0 < R) (hr' : R ≤ 1) (hs : R * s < 128) :
    3 / 2 * s + 1 ≤ 256 / R := by
  rw [le_div_iff₀ hr]
  linarith only [hs, hr']

theorem terminal_limit (hu : 0 < u) (hs : 0 < s) (hr' : R ≤ 1) (hS : 0 ≤ S)
    (hv : (1 + s) * v ≤ R * u) (hfloor : 4 * u ≤ S * v) :
    3 / 2 * s + 1 ≤ S := by
  apply le_of_mul_le_mul_left _ hu
  have h := mul_le_mul_of_nonneg_left hfloor (show 0 ≤ 1 + s by positivity)
  have h' := mul_le_mul_of_nonneg_left (hv.trans (mul_le_of_le_one_left hu.le hr')) hS
  linarith only [h, h', mul_pos hu hs, hu]

variable {P P' U : ℝ} {k' k₀ : ℕ}

theorem after_ordinary (hr : 0 < R) (hr' : R ≤ 1) (hu : 0 ≤ U)
    (hold : gain D ^ j * U * fee K D R ^ k ≤ P * fee K D R ^ k₀)
    (hgain : gain D * P ≤ P') (hk : k' ≤ k) :
    gain D ^ (j + 1) * U * fee K D R ^ k' ≤ P' * fee K D R ^ k₀ := by
  have hfee := fee_one_le K D hr hr'
  have hg := gain_pos D
  have hf : 0 < fee K D R := zero_lt_one.trans_le hfee
  calc
    _ ≤ gain D ^ (j + 1) * U * fee K D R ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hfee hk) (by positivity)
    _ = gain D * (gain D ^ j * U * fee K D R ^ k) := by rw [pow_succ']; ring
    _ ≤ gain D * (P * fee K D R ^ k₀) := mul_le_mul_of_nonneg_left hold hg.le
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hgain (by positivity)

theorem after_reduction (hr : 0 < R) (hr' : R ≤ 1) (hu : 0 ≤ U)
    (hold : gain D ^ j * U * fee K D R ^ k ≤ P * fee K D R ^ k₀)
    (hloss : P ≤ loss K D R * P') (hk : k' < k) :
    gain D ^ (j + 1) * U * fee K D R ^ k' ≤ P' * fee K D R ^ k₀ := by
  have hfee := fee_one_le K D hr hr'
  have hg := gain_pos D
  have hf : 0 < fee K D R := zero_lt_one.trans_le hfee
  have hll : 0 < loss K D R := zero_lt_one.trans_le (loss_one_le K D hr hr')
  apply le_of_mul_le_mul_left _ hll
  calc
    _ = gain D ^ j * U * fee K D R ^ (k' + 1) := by
      rw [pow_succ', pow_succ (fee K D R)]
      unfold fee
      ring
    _ ≤ gain D ^ j * U * fee K D R ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hfee hk) (by positivity)
    _ ≤ P * fee K D R ^ k₀ := hold
    _ ≤ loss K D R * P' * fee K D R ^ k₀ := mul_le_mul_of_nonneg_right hloss (by positivity)
    _ = _ := mul_assoc _ _ _

end Passage
