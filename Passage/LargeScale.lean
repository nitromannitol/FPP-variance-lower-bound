module

public import Passage.Operations

@[expose] public section

/-!
# Polynomial costs are absorbed at all sufficiently large scales

The count of available fillings may vary with the scale. The comparison
cost K, the neighbourhood size κ and the simple target multiplier m stay fixed.
-/

open Filter

noncomputable section

namespace Passage

theorem eventual_power (k : ℕ) (C : ℝ) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ t : ℕ in atTop, C * (t : ℝ) ^ k ≤ a ^ t := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k ha).const_mul C
  rw [mul_zero] at h
  have hp : 0 < a := zero_lt_one.trans ha
  filter_upwards [h.eventually_le_const zero_lt_one] with t ht
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at ht
  exact ht

theorem clog_bound {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    (2 : ℝ) ^ Nat.clog 2 (m * t ^ 6) ≤ 2 * ((m : ℝ) + 1) * (t : ℝ) ^ 6 := by
  suffices h : (2 : ℕ) ^ Nat.clog 2 (m * t ^ 6) ≤ 2 * (m + 1) * t ^ 6 by exact_mod_cast h
  rcases le_or_gt (m * t ^ 6) 1 with h | h
  · have he := Nat.clog_mono_right 2 h
    rw [Nat.clog_one_right] at he
    rw [show Nat.clog 2 (m * t ^ 6) = 0 by omega, pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · have hp := Nat.clog_pos (by decide : 1 < 2) h
    have hle := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    generalize Nat.clog 2 (m * t ^ 6) = k at *
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pred_succ] at hle
      rw [pow_succ]
      nlinarith only [hle, Nat.zero_le (t ^ 6)]

/-- Any fixed multiplicative cost per halving of a polynomial count is
eventually at most 2^t, even with a fixed constant in front. -/
theorem eventual_overhead (m : ℕ) {C A : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) :
    ∀ᶠ t : ℕ in atTop, C * A ^ Nat.clog 2 (m * t ^ 6) ≤ 2 ^ t := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop 1,
    eventual_power (6 * k) (C * (2 * ((m : ℝ) + 1)) ^ k)
      (by norm_num : (1 : ℝ) < 2)] with t ht h
  calc
    _ ≤ C * ((2 : ℝ) ^ k) ^ Nat.clog 2 (m * t ^ 6) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hk.le _) hc
    _ = C * ((2 : ℝ) ^ Nat.clog 2 (m * t ^ 6)) ^ k := by rw [← pow_mul, mul_comm k, pow_mul]
    _ ≤ C * (2 * ((m : ℝ) + 1) * (t : ℝ) ^ 6) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (clog_bound ht m) k) hc
    _ ≤ 2 ^ t := by rw [mul_pow, ← pow_mul, ← mul_assoc]; exact h

/-- The upper bound on slack used at all ranks. -/
def slackAt (d : ℕ) (R : ℝ) := 256 / cutoff d + 8 / R

theorem scales_eventual (d m K : ℕ) {R : ℝ} (hr : 0 < R) (hr' : R ≤ 1) :
    ∀ᶠ t : ℕ in atTop, ScaleBounds d t m K R (slackAt d R) := by
  have hfee := zero_le_one.trans (fee_one_le K (amp d) hr hr')
  have hover := eventual_overhead m
    (pow_nonneg (by positivity : (0 : ℝ) ≤ 256 / R) (degree K (amp d))) hfee
  have he := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop (80 * d), eventual_power 6 1 (by norm_num : (1 : ℝ) < 2),
    hover, he.eventually (eventually_ge_atTop (slackAt d R ^ (10 * d)))] with t ht h h' hs
  have hcut := cutoff_pos d
  refine ⟨ht, by simpa only [one_mul] using h, h', ?_, ?_, hs⟩
  · exact le_add_of_nonneg_right (by positivity)
  · have hle : 8 / R ≤ slackAt d R := le_add_of_nonneg_left (by positivity)
    linarith only [(div_le_iff₀ hr).mp hle]

/-- The width at the largest price is small compared to its square root. -/
theorem width_eventual (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, width (16 * (2 + C) * (t : ℝ) ^ 5) (2 ^ t) ≤
      ((2 : ℝ) ^ t) ^ (1 / 2 : ℝ) := by
  have hpos : 1 < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  filter_upwards [eventual_power 5 (16 * (2 + C)) hpos] with t ht
  have he : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ t = ((2 : ℝ) ^ t) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm, Real.rpow_natCast_mul (by norm_num)]
  rw [he] at ht
  rw [show (1 / 2 : ℝ) = 1 / 3 + 1 / 6 by norm_num, Real.rpow_add (by positivity)]
  exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (by positivity) _)

end Passage
