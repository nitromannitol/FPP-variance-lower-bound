module

public import Passage.Budget

@[expose] public section

/-!
# Explicit exponents for the quantitative counting estimate

At the main scale use 80dt levels and at most t reductions. An ambient
length of order 2^(140dt) allows 2^((140d(d-1)+1)t) locations at one test.
The proof accounts explicitly for the slack factor and the starting mass.
-/

namespace Passage

noncomputable section

/-- The ratio cutoff for the grouped comparison. -/
def cutoff (d : ℕ) : ℝ := 1 / 2 ^ (15 * d + 9)

/-- Bound on the number of positions at a fixed cross section. -/
def locationCount (d t : ℕ) : ℝ := 2 ^ ((140 * d * (d - 1) + 1) * t)

/-- The least size for which the preliminary estimate will be used. -/
def minCount (d t : ℕ) (n : ℝ) := n / 2 ^ (2000 * d ^ 2 * t)

variable {d t r : ℕ} {S n u : ℝ}

theorem cutoff_pos (d : ℕ) : 0 < cutoff d := by unfold cutoff; positivity

theorem cutoff_le (d : ℕ) : cutoff d ≤ 1 :=
  one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    |>.trans_eq (div_one 1)

theorem boost_main (d : ℕ) : boost 1 d = 2 ^ (15 * d) := by
  unfold boost degree
  rw [show 1 * (10 * d) + 5 * d = 15 * d by omega]

theorem cutoff_charge (d : ℕ) : 100 * cutoff d * (4 * boost 1 d) ≤ 1 := by
  rw [cutoff, boost_main, pow_add]
  have hp : 0 < (2 : ℝ) ^ (15 * d) := by positivity
  field_simp
  norm_num

theorem fee_main (d : ℕ) : fee 1 d (cutoff d) = 2 ^ (150 * d ^ 2 + 189 * d + 15) := by
  have h64 : 64 / cutoff d = (2 : ℝ) ^ (15 * d + 9 + 6) := by
    rw [cutoff, pow_add _ _ 6, div_div_eq_mul_div, div_one]
    ring
  have h256 : 256 / cutoff d = (2 : ℝ) ^ (15 * d + 9 + 8) := by
    rw [cutoff, pow_add _ _ 8, div_div_eq_mul_div, div_one]
    ring
  rw [fee, loss, h64, h256, gain, degree, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

theorem growth_margin (hd : 2 ≤ d) :
    (140 * d * (d - 1) + 1) + 1 + (150 * d ^ 2 + 189 * d + 15) + 1 < 320 * d ^ 2 := by
  have h : 140 * d * (d - 1) + 140 * d = 140 * d ^ 2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    ring
  have hsq := Nat.mul_le_mul_left d hd
  nlinarith only [hd, h, hsq]

theorem minimum_margin (hd : 2 ≤ d) :
    1200 * d ^ 2 + 1 + (150 * d ^ 2 + 189 * d + 15) + 1 ≤ 2000 * d ^ 2 := by
  have hsq := Nat.mul_le_mul_left d hd
  nlinarith only [hd, hsq]

theorem fee_rank (hr : r ≤ t) :
    fee 1 d (cutoff d) ^ r ≤ (2 : ℝ) ^ ((150 * d ^ 2 + 189 * d + 15) * t) := by
  rw [fee_main, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hr)

theorem mass_budget (hd : 2 ≤ d) (hr : r ≤ t) (hn : 0 ≤ n)
    (hsize : n ≤ 2 ^ t * u) (hscale : S ^ (10 * d) ≤ 2 ^ t) :
    boost 1 d ^ (80 * d * t) * minCount d t n * S ^ degree 1 d *
      fee 1 d (cutoff d) ^ r ≤ u := by
  have hp : 0 ≤ minCount d t n := by unfold minCount; positivity
  rw [boost_main, degree, one_mul, ← pow_mul]
  calc
    _ ≤ (2 : ℝ) ^ (15 * d * (80 * d * t)) * minCount d t n * 2 ^ t *
        2 ^ ((150 * d ^ 2 + 189 * d + 15) * t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hscale (by positivity)) (fee_rank hr)
        (pow_nonneg (zero_le_one.trans (fee_one_le _ _ (cutoff_pos _) (cutoff_le _))) _)
        (by positivity)
    _ ≤ u := by
      apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ t)
      refine le_trans ?_ hsize
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.mul_le_mul_right t (minimum_margin hd))
      have hex : (2 : ℝ) ^ (15 * d * (80 * d * t)) * 2 ^ t *
          2 ^ ((150 * d ^ 2 + 189 * d + 15) * t) * 2 ^ t ≤ 2 ^ (2000 * d ^ 2 * t) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        convert hpow using 3; first | rfl | ring
      have h := mul_le_mul_of_nonneg_right hex hp
      have heq : (2 : ℝ) ^ (2000 * d ^ 2 * t) * minCount d t n = n :=
        mul_div_cancel₀ _ (by positivity)
      exact (by linarith only [h, heq])

theorem final_budget (hd : 2 ≤ d) (ht : 1 ≤ t) (hr : r ≤ t) (hn : 0 < n)
    (hsize : n ≤ 2 ^ t * u) (hscale : S ^ (10 * d) ≤ 2 ^ t) :
    locationCount d t * n * S ^ degree 1 d * fee 1 d (cutoff d) ^ r <
      gain d ^ (80 * d * t) * u := by
  have hfee := zero_le_one.trans (fee_one_le 1 d (cutoff_pos d) (cutoff_le d))
  have he : gain d ^ (80 * d * t) = (2 : ℝ) ^ (320 * d ^ 2 * t) := by
    rw [gain, ← pow_mul]
    congr 1
    ring
  rw [locationCount, degree, one_mul, he]
  calc
    _ ≤ (2 : ℝ) ^ ((140 * d * (d - 1) + 1) * t) * n * 2 ^ t *
        2 ^ ((150 * d ^ 2 + 189 * d + 15) * t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hscale (by positivity)) (fee_rank hr)
        (pow_nonneg hfee _) (by positivity)
    _ < (2 : ℝ) ^ (320 * d ^ 2 * t) * u := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ 2 ^ t)
      have hpow := pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
        (Nat.mul_lt_mul_of_pos_right (growth_margin hd) ht)
      have hex : (2 : ℝ) ^ ((140 * d * (d - 1) + 1) * t) * 2 ^ t *
          2 ^ ((150 * d ^ 2 + 189 * d + 15) * t) * 2 ^ t < 2 ^ (320 * d ^ 2 * t) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        convert hpow using 3; first | rfl | ring
      have h1 := mul_lt_mul_of_pos_right hex hn
      have h2 := mul_le_mul_of_nonneg_left hsize (by positivity : (0 : ℝ) ≤ 2 ^ (320*d^2*t))
      linarith only [h1, h2]

end

end Passage
