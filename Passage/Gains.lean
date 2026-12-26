module

public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A common choice of constants for two iterations

The same gains work when a change on the left has multiplicity one or a
larger fixed cost K. The parameter D controls the desired growth per step.
-/

noncomputable section

namespace Passage

/-- Power used for the slack in the ratio bound. -/
def degree (K D : ℕ) : ℕ := K * (10 * D)

/-- Multiplicative gain required at an ordinary descent. -/
def gain (D : ℕ) : ℝ := 2 ^ (4 * D)

/-- Improvement of the inverse completion bound on the middle child. -/
def boost (K D : ℕ) : ℝ := 2 ^ (degree K D + 5 * D)

/-- Proportional increase of the slack on the right child. -/
def stepRight (K : ℕ) : ℝ := 7 / 20 / K

variable {K D : ℕ}

theorem gain_one_le (D : ℕ) : 1 ≤ gain D :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem boost_one_le (K D : ℕ) : 1 ≤ boost K D :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem gain_pos (D : ℕ) : 0 < gain D := zero_lt_one.trans_le (gain_one_le _)

theorem boost_pos (K D : ℕ) : 0 < boost K D := zero_lt_one.trans_le (boost_one_le _ _)

theorem degree_lower (hk : 1 ≤ K) : 10 * D ≤ degree K D :=
  Nat.le_mul_of_pos_left _ hk

theorem middle_gain (hd : 2 ≤ D) :
    2 * gain D * 2 ^ degree K D ≤ boost K D := by
  unfold gain boost
  rw [← pow_succ', ← pow_add]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

theorem stepRight_bounds (hk : 1 ≤ K) : 0 ≤ stepRight K ∧ stepRight K ≤ 7 / 20 := by
  have hk' : 1 ≤ (K : ℝ) := by exact_mod_cast hk
  exact ⟨by unfold stepRight; positivity,
    div_le_self (by norm_num : (0 : ℝ) ≤ 7 / 20) hk'⟩

theorem stepRight_mul (hk : 1 ≤ K) : (K : ℝ) * stepRight K = 7 / 20 :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

private theorem gain_by_blocks (hd : 2 ≤ D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hblock : (2 : ℝ) ^ 4 ≤ a ^ 10) (hbase : (2 : ℝ) ^ 8 ≤ b * a ^ 20) :
    gain D ≤ b * a ^ (10 * D) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 ^ 4) hblock n
  have ht := mul_le_mul hbase h (by positivity) (mul_nonneg hb (pow_nonneg ha 20))
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_assoc b, ← pow_add] at ht
  unfold gain
  rw [Nat.mul_add, Nat.mul_add]
  exact ht

theorem right_gain (hk : 1 ≤ K) (hd : 2 ≤ D) :
    gain D ≤ 99 / 100 * (1 + stepRight K) ^ degree K D := by
  have hlow := (stepRight_bounds hk).1
  have hs := one_add_mul_le_pow (by linarith only [hlow] : -2 ≤ stepRight K) K
  rw [stepRight_mul hk] at hs
  have hblock : (27 / 20 : ℝ) ≤ (1 + stepRight K) ^ K := by linarith only [hs]
  calc
    gain D ≤ 99 / 100 * (27 / 20) ^ (10 * D) :=
      gain_by_blocks hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    _ ≤ 99 / 100 * ((1 + stepRight K) ^ K) ^ (10 * D) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hblock _) (by norm_num)
    _ = _ := by rw [← pow_mul, degree]

theorem left_gain (hk : 1 ≤ K) (hd : 2 ≤ D) :
    2 * gain D ≤ (11 / 8 : ℝ) ^ degree K D := by
  have h : gain D ≤ 1 / 2 * (11 / 8) ^ (10 * D) :=
    gain_by_blocks hd (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by linarith only [h] : 2 * gain D ≤ (11 / 8 : ℝ) ^ (10 * D))
    (pow_le_pow_right₀ (by norm_num) (degree_lower hk))

/-- Allow a very small retained fraction on the left when the slack is small. -/
theorem left_compensation (hk : 1 ≤ K) (hd : 2 ≤ D) {s : ℝ} (hs : 0 < s) :
    2 * gain D * (1 + s) * s ^ degree K D ≤
      s * (s + 3 / 8 * (1 + s)) ^ degree K D := by
  let x := 3 / (11 * s)
  have hx : 0 < x := by unfold x; positivity
  have hq : 4 ≤ (degree K D : ℝ) := by
    exact_mod_cast (show 4 ≤ degree K D by have := degree_lower (D := D) hk; omega)
  have hpow := one_add_mul_le_pow (by linarith only [hx] : -2 ≤ x) (degree K D)
  have hlin : 1 + s ≤ s * (1 + x) ^ degree K D := by
    have he : s * x = 3 / 11 := by
      unfold x
      field_simp
    have hfour := mul_le_mul_of_nonneg_right hq (show 0 ≤ s * x by positivity)
    linarith only [hfour, he, mul_le_mul_of_nonneg_left hpow hs.le]
  have he : s + 3 / 8 * (1 + s) = 11 / 8 * (1 + x) * s := by
    unfold x
    field_simp
    ring
  rw [he, mul_pow, mul_pow]
  have hh := mul_le_mul (left_gain hk hd) hlin (by positivity) (by positivity)
  have ht := mul_le_mul_of_nonneg_right hh (pow_nonneg hs.le (degree K D))
  linarith only [ht]

end Passage
