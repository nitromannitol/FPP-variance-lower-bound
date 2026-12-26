module

public import Passage.LargeScale

@[expose] public section

/-!
# Uniform power at real lengths in the finite model

The fixed parameters are the dimension, the local multiplicity and a
time bound for the simple changes. The threshold length does not depend
on the size of the configuration space or on the interval centre.
-/

open Finset Filter
open scoped Classical

noncomputable section

namespace Passage

/-- Exponent for both the interval radius and the decay of its probability. -/
def exponent (d : ℕ) : ℝ := 1 / (280 * d)

/-- A dyadic scale for a given real length. -/
def resolution (n : ℝ) (d t : ℕ) : Prop :=
  2 ^ (140 * d * t) ≤ n ∧ n < 2 ^ (140 * d * (t + 1))

variable {d t : ℕ} {n : ℝ}

theorem eventually_resolution (hd : 2 ≤ d) {Q : ℕ → Prop} (h : ∀ᶠ t in atTop, Q t) :
    ∀ᶠ n : ℝ in atTop, ∃ t, resolution n d t ∧ Q t := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp h
  have hbase : (1 : ℝ) < 2 ^ (140 * d) := one_lt_pow₀ (by norm_num) (by omega)
  filter_upwards [eventually_ge_atTop (((2 : ℝ) ^ (140 * d)) ^ t₀)] with n hn
  have hn' := (one_le_pow₀ hbase.le).trans hn
  obtain ⟨t, hl, hu⟩ := exists_nat_pow_near hn' hbase
  have ht : t₀ ≤ t := by
    by_contra! hlt
    exact (hu.trans_le (pow_le_pow_right₀ hbase.le hlt)).not_ge hn
  refine ⟨t, ?_, ht₀ t ht⟩
  rw [resolution, pow_mul _ (140 * d) t, pow_mul _ (140 * d) (t + 1)]
  exact ⟨hl, hu⟩

theorem exponent_pos (hd : 2 ≤ d) : 0 < exponent d := by unfold exponent; positivity

theorem radius_identity (hd : 2 ≤ d) (t : ℕ) :
    ((2 : ℝ) ^ (140 * d * t)) ^ exponent d = ((2 : ℝ) ^ t) ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast_mul (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
  congr 1
  unfold exponent
  have hd' : 0 < (d : ℝ) := by positivity
  push_cast
  field_simp
  ring

theorem resolution.radius (h : resolution n d t) (hd : 2 ≤ d) :
    1 ≤ n ^ exponent d ∧ ((2 : ℝ) ^ t) ^ (1 / 2 : ℝ) ≤ n ^ exponent d ∧
      (n ^ exponent d) ^ 2 ≤ 2 * 2 ^ t := by
  have hn : 1 ≤ n := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans h.1
  have hp := (exponent_pos hd).le
  refine ⟨Real.one_le_rpow hn hp, ?_, ?_⟩
  · rw [← radius_identity hd]
    exact Real.rpow_le_rpow (by positivity) h.1 hp
  · have hle := Real.rpow_le_rpow (zero_le_one.trans hn) h.2.le hp
    rw [radius_identity hd] at hle
    have hs := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hn) _) hle 2
    rw [← Real.rpow_mul_natCast (x := ((2 : ℝ) ^ (t + 1))) (by positivity), Nat.cast_ofNat,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one, pow_succ' _ t] at hs
    exact hs

variable {X Ω P L Ξ Υ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ξ]
  {m : ℕ} {ht : 2 ≤ t} {C : ℝ} {hC : 0 ≤ C} {c : Insertion} {R S : ℝ}

/-- Convert the general-width estimate to one power for radius and probability. -/
theorem Operations.power (O : Operations X Ω P L Ξ Υ d t m ht C hC c)
    (hd : 2 ≤ d) (hc : SimpleConstants c d R) (hsize : ScaleBounds d t m c.K R S)
    (hw : width (16 * (2 + C) * (t : ℝ) ^ 5) (2 ^ t) ≤ ((2 : ℝ) ^ t) ^ (1 / 2 : ℝ))
    (hn : resolution n d t) (v : ℝ) :
    n ^ exponent d * mass (O.good.filter fun y => |O.g.T y - v| ≤ n ^ exponent d) ≤
      (96 / cutoff d) * mass (univ : Finset Ω) := by
  obtain ⟨ha, hr, hsq⟩ := hn.radius hd
  let a := n ^ exponent d
  let u := mass (O.good.filter fun y => |O.g.T y - v| ≤ a)
  let N := mass (univ : Finset Ω)
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hu : 0 ≤ u := mass_nonneg _
  have hN : 0 ≤ N := mass_nonneg _
  have hc' := cutoff_pos d
  have h1 : 2 ^ t * (cutoff d * u) ≤ 48 * a * N := by
    refine (O.interval hd hc hsize v ha').trans (mul_le_mul_of_nonneg_right ?_ hN)
    unfold a
    linarith only [ha, hr, hw]
  have h2 := mul_le_mul_of_nonneg_left h1 ha'
  have h3 := mul_le_mul_of_nonneg_right hsq hN
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ t * cutoff d)
  change 2 ^ t * cutoff d * (a * u) ≤ 2 ^ t * cutoff d * (96 / cutoff d * N)
  rw [show 2 ^ t * cutoff d * (96 / cutoff d * N) = 96 * 2 ^ t * N by field_simp]
  change a ^ 2 * N ≤ _ at h3
  linarith only [h2, h3]

omit [Fintype Ω] [Nonempty Ω] [Fintype Ξ] in
theorem cutoff_range (K d : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < simpleCutoff K d κ ∧ simpleCutoff K d κ ≤ 1 := by
  have hb := boost_pos K (amp d)
  unfold simpleCutoff
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) K,
    mul_nonneg (by positivity : 0 ≤ 100 * κ ^ 3) hb.le]

omit [Fintype Ω] [Nonempty Ω] [Fintype Ξ] in
/-- At all large real lengths, a uniform small-interval estimate for
every finite configuration model admitting the stated local operations.
The scale is chosen before the configuration space or its tables. -/
theorem finite_power (d K m : ℕ) (κ C : ℝ) (hd : 2 ≤ d) (hκ : 0 ≤ κ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, ∃ t, ∃ ht : 2 ≤ t, resolution n d t ∧
    ∀ (X Ω P L Ξ Υ : Type*) [Fintype Ω] [Nonempty Ω] [Fintype Ξ],
    ∀ c : Insertion, c.K = K → c.κ = κ →
    ∀ O : Operations X Ω P L Ξ Υ d t m ht C hC c, ∀ v : ℝ,
      n ^ exponent d * mass (O.good.filter fun y => |O.g.T y - v| ≤ n ^ exponent d) ≤
        (96 / cutoff d) * mass (univ : Finset Ω) := by
  obtain ⟨hr, hr'⟩ := cutoff_range K d hκ
  have hsz := scales_eventual d m K hr hr'
  have hbig := eventually_resolution hd ((eventually_ge_atTop 2).and (hsz.and (width_eventual C)))
  filter_upwards [hbig] with n h
  obtain ⟨t, hn, ht, hs, hw⟩ := h
  refine ⟨t, ht, hn, ?_⟩
  intro X Ω P L Ξ Υ _ _ _ c hk hk' O v
  rw [← hk, ← hk'] at hs
  exact O.power hd (simpleConstants c d) hs hw hn v

end Passage
