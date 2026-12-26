module

public import Passage.GroupedData

@[expose] public section

/-!
# One exact count suffices at the bottom of the price range

The base time is t^6 and the margin at one step is t^2. The same
simple prescription can serve every price between the floor and the base.
-/

namespace Passage

noncomputable section

/-- The scale for the fixed-dimension argument. C bounds the drop of
the selected simple prescription in units of t^6. -/
def pricesAt (t : ℕ) (ht : 2 ≤ t) (C : ℝ) (hC : 0 ≤ C) : Prices where
  base := (t : ℝ) ^ 6
  scale := 16 * (2 + C) * (t : ℝ) ^ 5
  margin := (t : ℝ) ^ 2
  cap := 2 ^ t
  hbase := by positivity
  hscale := by positivity
  hmargin := by positivity

variable {t d i r : ℕ} {ht : 2 ≤ t} {b C s : ℝ} {hC : 0 ≤ C}

theorem pricesAt_width (hb : (t : ℝ) ^ 6 / 16 ^ 6 ≤ b) :
    (2 + C) * (t : ℝ) ^ 6 ≤ width (pricesAt t ht C hC).scale b := by
  have ht' : 0 ≤ (t : ℝ) / 16 := by positivity
  rw [← div_pow] at hb
  have hpow := Real.rpow_le_rpow (pow_nonneg ht' 6) hb (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [← Real.rpow_natCast_mul ht'] at hpow
  norm_num at hpow
  have h := mul_le_mul_of_nonneg_left hpow (pricesAt t ht C hC).hscale.le
  unfold width
  refine le_trans ?_ h
  change _ ≤ 16 * (2 + C) * (t : ℝ) ^ 5 * _
  exact le_of_eq (by ring)

theorem margin_budget (ht0 : 2 ≤ t) (hd : 80 * d ≤ t) (hi : i ≤ 80 * d * t) :
    i * (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 6 := by
  have hi' : i ≤ t ^ 2 := hi.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hd)
  have hle : (i : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast hi'
  have h1 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  calc
    _ ≤ (t : ℝ) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hle (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by decide)

/-- One drop estimate fills the entire base range at every depth. -/
theorem pricesAt_low (hd : 80 * d ≤ t) (hi : i ≤ 80 * d * t)
    (hv : (pricesAt t ht C hC).Valid b r) (hb : b ≤ (pricesAt t ht C hC).base)
    (hs : 2 * (t : ℝ) ^ 6 ≤ s) (hu : s ≤ C * (t : ℝ) ^ 6) :
    band (pricesAt t ht C hC).scale (pricesAt t ht C hC).margin i b s := by
  have hwide := pricesAt_width (ht := ht) (hC := hC) hv.1
  have hmargin : i * (pricesAt t ht C hC).margin ≤ (t : ℝ) ^ 6 :=
    margin_budget ht hd hi
  change b ≤ (t : ℝ) ^ 6 at hb
  constructor
  · linarith only [hb, hs, hmargin]
  · linarith only [hu, hwide, hmargin, hv.pos, pow_nonneg (Nat.cast_nonneg (α := ℝ) t) 6]

end

end Passage
