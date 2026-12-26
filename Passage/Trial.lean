module

public import Passage.Gains

@[expose] public section

/-!
# Three alternatives in a counting step

Let u and v be input and output counts. A positive slack s means
(1 + s) v ≤ R u. This formulation also permits an empty output family.
Each alternative gives a new slack, a new input count and growth of the
potential. The choices depend on raw counts rather than conditional ratios.
-/

noncomputable section

namespace Passage

/-- The product used to compare successive blocks. -/
def potential (K D : ℕ) (m u s : ℝ) : ℝ := m * u * s ^ degree K D

variable {K D : ℕ} {R m s u v f e w v' : ℝ}

theorem potential_pos (K D : ℕ) (hm : 0 < m) (hu : 0 < u) (hs : 0 < s) :
    0 < potential K D m u s := mul_pos (mul_pos hm hu) (pow_pos hs _)

theorem middle_step (K : ℕ) (hd : 2 ≤ D) (hm : 0 ≤ m) (hr : 0 ≤ R) (hs : 0 < s)
    (hu : 0 < u) (hf : 0 ≤ f) (hv : (1 + s) * v ≤ R * u)
    (hchoose : 2 * (1 + s) * f ≤ s * u) (hnew : v' ≤ v) :
    0 < u - f ∧ (1 + s / 2) * v' ≤ R * (u - f) ∧
    gain D * potential K D m u s ≤ potential K D (m * boost K D) (u - f) (s / 2) := by
  have hsize : u ≤ 2 * (u - f) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [hf, hchoose]
  have hpos : 0 < u - f := by linarith only [hsize, hu]
  refine ⟨hpos, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hv (show 0 ≤ 1 + s / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hchoose hr
    have h3 := mul_le_mul_of_nonneg_left hnew
      (show 0 ≤ (1 + s) * (1 + s / 2) by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 1 + s by positivity)
    linarith only [h1, h2, h3]
  · unfold potential
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsize
      (show 0 ≤ m * gain D * s ^ degree K D * 2 ^ degree K D by
        have := gain_pos D
        positivity)
    have h2 := mul_le_mul_of_nonneg_right (middle_gain (K := K) hd)
      (show 0 ≤ m * (u - f) * s ^ degree K D by positivity)
    linarith only [h1, h2]

theorem right_step (hk : 1 ≤ K) (hd : 2 ≤ D) (hm : 0 ≤ m) (hr : 0 < R) (hs : 0 < s)
    (hu : 0 < u) (hw : 0 ≤ w) (hwv : w ≤ v) (he : 100 * R * e ≤ w)
    (hv : (1 + s) * v ≤ R * u)
    (hchoose : 36 / 100 * s * R * u ≤ (1 + s) ^ 2 * K * w)
    (hnew : v' ≤ v - w) :
    0 < u - e ∧ (1 + (1 + stepRight K) * s) * v' ≤ R * (u - e) ∧
    gain D * potential K D m u s ≤ potential K D m (u - e) ((1 + stepRight K) * s) := by
  have hnon := (stepRight_bounds hk).1
  have hsize : 99 / 100 * u ≤ u - e := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hv, hwv, he, mul_nonneg hs.le (hw.trans hwv)]
  have hpos : 0 < u - e := lt_of_lt_of_le (by positivity) hsize
  refine ⟨hpos, ?_, ?_⟩
  · have hstep : stepRight K * s * R * u ≤ 99 / 100 * (1 + s) ^ 2 * w := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : 0 < (K : ℝ))
      have heq := congrArg (fun t => t * s * R * u) (stepRight_mul hk)
      linarith only [heq, hchoose, show 0 ≤ s * R * u by positivity]
    have htr : (1 + s) * (R * e) ≤ 1 / 100 * (1 + s) ^ 2 * w := by
      have hm1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + s by positivity)
      linarith only [hm1, show 0 ≤ s * (1 + s) * w by positivity]
    have hplus := mul_le_mul_of_nonneg_left hv
      (show 0 ≤ 1 + (1 + stepRight K) * s by positivity)
    have hinc := mul_le_mul_of_nonneg_left hnew
      (show 0 ≤ (1 + s) * (1 + (1 + stepRight K) * s) by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 1 + s by positivity)
    linarith only [hstep, htr, hplus, hinc, show 0 ≤ stepRight K * s * (1 + s) * w by
      positivity]
  · have h1 := mul_le_mul_of_nonneg_right (right_gain hk hd)
      (show 0 ≤ m * u * s ^ degree K D by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsize
      (show 0 ≤ m * (1 + stepRight K) ^ degree K D * s ^ degree K D by positivity)
    unfold potential
    rw [mul_pow]
    linarith only [h1, h2]

theorem left_step (hk : 1 ≤ K) (hd : 2 ≤ D) (hm : 0 ≤ m) (hr : 0 ≤ R) (hs : 0 < s)
    (hu : 0 < u) (hf : s * u < 2 * (1 + s) * f)
    (hw : (1 + s) ^ 2 * K * w < 36 / 100 * s * R * u)
    (hnew : v' ≤ K * w) :
    0 < f ∧ (1 + (s + 3 / 8 * (1 + s))) * v' ≤ R * f ∧
    gain D * potential K D m u s ≤ potential K D m f (s + 3 / 8 * (1 + s)) := by
  have hpos : 0 < f :=
    pos_of_mul_pos_right ((mul_pos hs hu).trans hf) (by positivity)
  refine ⟨hpos, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hf.le hr
    have h2 := mul_le_mul_of_nonneg_left hnew (show 0 ≤ (1 + s)^2 by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 1 + s by positivity)
    linarith only [hw, h1, h2, show 0 ≤ s * R * u by positivity]
  · have h1 := mul_le_mul_of_nonneg_left hf.le
      (show 0 ≤ m * (s + 3 / 8 * (1 + s)) ^ degree K D by positivity)
    have h2 := mul_le_mul_of_nonneg_left (left_compensation hk hd hs)
      (show 0 ≤ m * u by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (1 + s) by positivity)
    unfold potential
    linarith only [h1, h2]

end Passage
