module

public import LatticeFPP.Widths
public import Mathlib.Probability.Moments.Variance

@[expose] public section

/-!
# Polynomial lower bound on the variance

Use the general interval estimate at the mean, with radius a fixed
small multiple of the full width scale.
-/

open MeasureTheory ProbabilityTheory Filter

noncomputable section

namespace LatticeFPP

variable {d : ℕ}

/-- The straight walk costs at most twice its length. -/
theorem T_bounds (i : Fin d) (n : ℕ) :
    ∀ᵐ w ∂P d, T i n w ∈ Set.Icc (0:ℝ) (2 * n) := by
  rw [P_eq]
  filter_upwards [aebounds d] with w hw
  rw [T_eq]
  let S := Set.range fun p : (grid d).Walk 0 (along i n) => cost w p
  have hl : 0 ∈ lowerBounds S := by
    rintro _ ⟨p, rfl⟩
    exact (Nat.cast_nonneg p.length).trans (cost_bounds w hw p).1
  have hs : cost w (straight i n) ∈ S := ⟨straight i n, rfl⟩
  have hb := (cost_bounds w hw (straight i n)).2
  rw [straight_length] at hb
  exact ⟨le_csInf ⟨_, hs⟩ hl, (csInf_le ⟨0, hl⟩ hs).trans hb⟩

theorem T_memLp (i : Fin d) (n : ℕ) : MemLp (T i n) 2 (P d) :=
  memLp_of_bounded (T_bounds i n) (T_measurable i n).aestronglyMeasurable 2

theorem half_outside {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hm : Measurable X) (hX : MemLp X 2 μ)
    {r : ℝ} (hr : 0 < r) (h : ∀ v : ℝ, μ.real {w | |X w - v| ≤ r} ≤ 1/2) :
    1/2 * r^2 ≤ variance X μ := by
  let v := ∫ w, X w ∂μ
  have he : Measurable (fun w => |X w - v|) :=
    continuous_abs.measurable.comp (hm.sub_const v)
  have hs : {w | |X w - v| ≤ r}ᶜ ⊆ {w | r ≤ |X w - v|} :=
    fun w hw => (not_le.mp (show ¬ |X w - v| ≤ r from hw)).le
  have hprob := measureReal_mono (μ := μ) hs
  rw [measureReal_compl (measurableSet_le he measurable_const), probReal_univ] at hprob
  have hcheb := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hX hr)
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hcheb
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mp
  exact (show (1:ℝ)/2 ≤ μ.real {w | r ≤ |X w - v|} by
    linarith only [hprob, h v]).trans hcheb

/-- Lower bound on the variance for all sufficiently large lengths. -/
theorem uniform_lattice_variance (d : ℕ) (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i : Fin d,
      c * (n:ℝ) ^ (1 / (70 * ((d:ℝ)+1)) : ℝ) ≤ variance (T i n) (P d) := by
  let C := coefficient d
  let a := 1 / (4*C)
  have hC : 0 < C := coefficient_pos d
  have ha : 0 < a := by unfold a; positivity
  have hid : C*a = 1/4 := by unfold a; field_simp
  refine ⟨1/2 * a^2, by positivity, ?_⟩
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^widthExponent d) atTop atTop :=
    (tendsto_rpow_atTop (widthExponent_pos _)).comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform_lattice_widths d hd,
      hg.eventually (eventually_ge_atTop (4*C))] with n h hn
  intro i
  let D := (n:ℝ)^widthExponent d
  change 4*C ≤ D at hn
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hn
  have hp : (1 / (70 * ((d:ℝ)+1)) : ℝ) = widthExponent d * (2:ℕ) := by
    unfold widthExponent
    push_cast
    field_simp
    ring
  rw [hp, Real.rpow_mul_natCast (by positivity), mul_assoc, ← mul_pow]
  apply half_outside (T_measurable i n) (T_memLp i n) (mul_pos ha hD)
  intro v
  apply le_of_mul_le_mul_left _ hD
  refine (h i v (a*D) (mul_pos ha hD).le).trans ?_
  change C * (a * D + 1) ≤ D * (1/2)
  rw [mul_add, ← mul_assoc, hid]
  linarith only [hn]

end LatticeFPP
