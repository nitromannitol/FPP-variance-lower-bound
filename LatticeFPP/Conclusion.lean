module

public import LatticeFPP.Infinite

@[expose] public section

/-!
# Positive power fluctuations in every lattice dimension

The centering can be any deterministic sequence, including the time
constant times distance. All dimensions use the same uniform edge law.
-/

open Passage Filter MeasureTheory
open scoped Topology

noncomputable section

namespace LatticeFPP

variable {d : ℕ}

/-- Real probability of a centered interval. -/
def insideProb (i : Fin d) (b : ℕ → ℝ) (r : ℕ → ℝ) (n : ℕ) :=
  (iid d).real {w | |passage i n w - b n| ≤ r n}

theorem small_intervals (i : Fin d) (b r : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, r n ≤ (n:ℝ) ^ exponent (d+1)) :
    Tendsto (insideProb i b r) atTop (𝓝 0) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (Fin.pos i).ne'
  have hp := exponent_pos (show 2 ≤ d+1 by omega)
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^exponent (d+1)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have hupper := (tendsto_const_nhds (x := coefficient d)).div_atTop hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [lattice_power d hd, h, eventually_ge_atTop 1] with n ht hn hn'
  have hr := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn' : (0:ℝ) < n) (exponent (d+1))
  refine le_trans (measureReal_mono
    (s₂ := {w | |passage i n w - b n| ≤ (n:ℝ) ^ exponent (d+1)}) ?_
    (measure_ne_top _ _)) ((le_div_iff₀ hr).mpr ?_)
  · exact fun _ hw => le_trans hw hn
  · rw [mul_comm]
    exact ht i (b n)

/-- Passage times avoid any prescribed center at the claimed power
scale with probability tending to one. -/
theorem high_probability (i : Fin d) (b : ℕ → ℝ) :
    Tendsto (fun n : ℕ => (iid d).real
      {w | (n:ℝ) ^ exponent (d+1) < |passage i n w - b n|}) atTop (𝓝 1) := by
  have h := (small_intervals i b (fun n => (n:ℝ) ^ exponent (d+1))
    (Eventually.of_forall fun _ => le_rfl)).const_sub 1
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  have hm : Measurable (fun w => |passage i n w - b n|) :=
    continuous_abs.measurable.comp ((measurable_passage i n).sub_const (b n))
  have he : {w | (n:ℝ) ^ exponent (d+1) < |passage i n w - b n|} =
      {w | |passage i n w - b n| ≤ (n:ℝ) ^ exponent (d+1)}ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [he, measureReal_compl (measurableSet_le hm measurable_const), probReal_univ]
  rfl

/-- In particular the linear centering may use the time constant. -/
theorem lattice_fluctuations (i : Fin d) (μ : ℝ) :
    Tendsto (fun n : ℕ => (iid d).real
      {w | (n:ℝ) ^ (1 / (280 * ((d:ℝ) + 1)) : ℝ) < |passage i n w - μ * n|})
      atTop (𝓝 1) := by
  simpa only [exponent, Nat.cast_add, Nat.cast_one] using
    high_probability i (fun n => μ * n)

/-- The subpower alternative at a deterministic centering. -/
def Subpower (i : Fin d) (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    Tendsto (insideProb i b (fun n => C * (n:ℝ)^ε)) atTop (𝓝 1)

/-- Every strictly smaller power, with any fixed coefficient, gives a
probability tending to zero. -/
theorem smaller_powers (i : Fin d) (b : ℕ → ℝ) (C : ℝ) {ε : ℝ}
    (he : ε < exponent (d+1)) :
    Tendsto (insideProb i b (fun n => C * (n:ℝ)^ε)) atTop (𝓝 0) := by
  apply small_intervals
  have hg : Tendsto (fun n : ℕ => (n:ℝ)^(exponent (d+1) - ε)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually (eventually_ge_atTop C), eventually_ge_atTop 1] with n h hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change C ≤ (n:ℝ)^(exponent (d+1) - ε) at h
  rw [Real.rpow_sub hn', le_div_iff₀ (Real.rpow_pos_of_pos hn' _)] at h
  exact h

theorem no_subpower (i : Fin d) (b : ℕ → ℝ) : ¬Subpower i b := by
  have hd := Fin.pos i
  have hp := exponent_pos (show 2 ≤ d+1 by omega)
  intro h
  obtain ⟨C, -, ht⟩ := h _ (half_pos hp)
  exact zero_ne_one (tendsto_nhds_unique (smaller_powers i b C (half_lt_self hp)) ht)

/-- No finite dimensional threshold for the iid uniform law, even if
the direction among the axes and the centering are freely chosen. -/
theorem no_upper_critical_dimension :
    ¬∃ dc : ℕ, ∀ d : ℕ, 2 ≤ d → dc ≤ d → ∃ (i : Fin d) (b : ℕ → ℝ), Subpower i b := by
  rintro ⟨dc, h⟩
  obtain ⟨i, b, hb⟩ := h (dc + 2) (by omega) (by omega)
  exact no_subpower i b hb

end LatticeFPP
