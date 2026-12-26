module

public import LatticeFPP.UniformLattice

@[expose] public section

/-!
# A bound at every interval radius

This keeps the entire interval inequality from the finite graph estimate.
The resulting standard deviation exponent is twice the simultaneous
radius and probability exponent.
-/

open Filter Passage Finset MeasureTheory
open scoped Classical

noncomputable section

namespace LatticeFPP

variable {V : Type*} [Fintype V] {d t Q n D : ℕ}

/-- The power in the general interval estimate. -/
def widthExponent (d : ℕ) : ℝ := 1 / (140 * ((d:ℝ) + 1))

theorem widthExponent_pos (d : ℕ) : 0 < widthExponent d := by
  unfold widthExponent
  positivity

theorem widthExponent_eq (d : ℕ) : widthExponent d = exponent (d+1) * (2:ℕ) := by
  unfold widthExponent exponent
  push_cast
  field_simp
  ring

/-- Theorem B for every nonnegative radius. -/
theorem graph_widths (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
    ∀ (V : Type*) [Fintype V] (N : Network V) (D Q : ℕ) [NeZero Q],
      Fintype.card V ≤ (5*n)^d → 0 < D → (∀ w, N.graph.degree w ≤ D) →
      (4*D)^2 ≤ Q → (∀ p : N.graph.Walk N.src N.dst, n ≤ p.length) → ∀ v r : ℝ, 0 ≤ r →
      (n : ℝ) ^ widthExponent d * mass ((univ : Finset (Cfg V Q)).filter
        fun x => |N.time x / Q - v| ≤ r) ≤
        ((32 * Q * r + 66) / cutoff (d+1)) * mass (univ : Finset (Cfg V Q)) := by
  filter_upwards [large_length hd] with n hn
  obtain ⟨t, hres, ht⟩ := hn
  intro V _ N D Q _ hvert hdeg hD hQ hlen v r hr
  have hd' : 2 ≤ d+1 := by omega
  have hsq : (n:ℝ) ^ widthExponent d ≤ 2 * 2 ^ t := by
    rw [widthExponent_eq, Real.rpow_mul_natCast (by positivity)]
    exact (hres.radius hd').2.2
  have hcard := ht.card hres hvert
  let Ω := (univ : Finset (Cfg V Q))
  let E := Ω.filter (fun x => |N.time x / Q - v| ≤ r)
  have hE : E = Ω.filter (fun x => |N.time x - (Q:ℝ)*v| ≤ (Q:ℝ)*r) := by
    apply filter_congr
    exact fun _ _ => normalize_event (NeZero.pos Q)
  have hcount : 2 ^ t * (cutoff (d+1) * mass E) ≤ (16 * ((Q:ℝ)*r) + 33) * mass Ω := by
    rw [hE]
    exact N.finite_interval hd' ht.pos (by positivity : 0 < 2 ^ t) ht.scale hcard
      hdeg hD hQ (ht.exception hcard) (fun p => (required_length hres).trans (hlen p))
      _ (by positivity)
  have hc := cutoff_pos (d+1)
  have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg hc.le (mass_nonneg E))
  change (n:ℝ) ^ widthExponent d * mass E ≤ ((32 * Q * r + 66) / cutoff (d+1)) * mass Ω
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [hcount, hmul]

theorem box_widths (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin d) (Q : ℕ) [NeZero Q], (4 * (2*d))^2 ≤ Q →
      ∀ v r : ℝ, 0 ≤ r → (n : ℝ) ^ widthExponent d *
        (uniforms (Sym2 (Box d n))).real {x | |boxTime i n x - v| ≤ r} ≤
          (32 * Q * r + 66) / cutoff (d+1) := by
  filter_upwards [graph_widths d hd, eventually_ge_atTop 1] with n H hn
  intro i Q _ hQ v r hr
  have hm : Measurable (fun w => |boxTime i n w - v|) :=
    continuous_abs.measurable.comp ((measurable_boxTime i n).sub_const v)
  refine average Q (measurableSet_le hm measurable_const) ?_
  intro u hu
  let N : Network (Box d n) :=
    ⟨boxGraph d n, start d n, finish i n, ⟨straightBox i n⟩, fun e => Q + u e,
      fun e => add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (NeZero.pos Q)) (hu e)⟩
  have he : ∀ x : Cfg (Box d n) Q, boxTime i n (fill x u) = N.time x / Q :=
    N.normalized
  simp only [Set.mem_ofPred_eq]
  simp_rw [he]
  have hD : ∀ x, N.graph.degree x ≤ 2 * d := fun x => box_degree x
  have hlen : ∀ p : N.graph.Walk N.src N.dst, n ≤ p.length := fun p => length_box i p
  have ht := H (Box d n) N (2*d) Q (box_card d n hn) (by positivity) hD hQ hlen v r hr
  exact same_count ht

/-- The general-width estimate on the infinite lattice. -/
theorem uniform_lattice_widths (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin d) (v r : ℝ), 0 ≤ r →
      (n:ℝ) ^ widthExponent d * (P d).real {w | |T i n w - v| ≤ r} ≤
        coefficient d * (r + 1) := by
  filter_upwards [box_widths d hd] with n h
  intro i v r hr
  rw [P_eq, show T i n = passage i n by funext w; exact T_eq i n w, box_probability]
  let Q := (4 * (2*d))^2
  let : NeZero Q := ⟨by unfold Q; positivity⟩
  refine (h i Q le_rfl v r hr).trans ?_
  change (32 * Q * r + 66) / cutoff (d+1) ≤ (32 * Q + 66) / cutoff (d+1) * (r+1)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (cutoff_pos _).le
  linarith only [hr, Nat.cast_nonneg (α := ℝ) Q]

end LatticeFPP
