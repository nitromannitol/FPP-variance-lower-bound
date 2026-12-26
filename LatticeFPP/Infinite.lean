module

public import LatticeFPP.Average
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

/-!
# Passage times in the infinite iid model on the lattice

The probability space is the countable product of copies of the
uniform law on [1,2). Indexing by all unordered pairs is convenient.
Only the coordinates belonging to nearest-neighbor edges occur in costs.
-/

open SimpleGraph Passage Filter MeasureTheory ProbabilityTheory
open scoped Classical

noncomputable section

namespace LatticeFPP

abbrev Environment (d : ℕ) := Sym2 (Point d) → ℝ

/-- Product probability law on the whole infinite lattice. -/
def iid (d : ℕ) : Measure (Environment d) :=
  Measure.infinitePi (fun _ : Sym2 (Point d) => uniform)

instance iid_probability (d : ℕ) : IsProbabilityMeasure (iid d) := by
  unfold iid
  infer_instance

variable {d : ℕ}

theorem iid_map (e : Sym2 (Point d)) :
    (iid d).map (fun x => x e) = uniform :=
  Measure.infinitePi_map_eval _ e

theorem independent (d : ℕ) :
    iIndepFun (fun (e : Sym2 (Point d)) (x : Environment d) => x e) (iid d) :=
  iIndepFun_infinitePi (P := fun _ : Sym2 (Point d) => uniform)
    (X := fun _ => id) (fun _ => measurable_id)

theorem aebounds (d : ℕ) : ∀ᵐ w ∂iid d, ∀ e, w e ∈ Set.Icc (1:ℝ) 2 := by
  apply ae_all_iff.mpr
  intro e
  apply ae_of_ae_map (p := fun x => x ∈ Set.Icc (1:ℝ) 2)
    (f := fun w : Environment d => w e) (measurable_pi_apply e).aemeasurable
  rw [iid_map]
  have h : ∀ᵐ x ∂uniform, x ∈ Set.Ico 1 2 := ae_restrict_mem measurableSet_Ico
  exact h.mono fun _ hx => ⟨hx.1, hx.2.le⟩

/-- Measurability of the infimum extended over all finite walks. -/
theorem measurable_passage (i : Fin d) (n : ℕ) : Measurable (passage i n) := by
  let : Countable ((grid d).Walk 0 (along i n)) :=
    Function.Injective.countable (f := Walk.support) (fun _ _ h => Walk.ext_support h)
  exact Measurable.iInf (fun p : (grid d).Walk 0 (along i n) => measurable_cost p)

def restrictBox (d n : ℕ) (w : Environment d) := w ∘ boxEdges d n

theorem measurable_restrictBox (d n : ℕ) : Measurable (restrictBox d n) :=
  Measurable.of_eval (fun e => measurable_pi_apply (boxEdges d n e))

theorem box_law (d n : ℕ) : (iid d).map (restrictBox d n) = uniforms (Sym2 (Box d n)) := by
  have h := (independent d).precomp (boxEdges_injective d n)
  have he := h.map_fun_eq_pi_map (fun e => (measurable_pi_apply _).aemeasurable)
  simp only [iid_map] at he
  exact he

/-- Equality of the full and box passage-time distributions on intervals. -/
theorem box_probability (i : Fin d) (n : ℕ) (v r : ℝ) :
    (iid d).real {w | |passage i n w - v| ≤ r} =
      (uniforms (Sym2 (Box d n))).real {x | |boxTime i n x - v| ≤ r} := by
  let A : Set (Sym2 (Box d n) → ℝ) := {x | |boxTime i n x - v| ≤ r}
  have hm : Measurable (fun w => |boxTime i n w - v|) :=
    continuous_abs.measurable.comp ((measurable_boxTime i n).sub_const v)
  have hA : MeasurableSet A := measurableSet_le hm measurable_const
  have hcongr : {w | |passage i n w - v| ≤ r} =ᵐ[iid d] restrictBox d n ⁻¹' A := by
    filter_upwards [aebounds d] with w hw
    change (|passage i n w - v| ≤ r) = (|boxTime i n (restrictBox d n w) - v| ≤ r)
    rw [finite_box i n w hw]
    rfl
  rw [measureReal_congr hcongr, ← box_law, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_restrictBox _ _) hA]

/-- Explicit coefficient for the uniform lattice law. -/
def coefficient (d : ℕ) := factor d ((4 * (2*d))^2)

theorem coefficient_pos (d : ℕ) : 0 < coefficient d := factor_pos _ _

/-- The infinite-lattice power estimate, uniform over all interval centers. -/
theorem lattice_power (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin d) (v : ℝ),
      (n : ℝ) ^ exponent (d+1) * (iid d).real
        {w | |passage i n w - v| ≤ (n : ℝ) ^ exponent (d+1)} ≤ coefficient d := by
  filter_upwards [box_power d hd] with n h
  intro i v
  rw [box_probability]
  let : NeZero ((4 * (2*d))^2) := ⟨by positivity⟩
  exact h i _ le_rfl v

end LatticeFPP
