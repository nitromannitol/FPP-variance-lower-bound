module

public import LatticeFPP.PassageTime

@[expose] public section

/-!
# Conditional bound for uniform weights

A value in [1,2) is represented as 1+(j+u)/Q with j a digit and
0 ≤ u < 1 a remainder. The estimate holds for all fixed remainders,
even if different edges have different remainders.
-/

open Finset Filter Passage SimpleGraph
open scoped Classical

noncomputable section

namespace LatticeFPP

variable {V E : Type*} {d n Q : ℕ}

/-- Fill the j-th subinterval of [1,2) with the prescribed remainder. -/
def digit (j : Fin Q) (u : ℝ) : ℝ := ((Q:ℝ) + u + j.val) / Q

def fill (x : E → Fin Q) (u : E → ℝ) : E → ℝ := fun e => digit (x e) (u e)

theorem cost_div {G : SimpleGraph V} {s t : V} (a : Sym2 V → ℝ) (c : ℝ) (p : G.Walk s t) :
    cost (fun e => a e / c) p = cost a p / c := by
  induction p with
  | nil => simp
  | cons _ _ ih => rw [cost_cons, cost_cons, ih, add_div]

theorem Network.normalized [Fintype V] (N : Network V) [NeZero Q] (x : Cfg V Q) :
    pathTime N.graph N.src N.dst (fun e => N.weight x e / Q) = N.time x / Q := by
  have hbest : Best (fun e => N.weight x e / Q) (N.walk x) := by
    intro p
    rw [cost_div, cost_div]
    exact div_le_div_of_nonneg_right (N.time_le x p) (by positivity)
  rw [pathTime_eq (N.simple x) hbest, cost_div]
  rfl

/-- The exact finite observable used in the probability calculation. -/
def boxTime (i : Fin d) (n : ℕ) :=
  pathTime (boxGraph d n) (start d n) (finish i n)

theorem measurable_boxTime (i : Fin d) (n : ℕ) : Measurable (boxTime i n) :=
  measurable_pathTime _ _ _

/-- The count is independent of the finite enumeration and the
decidability instance used for the event. -/
theorem same_count {X : Type*} {i j : Fintype X} {p : X → Prop} {h k : DecidablePred p}
    {a b : ℝ} (H : a * mass (@Finset.filter X p h (@Finset.univ X i)) ≤
      b * mass (@Finset.univ X i)) :
    a * mass (@Finset.filter X p k (@Finset.univ X j)) ≤ b * mass (@Finset.univ X j) := by
  rw [Subsingleton.elim j i, Subsingleton.elim k h]
  exact H

/-- Uniformity in all the remainders is crucial to averaging. -/
theorem offset_bound (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (i : Fin d) (Q : ℕ) [NeZero Q], (4 * (2*d))^2 ≤ Q →
    ∀ u : Sym2 (Box d n) → ℝ, (∀ e, 0 ≤ u e) → ∀ v : ℝ,
    (n : ℝ) ^ exponent (d+1) * mass ((univ : Finset (Cfg (Box d n) Q)).filter
      fun x => |boxTime i n (fill x u) - v| ≤ (n : ℝ) ^ exponent (d+1)) ≤
      factor d Q * mass (univ : Finset (Cfg (Box d n) Q)) := by
  filter_upwards [graph_power d hd, eventually_ge_atTop 1] with n H hn
  intro i Q _ hQ u hu v
  let N : Network (Box d n) :=
    ⟨boxGraph d n, start d n, finish i n, ⟨straightBox i n⟩, fun e => Q + u e,
      fun e => add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (NeZero.pos Q)) (hu e)⟩
  have he : ∀ x : Cfg (Box d n) Q, boxTime i n (fill x u) = N.time x / Q :=
    N.normalized
  simp_rw [he]
  have hD : ∀ x, N.graph.degree x ≤ 2 * d := fun x => box_degree x
  have hlen : ∀ p : N.graph.Walk N.src N.dst, n ≤ p.length := fun p => length_box i p
  have ht := H (Box d n) N (2*d) Q (box_card d n hn) (by positivity) hD hQ hlen v
  exact same_count ht

end LatticeFPP
