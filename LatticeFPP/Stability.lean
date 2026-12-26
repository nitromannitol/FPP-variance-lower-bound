module

public import LatticeFPP.Routes
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Stability under changes along a path

Changing only the weights of edges of the second part of a shortest
simple path cannot invalidate the first part, provided the new weights
are nonnegative. This does not require a bound on the size of a change.
Decreasing any subset of weights on the full path preserves the path.
-/

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

noncomputable section

namespace LatticeFPP

variable {V A : Type*} {G : SimpleGraph V} {u v w : V}
    [AddCommGroup A] {a a' : Sym2 V → A} {p : G.Walk u v} {q : G.Walk v w}

theorem cost_as_sum (hp : p.IsPath) (a : Sym2 V → A) :
    cost a p = ∑ e ∈ p.edges.toFinset, a e :=
  (List.sum_toFinset a hp.isTrail.edges_nodup).symm

variable [LinearOrder A] [IsOrderedCancelAddMonoid A]

/-- Stop before the first use of a potentially changed edge. -/
theorem first_contact (ha' : ∀ e, 0 ≤ a' e)
    (h : ∀ e ∉ q.edges, a' e = a e) (r : G.Walk u v) :
    cost a' r = cost a r ∨
      ∃ z ∈ q.support, ∃ r' : G.Walk u z, cost a r' ≤ cost a' r := by
  induction r with
  | nil => exact Or.inl rfl
  | @cons s t _ had r ih =>
    by_cases he : s(s, t) ∈ q.edges
    · exact Or.inr ⟨s, q.fst_mem_support_of_mem_edges he, Walk.nil, cost_nonneg ha' _⟩
    rw [cost_cons, cost_cons, h _ he]
    rcases ih (q := q) h with hcost | ⟨z, hz, r', hcost⟩
    · exact Or.inl (congrArg (_ + ·) hcost)
    · refine Or.inr ⟨z, hz, r'.cons had, ?_⟩
      rw [cost_cons]
      exact add_le_add le_rfl hcost

namespace Best

theorem first_stable (h : Best a (p.append q)) (hp : (p.append q).IsPath)
    (ha : ∀ e, 0 ≤ a e) (ha' : ∀ e, 0 ≤ a' e)
    (he : ∀ e ∉ q.edges, a' e = a e) : Best a' p := by
  intro r
  have hd := ((isTrail_append p q).mp hp.isTrail).2.2
  rw [cost_congr (p := p) (fun e hm => he e (hd hm))]
  rcases first_contact ha' he r with hr | ⟨z, hz, r', hle⟩
  · rw [hr]
    exact h.first r
  · exact (h.to_later ha hz r').trans hle

theorem last_stable (h : Best a (p.append q)) (hp : (p.append q).IsPath)
    (ha : ∀ e, 0 ≤ a e) (ha' : ∀ e, 0 ≤ a' e)
    (he : ∀ e ∉ p.edges, a' e = a e) : Best a' q := by
  have hr := h.reverse
  have hpr := hp.reverse
  rw [reverse_append] at hr hpr
  have ht := hr.first_stable hpr ha ha' (fun e hm => he e (by simpa using hm))
  simpa only [reverse_reverse] using ht.reverse

/-- Compare the total savings on a competitor with those on the chosen path. -/
theorem decrease (h : Best a p) (hp : p.IsPath) (ha' : ∀ e, 0 ≤ a' e)
    (hle : ∀ e, a' e ≤ a e) (he : ∀ e ∉ p.edges, a' e = a e) : Best a' p := by
  apply best_of_paths ha'
  intro r hr
  let s := r.edges.toFinset
  let t := p.edges.toFinset
  let g := fun e => a e - a' e
  have hsum : ∑ e ∈ s, g e ≤ ∑ e ∈ t, g e := by
    have h1 : ∑ e ∈ s ∩ t, g e = ∑ e ∈ s, g e := by
      apply sum_subset inter_subset_left
      intro e hes hen
      have hn : e ∉ t := fun het => hen (mem_inter.mpr ⟨hes, het⟩)
      exact sub_eq_zero.mpr (he e (fun h => hn (List.mem_toFinset.mpr h))).symm
    rw [← h1]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun e _ _ => sub_nonneg.mpr (hle e))
  unfold g s t at hsum
  rw [sum_sub_distrib, sum_sub_distrib, ← cost_as_sum hr, ← cost_as_sum hr,
    ← cost_as_sum hp, ← cost_as_sum hp] at hsum
  exact (sub_le_sub_iff_left (cost a r)).mp
    (hsum.trans (sub_le_sub (h r) le_rfl))

end Best

end LatticeFPP
