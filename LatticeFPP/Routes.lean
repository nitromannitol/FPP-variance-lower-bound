module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# Minimum-cost walks and stability of an initial part

The cost may take values in a linearly ordered additive group. We shall
use a lexicographic group to separate ties at equal passage time.
-/

open SimpleGraph SimpleGraph.Walk
open scoped Classical

noncomputable section

namespace LatticeFPP

variable {V A : Type*} {G : SimpleGraph V} {u v w : V}

/-- A simple path with given endpoints is determined by its edge set.
In fact inclusion of the edge sets suffices. -/
theorem path_eq_of_edges {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (h : p.edges ⊆ q.edges) : p = q := by
  induction p with
  | nil => exact (isPath_iff_nil.mp hq).eq_nil.symm
  | @cons a b c hab p ih =>
    have hem : s(a, b) ∈ q.edges := h (by simp)
    have he := hq.eq_snd_of_mem_edges hem
    cases q with
    | nil => simp at hem
    | @cons _ d _ had q =>
      rw [snd_cons] at he
      subst d
      congr 1
      refine ih hp.of_cons hq.of_cons ?_
      intro e he
      have hne := (List.nodup_cons.mp hp.isTrail.edges_nodup).1
      have he' := h (show e ∈ (p.cons hab).edges by simpa only [edges_cons, List.mem_cons]
        using (Or.inr he : e = s(a, b) ∨ e ∈ p.edges))
      exact (List.mem_cons.mp he').resolve_left (fun h' => hne (h' ▸ he))

variable [AddCommGroup A]

/-- Sum of the weights, with multiplicities, on an undirected walk. -/
def cost (wgt : Sym2 V → A) (p : G.Walk u v) : A := (p.edges.map wgt).sum

@[simp] theorem cost_nil (a : Sym2 V → A) :
    cost a (Walk.nil : G.Walk u u) = 0 := rfl

@[simp] theorem cost_cons (a : Sym2 V → A) (h : G.Adj u v) (p : G.Walk v w) :
    cost a (p.cons h) = a s(u, v) + cost a p := by simp [cost]

@[simp] theorem cost_append (a : Sym2 V → A) (p : G.Walk u v) (q : G.Walk v w) :
    cost a (p.append q) = cost a p + cost a q := by simp [cost]

@[simp] theorem cost_reverse (a : Sym2 V → A) (p : G.Walk u v) :
    cost a p.reverse = cost a p := by simp [cost]

variable {a a' : Sym2 V → A} {p : G.Walk u v} {q : G.Walk v w}

variable [LinearOrder A] [IsOrderedCancelAddMonoid A]

theorem cost_nonneg (ha : ∀ e, 0 ≤ a e) (p : G.Walk u v) : 0 ≤ cost a p := by
  apply List.sum_nonneg
  intro b hb
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
  exact ha e

omit [LinearOrder A] [IsOrderedCancelAddMonoid A] in
theorem cost_congr (h : ∀ e ∈ p.edges, a' e = a e) : cost a' p = cost a p := by
  rw [cost, cost, List.map_congr_left h]

theorem cost_bypass (ha : ∀ e, 0 ≤ a e) (p : G.Walk u v) :
    cost a p.bypass ≤ cost a p := by
  apply ((edges_bypass_sublist_edges p).map a).sum_le_sum
  intro b hb
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb
  exact ha e

/-- Minimum among all walks with the same endpoints. -/
def Best (a : Sym2 V → A) (p : G.Walk u v) : Prop :=
  ∀ r : G.Walk u v, cost a p ≤ cost a r

/-- It suffices to test simple paths. -/
theorem best_of_paths (ha : ∀ e, 0 ≤ a e)
    (h : ∀ r : G.Walk u v, r.IsPath → cost a p ≤ cost a r) : Best a p :=
  fun r => (h r.bypass r.bypass_isPath).trans (cost_bypass ha r)

theorem exists_best [Fintype V] (ha : ∀ e, 0 ≤ a e) (h : Nonempty (G.Walk u v)) :
    ∃ p : G.Walk u v, p.IsPath ∧ Best a p := by
  obtain ⟨q⟩ := h
  have hn : (Finset.univ : Finset (G.Path u v)).Nonempty := ⟨q.toPath, Finset.mem_univ _⟩
  obtain ⟨z, -, hz⟩ := Finset.exists_min_image _
    (fun z : G.Path u v => cost a z.val) hn
  exact ⟨z.val, z.property, best_of_paths ha (fun r hr => hz ⟨r, hr⟩ (Finset.mem_univ _))⟩

namespace Best

omit [IsOrderedCancelAddMonoid A] in
theorem reverse (h : Best a p) : Best a p.reverse := by
  intro r
  simpa only [cost_reverse] using h r.reverse

theorem first (h : Best a (p.append q)) : Best a p := by
  intro r
  simpa only [cost_append, add_le_add_iff_right] using h (r.append q)

theorem last (h : Best a (p.append q)) : Best a q := by
  intro r
  simpa only [cost_append, add_le_add_iff_left] using h (p.append r)

/-- Any route to a vertex of the second piece pays at least the cost of
the first piece. -/
theorem to_later (h : Best a (p.append q)) (ha : ∀ e, 0 ≤ a e)
    {z : V} (hz : z ∈ q.support) (r : G.Walk u z) : cost a p ≤ cost a r := by
  have h' : Best a ((p.append (q.takeUntil z hz)).append (q.dropUntil z hz)) := by
    rw [← append_assoc, take_spec]
    exact h
  have hle := h'.first r
  rw [cost_append] at hle
  exact (le_add_of_nonneg_right (cost_nonneg ha _)).trans hle

end Best

end LatticeFPP
