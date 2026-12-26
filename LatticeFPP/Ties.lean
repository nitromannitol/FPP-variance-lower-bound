module

public import LatticeFPP.Stability
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Consistent selection in the presence of ties

Order paths first by their actual cost and then lexicographically by
their vectors of edge counts. This secondary cost is additive, invariant
under reversal and unchanged when the real weights vary.
-/

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

noncomputable section

namespace LatticeFPP

/-- Costs with the auxiliary vector. -/
abbrev Bill (E : Type*) [Fintype E] := ℝ ×ₗ Lex (Fin (Fintype.card E) → ℤ)

variable {E : Type*} [Fintype E]

/-- Project to the actual passage time. -/
def primary : Bill E →+ ℝ where
  toFun z := (ofLex z).1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Read the multiplicity of an edge. -/
def tag (e : E) : Bill E →+ ℤ where
  toFun z := ofLex (ofLex z).2 (Fintype.equivFin E e)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A unit auxiliary contribution in the coordinate of the traversed edge. -/
def toll (a : E → ℝ) (e : E) : Bill E :=
  toLex (a e, toLex fun i => if (Fintype.equivFin E).symm i = e then 1 else 0)

theorem toll_tag (a : E → ℝ) (e e' : E) :
    tag e (toll a e') = if e = e' then 1 else 0 := by
  change (if (Fintype.equivFin E).symm (Fintype.equivFin E e) = e' then (1 : ℤ) else 0) = _
  rw [Equiv.symm_apply_apply]

theorem toll_nonneg {a : E → ℝ} (ha : ∀ e, 0 < a e) : ∀ e, 0 ≤ toll a e :=
  fun e => Prod.Lex.le_iff.mpr (Or.inl (ha e))

theorem toll_mono {a b : E → ℝ} {e : E} (h : a e ≤ b e) : toll a e ≤ toll b e := by
  rcases h.eq_or_lt with h' | h'
  · unfold toll
    rw [h']
  · exact Prod.Lex.le_iff.mpr (Or.inl h')

theorem toll_eq {a b : E → ℝ} {e : E} (h : a e = b e) : toll a e = toll b e :=
  le_antisymm (toll_mono h.le) (toll_mono h.ge)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V} {a : Sym2 V → ℝ}
    {p q : G.Walk u v}

theorem primary_cost (a : Sym2 V → ℝ) (p : G.Walk u v) :
    primary (cost (toll a) p) = cost a p := by
  induction p with
  | nil => rw [cost_nil, cost_nil, map_zero]
  | cons _ _ ih =>
    rw [cost_cons, cost_cons, map_add, ih]
    rfl

theorem tag_cost (a : Sym2 V → ℝ) (hp : p.IsPath) (e : Sym2 V) :
    tag e (cost (toll a) p) = if e ∈ p.edges then 1 else 0 := by
  rw [cost_as_sum hp, map_sum]
  simp only [toll_tag]
  by_cases he : e ∈ p.edges
  · rw [sum_eq_single_of_mem e (List.mem_toFinset.mpr he)]
    · simp [he]
    · exact fun _ _ hn => ite_eq_right (Ne.symm hn)
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro x hx
    exact ite_eq_right (show e ≠ x from fun h => he (h.symm ▸ List.mem_toFinset.mp hx))

theorem Best.real (h : Best (toll a) p) : Best a p := by
  intro q
  rw [← primary_cost, ← primary_cost a q]
  exact Prod.Lex.monotone_fst_ofLex (h q)

theorem Best.unique (h : Best (toll a) p) (h' : Best (toll a) q)
    (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  apply path_eq_of_edges hp hq
  intro e he
  have hcost := congrArg (tag e) (le_antisymm (h q) (h' p))
  rw [tag_cost a hp, tag_cost a hq, ite_eq_left he] at hcost
  by_contra hn
  rw [ite_eq_right hn] at hcost
  exact one_ne_zero hcost

/-- A selected path between two fixed vertices. -/
structure Route {V : Type*} [Fintype V] {G : SimpleGraph V} (a : Sym2 V → ℝ)
    (u v : V) where
  walk : G.Walk u v
  simple : walk.IsPath
  best : Best (toll a) walk

def select (G : SimpleGraph V) {u v : V} (h : Nonempty (G.Walk u v))
    (a : Sym2 V → ℝ) (ha : ∀ e, 0 < a e) : Route (G := G) a u v :=
  let hx := exists_best (toll_nonneg ha) h
  ⟨hx.choose, hx.choose_spec.1, hx.choose_spec.2⟩

end LatticeFPP
