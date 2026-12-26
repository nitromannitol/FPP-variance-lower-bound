module

public import LatticeFPP.Grid
public import LatticeFPP.GraphPower
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Passage times

The infinite-lattice passage time is the infimum of costs of all finite
walks. On finite graphs we also consider the infimum over simple paths.
For weights in [1,2] the lattice passage time agrees pointwise with the
finite simple-path observable in the box of radius 2n.
-/

open SimpleGraph SimpleGraph.Walk MeasureTheory
open scoped Classical

noncomputable section

namespace LatticeFPP

variable {V W : Type*} {G : SimpleGraph V} {u v : V} {d n : ℕ}

/-- Infimum of passage times of all walks from zero to n along axis i. -/
def passage (i : Fin d) (n : ℕ) (a : Sym2 (Point d) → ℝ) : ℝ :=
  ⨅ p : (grid d).Walk 0 (along i n), cost a p

/-- An observable defined by the finite family of simple paths. -/
def pathTime (G : SimpleGraph V) (u v : V) (a : Sym2 V → ℝ) : ℝ :=
  ⨅ p : G.Path u v, cost a p.val

theorem pathTime_eq {a : Sym2 V → ℝ} {p : G.Walk u v} (hs : p.IsPath) (h : Best a p) :
    pathTime G u v a = cost a p := by
  have hmin : IsLeast (Set.range (fun z : G.Path u v => cost a z.val)) (cost a p) := by
    refine ⟨⟨⟨p, hs⟩, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact h _
  exact hmin.csInf_eq

theorem cost_map {H : SimpleGraph W} (f : G →g H) (a : Sym2 W → ℝ) (p : G.Walk u v) :
    cost a (p.map f) = cost (a ∘ Sym2.map f) p := by
  rw [cost, edges_map, List.map_map, cost]

theorem cost_bounds (a : Sym2 V → ℝ) (ha : ∀ e, a e ∈ Set.Icc (1:ℝ) 2)
    (p : G.Walk u v) : (p.length : ℝ) ≤ cost a p ∧ cost a p ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons x y _ _ p ih =>
    rw [cost_cons, length_cons, Nat.cast_add, Nat.cast_one]
    obtain ⟨h1, h2⟩ := ha s(x,y)
    constructor <;> linarith only [h1, h2, ih.1, ih.2]

/-- Inclusion of unordered pairs, also defined on pairs that are not adjacent. -/
def boxEdges (d n : ℕ) : Sym2 (Box d n) → Sym2 (Point d) := Sym2.map (includeBox d n)

theorem boxEdges_injective (d n : ℕ) : Function.Injective (boxEdges d n) :=
  Sym2.map.injective Subtype.val_injective

/-- Exact reduction of lattice FPP to the finite graph. -/
theorem finite_box (i : Fin d) (n : ℕ) (a : Sym2 (Point d) → ℝ)
    (ha : ∀ e, a e ∈ Set.Icc (1:ℝ) 2) :
    passage i n a =
      pathTime (boxGraph d n) (start d n) (finish i n) (a ∘ boxEdges d n) := by
  let b := a ∘ boxEdges d n
  have hpos : ∀ e, 0 ≤ b e := fun e => zero_le_one.trans (ha _).1
  obtain ⟨r, hr, hb⟩ := exists_best hpos ⟨straightBox i n⟩
  rw [pathTime_eq hr hb]
  have hstraight : (straightBox i n).map (includeBox d n) = straight i n :=
    map_induce _ _
  have htop : cost b r ≤ 2 * (n : ℝ) := by
    refine (hb (straightBox i n)).trans ?_
    change cost (a ∘ Sym2.map (includeBox d n)) (straightBox i n) ≤ _
    rw [← cost_map, hstraight]
    have ht := (cost_bounds a ha (straight i n)).2
    rw [straight_length] at ht
    exact ht
  have hmin : IsLeast (Set.range (fun p : (grid d).Walk 0 (along i n) => cost a p))
      (cost b r) := by
    refine ⟨⟨r.map (includeBox d n), cost_map _ _ _⟩, ?_⟩
    rintro _ ⟨p, rfl⟩
    by_cases hlen : p.length ≤ 2 * n
    · let p' := p.induce (cube d n) (in_cube hlen)
      have he : p'.map (includeBox d n) = p := map_induce _ _
      have hcost : cost a p = cost b p' := by
        exact (congrArg (cost a) he.symm).trans (cost_map (includeBox d n) a p')
      exact (hb p').trans_eq hcost.symm
    · have hle : 2 * (n:ℝ) ≤ p.length := by exact_mod_cast (lt_of_not_ge hlen).le
      exact htop.trans (hle.trans (cost_bounds a ha p).1)
  exact hmin.csInf_eq

theorem measurable_cost (p : G.Walk u v) : Measurable (fun a : Sym2 V → ℝ => cost a p) := by
  induction p with
  | nil => exact measurable_const
  | @cons x y _ _ p ih =>
    simp only [cost_cons]
    exact (measurable_pi_apply s(x,y)).add ih

theorem measurable_pathTime [Fintype V] (G : SimpleGraph V) (u v : V) :
    Measurable (pathTime G u v) :=
  Measurable.iInf (fun p : G.Path u v => measurable_cost p.val)

end LatticeFPP
