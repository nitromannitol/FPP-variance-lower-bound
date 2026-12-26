module

public import LatticeFPP.Ties
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# A finite network with a uniform digit on each edge

A configuration assigns one of Q digits to each unordered vertex pair.
Unused coordinates do not enter the passage time. The weight at an edge
is its fixed positive base plus the digit. This allows different fixed
offsets on different edges.
-/

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

noncomputable section

namespace LatticeFPP

abbrev Cfg (V : Type*) (Q : ℕ) := Sym2 V → Fin Q

structure Network (V : Type*) where
  graph : SimpleGraph V
  src : V
  dst : V
  connected : Nonempty (graph.Walk src dst)
  base : Sym2 V → ℝ
  positive : ∀ e, 0 < base e

namespace Network

variable {V : Type*} {Q : ℕ} (N : Network V)

/-- The random weight when the edge configuration is x. -/
def weight (x : Cfg V Q) (e : Sym2 V) : ℝ := N.base e + (x e).val

theorem weight_pos (x : Cfg V Q) (e : Sym2 V) : 0 < N.weight x e :=
  add_pos_of_pos_of_nonneg (N.positive _) (Nat.cast_nonneg _)

theorem weight_eq {x y : Cfg V Q} {e : Sym2 V} (h : x e = y e) :
    N.weight x e = N.weight y e := by rw [weight, weight, h]

variable [Fintype V]

/-- The walk chosen by the additive ordering of tied paths. -/
def walk (x : Cfg V Q) : N.graph.Walk N.src N.dst :=
  (select _ N.connected (N.weight x) (N.weight_pos x)).walk

theorem simple (x : Cfg V Q) : (N.walk x).IsPath :=
  (select _ N.connected (N.weight x) (N.weight_pos x)).simple

theorem nodup (x : Cfg V Q) : (N.walk x).edges.Nodup :=
  (N.simple x).isTrail.edges_nodup

theorem best (x : Cfg V Q) : Best (toll (N.weight x)) (N.walk x) :=
  (select _ N.connected (N.weight x) (N.weight_pos x)).best

/-- Real minimum time on the graph. -/
def time (x : Cfg V Q) : ℝ := cost (N.weight x) (N.walk x)

theorem time_le (x : Cfg V Q) (p : N.graph.Walk N.src N.dst) :
    N.time x ≤ cost (N.weight x) p := (N.best x).real p

theorem walk_decrease {x y : Cfg V Q} (hle : ∀ e, (y e).val ≤ (x e).val)
    (he : ∀ e ∉ (N.walk x).edges, y e = x e) : N.walk y = N.walk x := by
  apply (N.best y).unique _ (N.simple y) (N.simple x)
  exact (N.best x).decrease (N.simple x) (toll_nonneg (N.weight_pos y))
    (fun e => toll_mono (add_le_add le_rfl (Nat.cast_le.mpr (hle e))))
    (fun e h => toll_eq (N.weight_eq (he e h)))

/-- Same chosen path and the same configuration off the path. -/
structure Common (x y : Cfg V Q) : Prop where
  path : N.walk x = N.walk y
  off : ∀ e ∉ (N.walk x).edges, x e = y e

/-- Use x up to the cut and use y on the remaining part of the selected path. -/
def mix (k : ℕ) (x y : Cfg V Q) : Cfg V Q :=
  fun e => if e ∈ (N.walk x).edges.drop k then y e else x e

/-- A path with two optimal pieces meeting at z. -/
def Through (x : Cfg V Q) (z : V) (p : N.graph.Walk N.src N.dst) : Prop :=
  ∃ l : N.graph.Walk N.src z, ∃ r : N.graph.Walk z N.dst,
    l.append r = p ∧ Best (toll (N.weight x)) l ∧ Best (toll (N.weight x)) r

variable {N} {x y z : Cfg V Q}

theorem Common.refl (N : Network V) (x : Cfg V Q) : N.Common x x :=
  ⟨rfl, fun _ _ => rfl⟩

theorem Common.symm (h : N.Common x y) : N.Common y x :=
  ⟨h.path.symm, fun e he => (h.off e (by rwa [h.path])).symm⟩

theorem Common.trans (h : N.Common x y) (h' : N.Common y z) : N.Common x z :=
  ⟨h.path.trans h'.path,
    fun e he => (h.off e he).trans (h'.off e (by rwa [← h.path]))⟩

theorem mix_early (N : Network V) (k : ℕ) (x y : Cfg V Q) (e : Sym2 V)
    (h : e ∉ (N.walk x).edges.drop k) : N.mix k x y e = x e := ite_eq_right h

theorem mix_late (N : Network V) (k : ℕ) (x y : Cfg V Q) (e : Sym2 V)
    (h : e ∈ (N.walk x).edges.drop k) : N.mix k x y e = y e := ite_eq_left h

theorem Common.mix_right (h : N.Common x y) (k : ℕ) (e : Sym2 V)
    (he : e ∉ ((N.walk x).take k).edges) : N.mix k x y e = y e := by
  by_cases h' : e ∈ (N.walk x).edges.drop k
  · exact N.mix_late _ _ _ _ h'
  rw [N.mix_early _ _ _ _ h']
  apply h.off
  rw [← append_take_drop_eq (N.walk x) k, edges_append, edges_drop]
  exact fun hm => h' ((List.mem_append.mp hm).resolve_left he)

theorem Through.unique {w : V} {p q : N.graph.Walk N.src N.dst}
    (h : N.Through x w p) (h' : N.Through x w q) (hp : p.IsPath) (hq : q.IsPath) :
    p = q := by
  obtain ⟨a, b, rfl, ha, hb⟩ := h
  obtain ⟨a', b', rfl, ha', hb'⟩ := h'
  rw [ha.unique ha' hp.of_append_left hq.of_append_left,
    hb.unique hb' hp.of_append_right hq.of_append_right]

/-- Both pieces of the common path are selected optimizers in the mixed
environment. The entire path need not be optimal there. -/
theorem Common.through (h : N.Common x y) (k : ℕ) :
    N.Through (N.mix k x y) ((N.walk x).getVert k) (N.walk x) := by
  let p := N.walk x
  have hs : ((p.take k).append (p.drop k)).IsPath := by
    rw [append_take_drop_eq]
    exact N.simple x
  have h1 : Best (toll (N.weight x)) ((p.take k).append (p.drop k)) := by
    rw [append_take_drop_eq]
    exact N.best x
  have h2 : Best (toll (N.weight y)) ((p.take k).append (p.drop k)) := by
    rw [append_take_drop_eq, show p = N.walk y from h.path]
    exact N.best y
  refine ⟨p.take k, p.drop k, p.append_take_drop_eq k, ?_, ?_⟩
  · refine h1.first_stable hs (toll_nonneg (N.weight_pos x)) (toll_nonneg (N.weight_pos _)) ?_
    intro e he
    rw [edges_drop] at he
    exact toll_eq (N.weight_eq (N.mix_early _ _ _ _ he))
  · exact h2.last_stable hs (toll_nonneg (N.weight_pos y)) (toll_nonneg (N.weight_pos _))
      (fun e he => toll_eq (N.weight_eq (h.mix_right k e he)))

end Network

end LatticeFPP
