module

public import LatticeFPP.Network
public import LatticeFPP.Sections
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Encoding independent choices of the two parts of a path

A key gives the selected path, all weights off the path and the first k
path weights. A code consists of a vertex and a single configuration,
obtained by combining the observed data with a possible suffix.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP

theorem drop_subset {E : Type*} {i j : ℕ} (p : List E) (h : i ≤ j) :
    p.drop j ⊆ p.drop i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← List.drop_drop]
  exact List.drop_subset _ _

namespace Network

variable {V : Type*} [Fintype V] {Q : ℕ} (N : Network V)

abbrev Key (Q : ℕ) := N.graph.Walk N.src N.dst × (Sym2 V → Option (Fin Q))

def observe (k : ℕ) (x : Cfg V Q) : N.Key Q :=
  (N.walk x, fun e => if e ∈ (N.walk x).edges.drop k then none else some (x e))

def codes (k : ℕ) (x : Cfg V Q) : Finset (V × Cfg V Q) :=
  univ.filter fun r => ∃ y, N.Common x y ∧
    r = ((N.walk x).getVert k, N.mix k x y)

variable {N} {x y z : Cfg V Q} {k : ℕ}

theorem observe_eq : N.observe k x = N.observe k y ↔
    N.walk x = N.walk y ∧ ∀ e ∉ (N.walk x).edges.drop k, x e = y e := by
  unfold observe
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun e he => ?_⟩
    have ht := congrFun h e
    simpa only [← hp, ite_eq_right he, Option.some.injEq] using ht
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    funext e
    rw [← hp]
    by_cases he : e ∈ (N.walk x).edges.drop k
    · rw [ite_eq_left he, ite_eq_left he]
    · rw [ite_eq_right he, ite_eq_right he, h e he]

theorem common_of_observe (h : N.observe k x = N.observe k y) : N.Common x y :=
  ⟨(observe_eq.mp h).1, fun e he => (observe_eq.mp h).2 e
    (fun h' => he (List.drop_subset _ _ h'))⟩

theorem mix_of_observe (h : N.observe k x = N.observe k y) : N.mix k x y = y := by
  funext e
  by_cases he : e ∈ (N.walk x).edges.drop k
  · exact N.mix_late _ _ _ _ he
  exact (N.mix_early _ _ _ _ he).trans ((observe_eq.mp h).2 e he)

theorem observe_earlier {i j : ℕ} (hij : i ≤ j) (h : N.observe j x = N.observe j y) :
    N.observe i x = N.observe i y := by
  obtain ⟨hp, he⟩ := observe_eq.mp h
  exact observe_eq.mpr ⟨hp, fun e h' => he e (fun h'' => h' (drop_subset _ hij h''))⟩

theorem mem_codes {r : V × Cfg V Q} :
    r ∈ N.codes k x ↔ ∃ y, N.Common x y ∧ r = ((N.walk x).getVert k, N.mix k x y) := by
  simp only [codes, mem_filter, mem_univ, true_and]

theorem codes_full (N : Network V) (k : ℕ) (x : Cfg V Q) :
    mass (univ.filter fun y => N.observe k y = N.observe k x) ≤ mass (N.codes k x) := by
  refine mass_inject (fun y => ((N.walk x).getVert k, y)) ?_
    (fun _ _ _ _ h => congrArg Prod.snd h)
  intro y hy
  have he := (mem_filter.mp hy).2.symm
  exact mem_codes.mpr ⟨y, common_of_observe he, by rw [mix_of_observe he]⟩

theorem mix_again (h : N.walk x = N.walk y) (z : Cfg V Q) (k : ℕ) :
    N.mix k y (N.mix k x z) = N.mix k y z := by
  funext e
  by_cases he : e ∈ (N.walk y).edges.drop k
  · rw [N.mix_late _ _ _ _ he, N.mix_late k y z _ he,
      N.mix_late k x z _ (by rwa [h])]
  · rw [N.mix_early _ _ _ _ he, N.mix_early _ _ _ _ he]

/-- The size depends only on the selected path and exterior, even when
different weights were observed on the first part of the path. -/
theorem Common.codes_le (h : N.Common x y) (k : ℕ) :
    mass (N.codes k x) ≤ mass (N.codes k y) := by
  let q := fun (a : Cfg V Q) (r : V × Cfg V Q) => ((N.walk a).getVert k, N.mix k a r.2)
  have hinv : ∀ r ∈ N.codes k x, q x (q y r) = r := by
    intro r hr
    obtain ⟨z, -, rfl⟩ := mem_codes.mp hr
    simp only [q, mix_again h.path, mix_again h.path.symm]
  refine mass_inject (q y) ?_ ?_
  · intro r hr
    obtain ⟨z, hxz, rfl⟩ := mem_codes.mp hr
    exact mem_codes.mpr ⟨z, h.symm.trans hxz, Prod.ext rfl (mix_again h.path z k)⟩
  · intro r hr s hs he
    rw [← hinv _ hr, he, hinv _ hs]

theorem Common.codes_eq (h : N.Common x y) (k : ℕ) :
    mass (N.codes k x) = mass (N.codes k y) :=
  le_antisymm (h.codes_le k) (h.symm.codes_le k)

/-- The mixed environment and the vertex recover both path segments. -/
theorem decode (h : ¬Disjoint (N.codes k x) (N.codes k y)) :
    N.observe k x = N.observe k y := by
  obtain ⟨r, hr, hs⟩ := not_disjoint_iff.mp h
  obtain ⟨z, hz, rfl⟩ := mem_codes.mp hr
  obtain ⟨z', hz', he⟩ := mem_codes.mp hs
  obtain ⟨hv, hw⟩ := Prod.mk.inj he
  have h1 := hz.through k
  rw [hv, hw] at h1
  have hp := h1.unique (hz'.through k) (N.simple x) (N.simple y)
  refine observe_eq.mpr ⟨hp, ?_⟩
  intro e he
  have ht := congrFun hw e
  rw [N.mix_early _ _ _ _ he, N.mix_early k y z' _ (by rwa [← hp])] at ht
  exact ht

/-- Prefix system for the actual network. -/
def frame (N : Network V) (Q : ℕ) : Frame (Cfg V Q) (N.Key Q) (V × Cfg V Q) where
  key := N.observe
  codes := N.codes
  earlier _ _ h _ _ := observe_earlier h
  size k _ _ h := (common_of_observe h).codes_eq k
  full k x := by
    convert N.codes_full k x using 1
    congr 1
    ext y
    simp
  decode _ _ _ := decode

end Network

end LatticeFPP
