import LatticeFPP.Network

/-!
# Lowering a collection of digits

The relation itself uses natural-number equality. Total functions on
configurations implement the forward operation where it is possible
and undo the operation on its image.
-/

open Finset
open scoped Classical

noncomputable section

namespace LatticeFPP

variable {V : Type*} {Q : ℕ}

def Pay (S : Finset (Sym2 V)) (x y : Cfg V Q) : Prop :=
  ∀ e, (x e).val = (y e).val + if e ∈ S then 1 else 0

def lower (S : Finset (Sym2 V)) (x : Cfg V Q) : Cfg V Q :=
  fun e => if e ∈ S then ⟨(x e).val - 1, by have := (x e).isLt; omega⟩ else x e

def restore (S : Finset (Sym2 V)) (y : Cfg V Q) : Cfg V Q :=
  fun e => if e ∈ S then
    if h : (y e).val + 1 < Q then ⟨(y e).val + 1, h⟩ else y e
  else y e

namespace Pay

variable {S T : Finset (Sym2 V)} {x y z : Cfg V Q} {e : Sym2 V}

theorem at_edge (h : Pay S x y) (he : e ∈ S) : (x e).val = (y e).val + 1 := by
  rw [h e, if_pos he]

theorem off (h : Pay S x y) (he : e ∉ S) : x e = y e := by
  apply Fin.ext
  rw [h e, if_neg he, add_zero]

theorem pos (h : Pay S x y) (he : e ∈ S) : 0 < (x e).val := by
  rw [h.at_edge he]
  exact Nat.succ_pos _

theorem le (h : Pay S x y) (e : Sym2 V) : (y e).val ≤ (x e).val :=
  (h e).symm ▸ Nat.le_add_right _ _

theorem possible (h : ∀ e ∈ S, 0 < (x e).val) : Pay S x (lower S x) := by
  intro e
  by_cases he : e ∈ S
  · simp only [lower, if_pos he]
    exact (Nat.sub_add_cancel (h e he)).symm
  · simp only [lower, if_neg he, add_zero]

theorem recover (h : Pay S x y) : restore S y = x := by
  funext e
  by_cases he : e ∈ S
  · have hlt : (y e).val + 1 < Q := (h.at_edge he) ▸ (x e).isLt
    simp only [restore, if_pos he, dif_pos hlt]
    exact Fin.ext (h.at_edge he).symm
  · rw [restore, if_neg he, h.off he]

theorem unique (h : Pay S x y) (h' : Pay T x y) : S = T := by
  ext e
  have h1 := h e
  have h2 := h' e
  split_ifs at h1 h2 <;> first | omega | simp_all

theorem join (h : Pay S x y) (h' : Pay T y z) (hd : Disjoint S T) : Pay (S ∪ T) x z := by
  intro e
  rw [h, h']
  by_cases hs : e ∈ S
  · have ht := disjoint_left.mp hd hs
    simp only [if_pos hs, if_neg ht, add_zero, if_pos (mem_union_left T hs)]
  · by_cases ht : e ∈ T
    · simp only [if_neg hs, if_pos ht, add_zero, if_pos (mem_union_right S ht)]
    · have hn : e ∉ S ∪ T := fun he => (mem_union.mp he).elim hs ht
      simp only [if_neg hs, if_neg ht, if_neg hn, add_zero]

end Pay

end LatticeFPP
