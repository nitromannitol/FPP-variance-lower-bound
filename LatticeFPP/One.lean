module

public import LatticeFPP.Moves

@[expose] public section

/-!
# Lowering one positive digit

Restrict to the first L positions of the current block. Every ready input
gives at least L/2 distinct outputs. The path is unchanged, so at a given
output the possible preimages are indexed by the same L positions.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP.Network

variable {V : Type*} [Fintype V] {Q : ℕ} (N : Network V)

def Single (B : Span) (L : ℕ) (x y : Cfg V Q) : Prop :=
  ∃ e ∈ (Span.chunk B.lo L).edges (N.walk x).edges, Pay {e} x y

variable {N} {B : Span} {L j : ℕ} {x y : Cfg V Q} {u : Finset (Cfg V Q)}

theorem Single.move (h : N.Single B L x y) (hb : B.lo + L ≤ B.hi) : N.Move B 1 x y := by
  obtain ⟨e, he, hp⟩ := h
  have hi : (Span.chunk B.lo L).inside B := ⟨le_rfl, hb⟩
  exact ⟨{e}, singleton_subset_iff.mpr (hi.edges _ he), card_singleton _, hp⟩

theorem single_left (hr : N.Ready B L x) (hx : x ∈ u) (hb : B.lo + L ≤ B.hi) (j : ℕ) :
    (L : ℝ) / 2 ≤ mass (((N.ask Q L j B 1).out u).filter (N.Single B L x)) := by
  let S := ((Span.chunk B.lo L).edges (N.walk x).edges).filter fun e => 0 < (x e).val
  let q := fun e => lower {e} x
  have hp : ∀ e ∈ S, Pay {e} x (q e) := by
    intro e he
    apply Pay.possible
    intro f hf
    rw [mem_singleton.mp hf]
    exact (mem_filter.mp he).2
  have hcount : L ≤ 2 * S.card := hr B.lo ⟨le_rfl, hb⟩
  have hleft : (L : ℝ) / 2 ≤ mass S := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, mass]
    exact_mod_cast hcount
  refine hleft.trans (mass_inject q ?_ ?_)
  · intro e he
    have h : N.Single B L x (q e) := ⟨e, (mem_filter.mp he).1, hp e he⟩
    exact mem_filter.mpr ⟨Request.mem_out.mpr ⟨x, hx, h.move hb⟩, h⟩
  · intro e he f hf heq
    have h := hp e he
    rw [heq] at h
    exact singleton_injective (h.unique (hp f hf))

theorem single_right (N : Network V) (hb : B.lo + L ≤ B.hi) (u : Finset (Cfg V Q))
    (y : Cfg V Q) : mass (u.filter fun x => N.Single B L x y) ≤ L := by
  let S := (Span.chunk B.lo L).edges (N.walk y).edges
  let q := fun e => restore {e} y
  have hsub : (u.filter fun x => N.Single B L x y) ⊆ S.image q := by
    intro x hx
    have ht := (mem_filter.mp hx).2
    have hp := (ht.move hb).common.path
    obtain ⟨e, he, h⟩ := ht
    rw [hp] at he
    exact mem_image.mpr ⟨e, he, h.recover⟩
  have hlen : S.card ≤ L := Span.chunk_card (N.walk y).edges (N.nodup y) B.lo L
  have hsize : mass S ≤ (L : ℝ) := Nat.cast_le.mpr hlen
  have him : mass (S.image q) ≤ mass S := Nat.cast_le.mpr card_image_le
  exact (mass_mono hsub).trans (him.trans hsize)

theorem one_step (N : Network V) (j : ℕ) (hL : 0 < L) (hb : B.lo + L ≤ B.hi)
    (u : Finset (Cfg V Q)) (hu : ∀ x ∈ u, N.Ready B L x) :
    mass u ≤ 2 * mass ((N.ask Q L j B 1).out u) := by
  have h := count_relation u ((N.ask Q L j B 1).out u) (N.Single B L)
    (fun x hx => single_left (hu x hx) hx hb j) (fun y _ => N.single_right hb u y)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hL : (0 : ℝ) < L)
  linarith only [h]

end LatticeFPP.Network
