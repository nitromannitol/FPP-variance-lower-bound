module

public import LatticeFPP.Sparse
public import LatticeFPP.Hierarchy

@[expose] public section

/-!
# Probability of a sparse segment on some simple path

Summing over all pairs of vertices costs an inessential quadratic factor
in the number of vertices. The exponential factor depends only on the
maximum degree and the size of the digit alphabet.
-/

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

noncomputable section

namespace LatticeFPP

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {Q D L : ℕ} {u v : V}

/-- Number of length-L walks between two specified vertices. -/
theorem walk_count (hD : ∀ w, G.degree w ≤ D) (u v : V) (L : ℕ) :
    (G.finsetWalkLength L u v).card ≤ D ^ L := by
  induction L generalizing u with
  | zero =>
    rw [finsetWalkLength, pow_zero]
    split
    · subst u
      simp
    · simp
  | succ L ih =>
    rw [finsetWalkLength, pow_succ']
    apply le_trans card_biUnion_le
    apply le_trans (b := ∑ _ : G.neighborSet u, D ^ L)
    · apply sum_le_sum
      intro w _
      rw [card_map]
      exact ih w
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, card_neighborSet_eq_degree]
    exact Nat.mul_le_mul_right _ (hD u)

/-- Configurations with a sparse simple path between the prescribed endpoints. -/
def badPair (Q L : ℕ) (u v : V) : Finset (Cfg V Q) :=
  ((G.finsetWalkLength L u v).filter fun p => p.IsPath).biUnion
    fun p => sparse Q p.edges.toFinset

theorem bad_pair_count (hD : ∀ w, G.degree w ≤ D) (hd : 0 < D)
    (hQ : (4*D)^2 ≤ Q) (u v : V) (L : ℕ) :
    2 ^ L * (badPair G Q L u v).card ≤ (univ : Finset (Cfg V Q)).card := by
  let s := (G.finsetWalkLength L u v).filter fun p => p.IsPath
  have hcard : s.card ≤ D ^ L := (card_filter_le _ _).trans (walk_count G hD u v L)
  have h : ∀ p ∈ s, (2*D) ^ L * (sparse Q p.edges.toFinset).card ≤
      (univ : Finset (Cfg V Q)).card := by
    intro p hp
    obtain ⟨hm, hs⟩ := mem_filter.mp hp
    have ht := sparse_count p.edges.toFinset hd hQ
    rw [List.toFinset_card_of_nodup hs.isTrail.edges_nodup, length_edges,
      mem_finsetWalkLength_iff.mp hm] at ht
    exact ht
  let event := fun p : G.Walk u v => sparse Q p.edges.toFinset
  have hcover : badPair G Q L u v ⊆ s.biUnion event := Subset.rfl
  have ht := union_bound (s := s) (u := badPair G Q L u v)
    (r := (2*D)^L) (N := (univ : Finset (Cfg V Q)).card) event hcover h
  have hsum := ht.trans (Nat.mul_le_mul_right _ hcard)
  rw [mul_comm 2 D, mul_pow, mul_assoc] at hsum
  exact Nat.le_of_mul_le_mul_left hsum (by positivity)

/-- All configurations having at least one sparse simple path. -/
def bad (Q L : ℕ) : Finset (Cfg V Q) :=
  (univ : Finset (V × V)).biUnion fun w => badPair G Q L w.1 w.2

theorem bad_count (hD : ∀ w, G.degree w ≤ D) (hd : 0 < D)
    (hQ : (4*D)^2 ≤ Q) (L : ℕ) :
    2 ^ L * (bad G Q L).card ≤ (Fintype.card V)^2 * (univ : Finset (Cfg V Q)).card := by
  rw [sq, ← Fintype.card_prod, ← card_univ]
  exact union_bound _ Subset.rfl (fun w _ => bad_pair_count G hD hd hQ w.1 w.2 L)

theorem dense {x : Cfg V Q} (hx : x ∉ bad G Q L) (p : G.Walk u v)
    (hp : p.IsPath) (hlen : p.length = L) :
    L ≤ 2 * (p.edges.toFinset.filter fun e => 0 < (x e).val).card := by
  by_contra! hbad
  apply hx
  refine mem_biUnion.mpr ⟨(u,v), mem_univ _, mem_biUnion.mpr
    ⟨p, mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr hlen, hp⟩, ?_⟩⟩
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, length_edges, hlen]
  exact hbad

namespace Network

variable (N : Network V) {J : ℕ}

/-- No restriction to a predetermined choice of optimizer. -/
theorem dense_ready {x : Cfg V Q} (hx : x ∉ bad N.graph Q L)
    (hlen : L * 3 ^ J ≤ (N.walk x).length) : x ∈ N.readySet Q L J := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro i hi
  have hle : i + L ≤ (N.walk x).length := hi.2.trans hlen
  let p := ((N.walk x).drop i).take L
  have hlen' : p.length = L := by
    rw [take_length, drop_length]
    exact min_eq_left (by omega)
  have ht := dense N.graph hx p (((N.simple x).drop i).take L) hlen'
  have he : (Span.chunk i L).edges (N.walk x).edges = p.edges.toFinset := by
    rw [Span.chunk_eq _ (N.nodup x)]
    ext e
    simp only [p, edges_take, edges_drop, List.mem_toFinset]
  rwa [he]

end Network

end LatticeFPP
