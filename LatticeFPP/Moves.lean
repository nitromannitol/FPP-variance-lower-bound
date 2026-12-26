module

public import LatticeFPP.Digits
public import LatticeFPP.Segments
public import LatticeFPP.Request
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Exact reductions of the passage time

Each request permits lowering any h distinct positive digits in its
span by one unit. A later request is allowed to use the path chosen in
the modified field. It is the original path by stability.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP.Network

variable {V : Type*} [Fintype V] {Q : ℕ} (N : Network V)

/-- The chosen path has enough nonzero digits on each length L subinterval. -/
def Ready (B : Span) (L : ℕ) (x : Cfg V Q) : Prop :=
  ∀ i, (Span.chunk i L).inside B →
    L ≤ 2 * (((Span.chunk i L).edges (N.walk x).edges).filter fun e => 0 < (x e).val).card

def Move (B : Span) (h : ℕ) (x y : Cfg V Q) : Prop :=
  ∃ S ⊆ B.edges (N.walk x).edges, S.card = h ∧ Pay S x y

/-- A concrete request for h decrements on the chosen path. -/
def ask (Q L j : ℕ) (B : Span) (h : ℕ) : Request (Cfg V Q) where
  depth := j
  rank := Nat.clog 2 h
  cuts := B.cuts
  accepts := N.Ready B L
  move := N.Move B h

variable {N} {B C D : Span} {L j h g k : ℕ} {x y z : Cfg V Q} {e : Sym2 V}

theorem Move.common (hm : N.Move B h x y) : N.Common x y := by
  obtain ⟨S, hS, -, hp⟩ := hm
  have he : ∀ e ∉ (N.walk x).edges, x e = y e :=
    fun _ he => hp.off (fun hs => he (Span.in_path (hS hs)))
  exact ⟨(N.walk_decrease hp.le (fun _ h => (he _ h).symm)).symm, he⟩

theorem Move.time (hm : N.Move B h x y) : N.time y = N.time x - h := by
  have he := hm.common.path
  obtain ⟨S, hS, hcard, hp⟩ := hm
  have hsub : S ⊆ (N.walk x).edges.toFinset :=
    fun _ hs => List.mem_toFinset.mpr (Span.in_path (hS hs))
  have hdiff : ∑ e ∈ (N.walk x).edges.toFinset, (N.weight x e - N.weight y e) = (h : ℝ) := by
    rw [← sum_subset hsub (fun e _ hen => sub_eq_zero.mpr (N.weight_eq (hp.off hen)))]
    calc
      _ = ∑ _ ∈ S, (1 : ℝ) := by
        apply sum_congr rfl
        intro e hes
        rw [weight, weight, hp.at_edge hes, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard, mul_one]
  rw [sum_sub_distrib, ← cost_as_sum (N.simple x), ← cost_as_sum (N.simple x)] at hdiff
  rw [Network.time, Network.time, ← he]
  linarith only [hdiff]

theorem Move.later (hm : N.Move D h x y) (hk : k ≤ D.lo) :
    N.observe k x = N.observe k y := by
  refine observe_eq.mpr ⟨hm.common.path, ?_⟩
  obtain ⟨S, hS, -, hp⟩ := hm
  exact fun _ he => hp.off (fun hs => he (Span.after (hS hs) hk))

theorem Ready.shrink (hr : N.Ready B L x) (hc : C.inside B) : N.Ready C L x :=
  fun _ hi => hr _ (hi.trans hc)

theorem Ready.inherit (hr : N.Ready B L x) (hc : C.inside B) (hcd : C.before D)
    (hm : N.Move D h x y) : N.Ready C L y := by
  intro i hi
  rw [← hm.common.path]
  have hkey := (observe_eq.mp (hm.later hcd)).2
  have he : ∀ e ∈ (Span.chunk i L).edges (N.walk x).edges, x e = y e :=
    fun e he => hkey e (Span.prior he hi.2)
  refine (hr.shrink hc i hi).trans_eq ?_
  congr 2
  exact filter_congr (fun e he' => by rw [he e he'])

theorem Move.larger (hm : N.Move C h x y) (hc : C.inside B) : N.Move B h x y := by
  obtain ⟨S, hS, hcard, hp⟩ := hm
  exact ⟨S, hS.trans (hc.edges _), hcard, hp⟩

theorem Move.combine (hm : N.Move D h x y) (hm' : N.Move C g y z) (hc : C.inside B)
    (hd : D.inside B) (hcd : C.before D) : N.Move B (h + g) x z := by
  obtain ⟨T, hT, ht, hp'⟩ := hm'
  rw [← hm.common.path] at hT
  obtain ⟨S, hS, hs, hp⟩ := hm
  have hdis := (hcd.disjoint _).symm.mono hS hT
  exact ⟨S ∪ T, union_subset (hS.trans (hd.edges _)) (hT.trans (hc.edges _)),
    by rw [card_union_of_disjoint hdis, hs, ht], hp.join hp' hdis⟩

/-- An earlier move applies unchanged to each configuration with the same key.
The map on these configurations has a left inverse. -/
theorem Move.copy (hm : N.Move B h x y) (hk : B.hi ≤ k) :
    ∃ q : Cfg V Q → Cfg V Q, Set.InjOn q {z | N.observe k z = N.observe k x} ∧
      ∀ z, N.observe k z = N.observe k x →
        N.Move B h z (q z) ∧ N.observe k (q z) = N.observe k y := by
  have hxy := hm.common.path
  obtain ⟨S, hS, hs, hp⟩ := hm
  have hpay : ∀ z, N.observe k z = N.observe k x → Pay S z (lower S z) := by
    intro z hz
    apply Pay.possible
    intro e he
    have heq := (observe_eq.mp hz.symm).2 e (Span.prior (hS he) hk)
    rw [← heq]
    exact hp.pos he
  refine ⟨lower S, ?_, ?_⟩
  · intro z hz z' hz' he
    rw [← (hpay z hz).recover, he, (hpay z' hz').recover]
  intro z hz
  obtain ⟨hpz, hkey⟩ := observe_eq.mp hz
  have hm' : N.Move B h z (lower S z) := ⟨S, by rwa [hpz], hs, hpay z hz⟩
  refine ⟨hm', observe_eq.mpr ⟨hm'.common.path.symm.trans (hpz.trans hxy), ?_⟩⟩
  intro e he
  rw [← hm'.common.path] at he
  apply Fin.ext
  have h1 := hp e
  have h2 := hpay z hz e
  rw [hkey e he] at h2
  omega

end LatticeFPP.Network
