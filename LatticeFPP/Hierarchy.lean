module

public import LatticeFPP.One
public import LatticeFPP.Scheme

@[expose] public section

/-!
# Verification of all the requests for a finite network

At depth j each block is long enough to contain 3^(J-j) disjoint
length L intervals. A unit request needs just one such interval.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP

namespace Span

def Large (L J j : ℕ) (B : Span) : Prop := j ≤ J ∧ B.lo + L * 3 ^ (J - j) ≤ B.hi

variable {B : Span} {L J j : ℕ}

theorem Large.chunk_fits (h : B.Large L J j) : B.lo + L ≤ B.hi := by
  apply le_trans _ h.2
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity)) _

theorem Large.divide (h : B.Large L J j) (hj : j < J) :
    ∃ A C D : Span, A.Large L J (j+1) ∧ C.Large L J (j+1) ∧ D.Large L J (j+1) ∧
      A.inside B ∧ C.inside B ∧ D.inside B ∧ A.before C ∧ C.before D := by
  let w := L * 3 ^ (J - (j + 1))
  have hlt : B.lo + w * 3 ≤ B.hi := by
    have ht := h.2
    rw [show J - j = (J - (j+1)) + 1 by omega, pow_succ, ← mul_assoc] at ht
    exact ht
  refine ⟨⟨B.lo, B.lo + w⟩, ⟨B.lo + w, B.lo + 2 * w⟩,
    ⟨B.lo + 2 * w, B.lo + 3 * w⟩, ⟨hj, le_rfl⟩, ⟨hj, ?_⟩, ⟨hj, ?_⟩, ⟨le_rfl, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, le_rfl, le_rfl⟩ <;> dsimp only [w] at * <;> omega

end Span

namespace Network

variable {V : Type*} [Fintype V] (N : Network V) {Q L J j h g : ℕ} {B C D : Span}

def family (Q L J : ℕ) : Set (Request (Cfg V Q)) :=
  {b | ∃ j B h, B.Large L J j ∧ 1 ≤ h ∧ b = N.ask Q L j B h}

theorem member (Q : ℕ) (hb : B.Large L J j) (hh : 1 ≤ h) :
    N.ask Q L j B h ∈ N.family Q L J := ⟨j, B, h, hb, hh, rfl⟩

theorem child (Q L j : ℕ) (hc : C.inside B) (hr : Nat.clog 2 g ≤ Nat.clog 2 h) :
    (N.ask Q L j B h).Child (N.ask Q L (j+1) C g) :=
  ⟨rfl, hr, hc.cuts, fun _ hx => Ready.shrink hx hc⟩

theorem includes (Q L j h : ℕ) (hc : C.inside B) :
    (N.ask Q L j B h).Includes (N.ask Q L (j+1) C h) :=
  fun _ _ hm => Move.larger hm hc

theorem preserves (Q L j h g : ℕ) (hcd : C.before D) :
    (N.ask Q L j D h).Preserves (N.frame Q) (N.ask Q L j C g) :=
  fun _ _ hm _ hk => Move.later hm ((mem_Icc.mp hk).2.trans hcd)

theorem copies (Q L j h : ℕ) (hbc : B.before C) :
    (N.ask Q L j B h).Copies (N.frame Q) (N.ask Q L j C h) := by
  intro x y hm k hk
  change N.Move B h x y at hm
  have hle : B.hi ≤ k := Nat.le_trans hbc (mem_Icc.mp hk).1
  exact ⟨(hm.common.codes_eq k).ge, hm.copy hle⟩

/-- The counting hypotheses, now proved for the chosen shortest paths. -/
theorem scheme (Q J : ℕ) (hL : 0 < L) :
    Scheme (N.frame Q) (N.family Q L J) J := by
  constructor
  · rintro _ ⟨j, B, h, hb, -, rfl⟩
    exact ⟨B.lo, mem_Icc.mpr ⟨le_rfl, (Nat.le_add_right _ _).trans hb.chunk_fits⟩⟩
  · rintro _ ⟨j, B, h, hb, hh, rfl⟩ hr
    change Nat.clog 2 h = 0 at hr
    have hle := Nat.le_pow_clog (by decide : 1 < 2) h
    rw [hr, pow_zero] at hle
    rw [show h = 1 by omega]
    exact N.one_step j hL hb.chunk_fits
  · rintro _ ⟨j, B, h, hb, hh, rfl⟩ hj
    obtain ⟨A, M, D, ha, hc, hd, ia, ic, id, hac, hcd⟩ := hb.divide hj
    exact ⟨_, N.member Q ha hh, _, N.member Q hc hh, _, N.member Q hd hh,
      N.child Q L j ia le_rfl, N.child Q L j ic le_rfl, N.child Q L j id le_rfl,
      N.includes Q L j h ia, N.includes Q L j h ic, N.includes Q L j h id,
      N.copies Q L (j+1) h hac, N.preserves Q L (j+1) h h hcd⟩
  · rintro _ ⟨j, B, h, hb, hh, rfl⟩ hj hr
    obtain ⟨_, M, D, -, hc, hd, -, ic, id, -, hcd⟩ := hb.divide hj
    change 0 < Nat.clog 2 h at hr
    have h2 : 2 ≤ h := by
      by_contra! hn
      rw [show h = 1 by omega, Nat.clog_one_right] at hr
      omega
    obtain ⟨h1, h2'⟩ := Passage.Simple.smaller_rank h2
    refine ⟨_, N.member Q hc (show 1 ≤ h - h/2 by omega),
      _, N.member Q hd (show 1 ≤ h/2 by omega), N.child Q L j ic h2'.le,
      N.child Q L j id h1.le, h2', h1, N.preserves Q L (j+1) _ _ hcd,
      fun _ _ hacc hm => Ready.inherit hacc ic hcd hm, ?_⟩
    intro x y z hm hm'
    have ht := Move.combine hm hm' ic id hcd
    rw [show h/2 + (h-h/2) = h by omega] at ht
    exact ht

/-- Good inputs at the root. -/
def readySet (Q L J : ℕ) := (univ : Finset (Cfg V Q)).filter
  (N.Ready ⟨0, L * 3 ^ J⟩ L)

theorem graph_interval [NeZero Q] {d t : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t)
    (hL : 0 < L) (hscale : Scheme.slack d ^ (10 * d) ≤ 2 ^ t)
    (hcard : (Fintype.card V : ℝ) ≤ locationCount d t)
    (v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2 ^ t * (cutoff d * mass ((N.readySet Q L (80*d*t)).filter
      fun x => |N.time x - v| ≤ a)) ≤
      16 * (a + 1 + 1) * mass (univ : Finset (Cfg V Q)) := by
  let B : Span := ⟨0, L * 3 ^ (80*d*t)⟩
  have hcap : mass (univ : Finset (V × Cfg V Q)) ≤
      locationCount d t * mass (univ : Finset (Cfg V Q)) := by
    rw [mass, mass, card_univ, Fintype.card_prod, Nat.cast_mul, card_univ]
    exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
  refine (N.scheme Q (80*d*t) hL).interval hd ht hscale hcap N.time _
    (N.ask Q L 0 B) ?_ v ha
  intro h hh hbound
  have hb : B.Large L (80*d*t) 0 := ⟨Nat.zero_le _, by simp [B]⟩
  exact ⟨N.member Q hb hh, rfl, Nat.clog_le_of_le_pow hbound,
    fun _ hx => (mem_filter.mp hx).2, fun _ _ hm => Move.time hm⟩

end Network

end LatticeFPP
