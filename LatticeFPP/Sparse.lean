module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniform digit bound on a fixed set of coordinates

The proof is by counting injections. In particular no independence
hypothesis about a random choice of a path is needed.
-/

open Finset
open scoped Classical

namespace LatticeFPP

variable {E I X : Type*}

theorem union_bound [DecidableEq X] {s : Finset I} {u : Finset X}
    (a : I → Finset X) (hcover : u ⊆ s.biUnion a) {r N : ℕ}
    (h : ∀ i ∈ s, r * (a i).card ≤ N) : r * u.card ≤ s.card * N := by
  calc
    _ ≤ r * ∑ i ∈ s, (a i).card :=
      Nat.mul_le_mul_left _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ i ∈ s, r * (a i).card := mul_sum _ _ _
    _ ≤ ∑ _ ∈ s, N := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]

noncomputable section

variable [DecidableEq E] [Fintype E] {Q D : ℕ}

/-- Configurations with zero at every listed coordinate. -/
def blank (Q : ℕ) (s : Finset E) :=
  (univ : Finset (E → Fin Q)).filter fun x => ∀ e ∈ s, (x e).val = 0

/-- All Q^|s| fillings of the blank coordinates are distinct. -/
theorem blank_count (Q : ℕ) (s : Finset E) :
    Q ^ s.card * (blank Q s).card ≤ (univ : Finset (E → Fin Q)).card := by
  let t := (univ : Finset (↥s → Fin Q)) ×ˢ blank Q s
  let put : (↥s → Fin Q) × (E → Fin Q) → (E → Fin Q) :=
    fun p e => if h : e ∈ s then p.1 ⟨e, h⟩ else p.2 e
  have hin : Set.InjOn put ↑t := by
    intro p hp q hq heq
    have hx := (mem_filter.mp (mem_product.mp hp).2).2
    have hy := (mem_filter.mp (mem_product.mp hq).2).2
    apply Prod.ext
    · funext e
      have he := congrFun heq e.val
      simpa only [put, dite_eq_left e.property, Subtype.coe_eta] using he
    · funext e
      by_cases he : e ∈ s
      · exact Fin.ext ((hx e he).trans (hy e he).symm)
      · simpa only [put, dite_eq_right he] using congrFun heq e
  have hcount : t.card ≤ (univ : Finset (E → Fin Q)).card :=
    card_le_card_of_injOn put (fun _ _ => mem_univ _) hin
  simpa only [t, card_product, card_univ, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin] using hcount

/-- Too few positive digits on a set. -/
def sparse (Q : ℕ) (s : Finset E) :=
  (univ : Finset (E → Fin Q)).filter fun x =>
    2 * (s.filter fun e => 0 < (x e).val).card < s.card

theorem sparse_count (s : Finset E) (hD : 0 < D) (hQ : (4*D)^2 ≤ Q) :
    (2*D) ^ s.card * (sparse Q s).card ≤ (univ : Finset (E → Fin Q)).card := by
  let A := s.powerset.filter fun t => s.card ≤ 2 * t.card
  have hs : sparse Q s ⊆ A.biUnion (blank Q) := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    let t := s.filter fun e => ¬0 < (x e).val
    have hcount : (s.filter fun e => 0 < (x e).val).card + t.card = s.card :=
      card_filter_add_card_filter_not _
    have ht : t ∈ A := mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), by omega⟩
    exact mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨mem_univ _, fun e he =>
      Nat.eq_zero_of_not_pos (mem_filter.mp he).2⟩⟩
  have hblank : ∀ t ∈ A, (4*D)^s.card * (blank Q t).card ≤
      (univ : Finset (E → Fin Q)).card := by
    intro t ht
    have hpow : (4*D)^s.card ≤ Q^t.card := by
      apply le_trans (Nat.pow_le_pow_right (by positivity : 0 < 4*D) (mem_filter.mp ht).2)
      rw [pow_mul]
      exact Nat.pow_le_pow_left hQ _
    exact (Nat.mul_le_mul_right _ hpow).trans (blank_count Q t)
  have hA : A.card ≤ 2 ^ s.card :=
    (card_le_card (filter_subset _ _)).trans_eq (card_powerset s)
  have h := (union_bound _ hs hblank).trans (Nat.mul_le_mul_right _ hA)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^s.card)
  rw [← Nat.mul_assoc, ← mul_pow, show 2*(2*D) = 4*D by omega]
  exact h

end

end LatticeFPP
