module

public import Passage.Packing
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Overlap by joining paths at a common location

The two elementary estimates use integer counts. A path can miss some
members of each list. A common visit strictly after the later median
suffices, as successive locations are separated by an entire gap.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {G : ℕ}

/-- Index of the lower median, with indices starting at zero. -/
def mid (hG : 2 ≤ G) : Fin G := ⟨(G - 1) / 2, by omega⟩

theorem shared_after_median (hG : 2 ≤ G) (a b : Finset (Fin G))
    (ha : 9 * G ≤ 10 * a.card) (hb : 19 * G ≤ 20 * b.card) :
    ∃ k ∈ a, k ∈ b ∧ mid hG < k := by
  by_contra h
  have hsub : ∀ k ∈ a ∩ b, k.val < (G - 1) / 2 + 1 := by
    intro k hk
    obtain ⟨hka, hkb⟩ := mem_inter.mp hk
    have hle := le_of_not_gt (fun hgt => h ⟨k, hka, hkb, hgt⟩)
    exact Nat.lt_succ_of_le (Fin.le_def.mp hle)
  have hcard := card_le_card_of_injOn (s := a ∩ b) (t := range ((G - 1) / 2 + 1))
    Fin.val (fun k hk => mem_range.mpr (hsub k hk)) Fin.val_injective.injOn
  rw [card_range] at hcard
  have hunion := (a ∪ b).card_le_univ
  rw [Fintype.card_fin] at hunion
  have hadd := card_union_add_card_inter a b
  omega

theorem early_coverage (hG : 2 ≤ G) (a b : Finset (Fin G))
    (hb : 19 * G ≤ 20 * b.card)
    (hearly : ∀ k ∈ b, k ≤ mid hG → k ∈ a) :
    3 * G ≤ 10 * a.card := by
  have hlate : ∀ k ∈ b \ a, (G - 1) / 2 < k.val := by
    intro k hk
    obtain ⟨hkb, hka⟩ := mem_sdiff.mp hk
    exact Fin.lt_def.mp (lt_of_not_ge (fun h => hka (hearly k hkb h)))
  have hcard : (b \ a).card ≤ (range (G / 2)).card := by
    refine card_le_card_of_injOn (fun k => G - 1 - k.val) ?_ ?_
    · intro k hk
      have hk' := hlate k hk
      apply mem_range.mpr
      change G - 1 - k.val < G / 2
      omega
    · intro i _ j _ hij
      change G - 1 - i.val = G - 1 - j.val at hij
      exact Fin.ext (by omega)
  rw [card_range] at hcard
  have hle : b.card ≤ ((b \ a) ∪ a).card := by
    apply card_le_card
    intro k hk
    by_cases h : k ∈ a
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hk, h⟩)
  have hsum := card_union_le (b \ a) a
  omega

variable {P L : Type*}

/-- Indices of all locations in a given list visited by a path. -/
def visits (hit : P → L → Prop) (q : Fin G → L) (p : P) : Finset (Fin G) :=
  univ.filter (fun i => hit p (q i))

@[simp] theorem mem_visits {hit : P → L → Prop} {q : Fin G → L} {p : P} {i : Fin G} :
    i ∈ visits hit q p ↔ hit p (q i) := by
  simp only [visits, mem_filter, mem_univ, true_and]

/-- Every allowed path sees at least nineteen twentieths of the list. -/
def forced (hit : P → L → Prop) (q : Fin G → L) (near : P → Prop) : Prop :=
  ∀ p, near p → 19 * G ≤ 20 * (visits hit q p).card

/-- When two lists with a common output are ordered by their medians,
a path visiting almost all of the later list visits a positive fraction
of the earlier one. The path hypotheses require a splice at a shared
location and inheritance of the visits to locations well before the splice. -/
theorem splice_overlap (hG : 2 ≤ G) (hit : P → L → Prop) (time : L → ℝ)
    (q q' : Fin G → L) (near : P → Prop) (p γ : P) (gap : ℝ)
    (hπ : near p)
    (hforced : forced hit q near) (hforced' : forced hit q' near)
    (hmatch : 9 * G ≤ 10 * (visits hit q γ).card)
    (hsep : ∀ i j, i < j → time (q i) + gap ≤ time (q j))
    (hmono : Monotone (time ∘ q'))
    (hord : time (q' (mid hG)) ≤ time (q (mid hG)))
    (join : ∀ k, hit p (q k) → hit γ (q k) →
      ∃ π, near π ∧ ∀ i, time (q' i) + gap ≤ time (q k) → hit π (q' i) → hit γ (q' i)) :
    3 * G ≤ 10 * (visits hit q' γ).card := by
  obtain ⟨k, hk, hkp, hmid⟩ := shared_after_median hG _ _ hmatch (hforced p hπ)
  obtain ⟨π, hπ', hkeep⟩ := join k (mem_visits.mp hkp) (mem_visits.mp hk)
  refine early_coverage hG _ _ (hforced' π hπ') ?_
  intro i hi hle
  have hbefore : time (q' i) ≤ time (q' (mid hG)) := hmono hle
  have hgap := (add_le_add_left (hbefore.trans hord) gap).trans (hsep _ _ hmid)
  exact mem_visits.mpr (hkeep i hgap (mem_visits.mp hi))

end Passage
