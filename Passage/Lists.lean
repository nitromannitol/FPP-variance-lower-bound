module

public import Passage.Markers
public import Passage.Splice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Markers consisting of lists of locations

The count for one list is bounded at one cut by summing over its locations.
Ordering lists by their lower median then bounds all the matches at once.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω P L Ξ : Type*} {G : ℕ}

/-- Data visible to a test of visits along the designated path. -/
def visitView (cfg : X → Ω) (γ : X → P) (hit : P → L → Prop) : View X Ω L :=
  ⟨cfg, fun x => hit (γ x)⟩

/-- Markers requiring visits to a large fraction of a list of locations. -/
def listMarkers (hG : 2 ≤ G) (lists : Finset (Fin G → L)) (time : L → ℝ)
    (hit : P → L → Prop) (γ : X → P) (near : Ω → P → Prop) :
    Markers X Ω (Fin G → L) where
  labels := lists
  rank q := time (q (mid hG))
  matchesPath q x := 9 * G ≤ 10 * (visits hit q (γ x)).card
  covers q x := 3 * G ≤ 10 * (visits hit q (γ x)).card
  forces q y := forced hit q (near y)

variable {cfg : X → Ω} {γ : X → P} {hit : P → L → Prop} {near : Ω → P → Prop}
    {hG : 2 ≤ G} {lists : Finset (Fin G → L)} {time : L → ℝ} {gap : ℝ}
    {u : Finset X} {v : Finset Ω} {c : Cut Ω L Ξ}

/-- An extension preserving all earlier visits can only force lists already matched. -/
theorem list_match_of_extension {q : Fin G → L} {x : X} {y : Ω} {π : P}
    (hforced : (listMarkers hG lists time hit γ near).forces q y) (hπ : near y π)
    (hext : ∀ i, hit π (q i) → hit (γ x) (q i)) :
    (listMarkers hG lists time hit γ near).matchesPath q x := by
  have h1 : 19 * G ≤ 20 * (visits hit q π).card := hforced π hπ
  have h2 : (visits hit q π).card ≤ (visits hit q (γ x)).card := by
    apply card_le_card
    exact fun i hi => mem_visits.mpr (hext i (mem_visits.mp hi))
  change 9 * G ≤ 10 * (visits hit q (γ x)).card
  omega

/-- The common-prefix splice implies the required overlap, even for different lists. -/
theorem list_overlap (hg : 0 ≤ gap)
    (hsep : ∀ q ∈ lists, ∀ i j, i < j → time (q i) + gap ≤ time (q j))
    (hjoin : ∀ y ∈ v, ∃ p, near y p ∧ ∀ x ∈ u, c.key (cfg x) = c.key y →
      ∀ q ∈ lists, ∀ k, hit p (q k) → hit (γ x) (q k) →
        ∃ π, near y π ∧ ∀ w, time w + gap ≤ time (q k) → hit π w → hit (γ x) w) :
    (listMarkers hG lists time hit γ near).Overlap c (visitView cfg γ hit) u v := by
  intro q' hq' q hq hord y hy hforce' hforce x hx hxy hmatch
  obtain ⟨p, hp, join⟩ := hjoin y hy
  have hmono : Monotone (time ∘ q') := by
    intro i j hij
    rcases hij.eq_or_lt with heq | hlt
    · rw [heq]
    · exact (le_add_of_nonneg_right hg).trans (hsep q' hq' i j hlt)
  exact splice_overlap hG hit time q q' (near y) p (γ x) gap hp hforce hforce'
    hmatch (hsep q hq) hmono hord (by
      intro k hp hγ
      obtain ⟨π, hπ, hkeep⟩ := join x hx hxy q hq k hp hγ
      exact ⟨π, hπ, fun i => hkeep (q' i)⟩)

theorem mass_visits {q : Fin G → L} {p : P}
    (h : 3 * G ≤ 10 * (visits hit q p).card) :
    (G : ℝ) ≤ 4 * mass (visits hit q p) := by
  have h' : G ≤ 4 * (visits hit q p).card := by omega
  unfold mass
  exact_mod_cast h'

/-- The cost is at most four times that of one location regardless of list length. -/
theorem list_cost [Fintype Ω] {m : ℝ} (hm : 0 ≤ m)
    (hcap : c.Cap (visitView cfg γ hit) u m)
    (hallow : ∀ q ∈ lists, ∀ i, c.allowed (q i)) :
    (listMarkers hG lists time hit γ near).Cost c (visitView cfg γ hit) u m 4 := by
  intro ξ q hq
  let o := visitView cfg γ hit
  let A := (c.states o u ξ).filter
    ((listMarkers hG lists time hit γ near).covers q)
  have hleft : ∀ x ∈ A, (G : ℝ) / 4 ≤ mass (visits hit q (γ x)) := by
    intro x hx
    have h := mass_visits (hit := hit) (q := q) (p := γ x) (mem_filter.mp hx).2
    linarith only [h]
  have hright : ∀ i : Fin G, m * mass (A.filter (fun x => hit (γ x) (q i))) ≤
      mass (c.fiber univ ξ) := by
    intro i
    refine le_trans (mul_le_mul_of_nonneg_left (mass_mono ?_) hm)
      (hcap (q i) (hallow q hq i) ξ)
    intro x hx
    obtain ⟨hxa, hxi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hxa).1, hxi⟩
  have hsum : m * (mass A * (G / 4 : ℝ)) ≤ (G : ℝ) * mass (c.fiber univ ξ) := by
    calc
      _ = m * (∑ _ ∈ A, (G : ℝ) / 4) := by rw [sum_mass_const]
      _ ≤ m * (∑ x ∈ A, mass (visits hit q (γ x))) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hleft) hm
      _ = ∑ i : Fin G, m * mass (A.filter (fun x => hit (γ x) (q i))) := by
        rw [← mul_sum, ← sum_mass_filter A univ (fun x i => hit (γ x) (q i))]
        rfl
      _ ≤ ∑ _ : Fin G, mass (c.fiber univ ξ) := sum_le_sum (fun i _ => hright i)
      _ = _ := by rw [sum_mass_const, mass, card_fin]
  have hg : 0 < (G : ℝ) := Nat.cast_pos.mpr (by omega)
  change m * mass A ≤ 4 * mass (c.fiber univ ξ)
  apply le_of_mul_le_mul_left _ hg
  linarith only [hsum]

end Passage
