module

public import LatticeFPP.Walks

@[expose] public section

/-!
# An unconditional finite-graph bound

The graph can depend on the length and so can the edge offsets. The
finite-graph estimates below are uniform in the number of digits once
their number is large enough as a function of the maximum degree.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP.Network

variable {V : Type*} [Fintype V] (N : Network V) {Q D d t L J : ℕ}

theorem few_bad (hd : 0 < D) (hD : ∀ w, N.graph.degree w ≤ D)
    (hQ : (4*D)^2 ≤ Q) (hcard : 2 ^ t * Fintype.card V ^ 2 ≤ 2 ^ L)
    (hlen : ∀ x : Cfg V Q, L * 3 ^ J ≤ (N.walk x).length) :
    2 ^ t * mass ((univ : Finset (Cfg V Q)) \ N.readySet Q L J) ≤
      mass (univ : Finset (Cfg V Q)) := by
  let exc := (univ : Finset (Cfg V Q)) \ N.readySet Q L J
  have hsub : exc ⊆ bad N.graph Q L := by
    intro x hx
    by_contra h
    exact (mem_sdiff.mp hx).2 (N.dense_ready h (hlen x))
  have hbad := bad_count N.graph hD hd hQ L
  have hbound : 2 ^ t * exc.card ≤ (univ : Finset (Cfg V Q)).card := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ L)
    calc
      _ ≤ 2 ^ L * (2 ^ t * (bad N.graph Q L).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card hsub))
      _ = 2 ^ t * (2 ^ L * (bad N.graph Q L).card) := by ring
      _ ≤ 2 ^ t * (Fintype.card V ^ 2 * (univ : Finset (Cfg V Q)).card) :=
        Nat.mul_le_mul_left _ hbad
      _ ≤ 2 ^ L * (univ : Finset (Cfg V Q)).card := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hcard
  change 2 ^ t * (exc.card : ℝ) ≤ ((univ : Finset (Cfg V Q)).card : ℝ)
  exact_mod_cast hbound

/-- Bound for all configurations, valid at every interval width and centre. -/
theorem finite_interval [NeZero Q] (hd : 2 ≤ d) (ht : 1 ≤ t) (hL : 0 < L)
    (hscale : Scheme.slack d ^ (10 * d) ≤ 2 ^ t)
    (hvert : (Fintype.card V : ℝ) ≤ locationCount d t)
    (hdeg : 0 < D) (hD : ∀ w, N.graph.degree w ≤ D)
    (hQ : (4*D)^2 ≤ Q) (hcard : 2 ^ t * Fintype.card V ^ 2 ≤ 2 ^ L)
    (hlen : ∀ p : N.graph.Walk N.src N.dst, L * 3 ^ (80*d*t) ≤ p.length)
    (v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2 ^ t * (cutoff d * mass ((univ : Finset (Cfg V Q)).filter
      fun x => |N.time x - v| ≤ a)) ≤
      (16 * a + 33) * mass (univ : Finset (Cfg V Q)) := by
  let Ω := (univ : Finset (Cfg V Q))
  let good := N.readySet Q L (80*d*t)
  let event := fun x : Cfg V Q => |N.time x - v| ≤ a
  have hgood : 2 ^ t * (cutoff d * mass (good.filter event)) ≤
      16 * (a + 1 + 1) * mass Ω :=
    N.graph_interval hd ht hL hscale hvert v ha
  have hbad : 2 ^ t * mass (Ω \ good) ≤ mass Ω :=
    N.few_bad hdeg hD hQ hcard (fun x => hlen (N.walk x))
  have hbad' := (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (mass_nonneg (Ω \ good)) (cutoff_le d))
    (by positivity : (0 : ℝ) ≤ 2 ^ t)).trans hbad
  have hsub : Ω.filter event ⊆ good.filter event ∪ (Ω \ good) := by
    intro x hx
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    by_cases h : x ∈ good
    · exact mem_union_left _ (mem_filter.mpr ⟨h, he⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx', h⟩)
  have hmass : mass (Ω.filter event) ≤ mass (good.filter event) + mass (Ω \ good) := by
    unfold mass
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr ((card_le_card hsub).trans (card_union_le _ _))
  have hmult := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ t) (cutoff_pos d).le)
  change 2 ^ t * (cutoff d * mass (Ω.filter event)) ≤ (16 * a + 33) * mass Ω
  linarith only [hgood, hbad', hmult]

end LatticeFPP.Network
