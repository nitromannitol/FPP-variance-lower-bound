module

public import Passage.Counting

@[expose] public section

/-!
# Packing ordered families

Each label indexes two sections of a common prefix, an input set and an output
set. If the output sections overlap, the earlier label can account for the
input section of the later label. The estimate below does not use a bound on
the number of labels, which is important for long lists of locations.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Y I : Type*}

/-- An ordered covering inequality with asymmetric overlap. -/
theorem ordered_packing (s : Finset I) (rank : I → ℝ) (x c : I → Finset X)
    (y : I → Finset Y) {K : ℝ} (hK : 0 ≤ K)
    (hne : ∀ i ∈ s, (y i).Nonempty)
    (hcharge : ∀ i ∈ s, mass (c i) ≤ K * mass (y i))
    (hoverlap : ∀ i ∈ s, ∀ j ∈ s, rank i ≤ rank j →
      ¬Disjoint (y i) (y j) → x j ⊆ c i) :
    mass (s.biUnion x) ≤ K * mass (s.biUnion y) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp only [hs, biUnion_empty, mass_empty, mul_zero, le_refl]
    obtain ⟨i, hi, hmin⟩ := exists_min_image s rank hs
    let t := s.filter (fun j => Disjoint (y i) (y j))
    have hsub : t ⊆ s := filter_subset _ _
    have hlt : t ⊂ s := by
      refine ⟨hsub, fun h => ?_⟩
      have hdis := (mem_filter.mp (h hi)).2
      obtain ⟨z, hz⟩ := hne i hi
      exact disjoint_left.mp hdis hz hz
    have hsmall := ih t hlt (fun j hj => hne j (hsub hj))
      (fun j hj => hcharge j (hsub hj))
      (fun j hj k hk => hoverlap j (hsub hj) k (hsub hk))
    have hx : s.biUnion x ⊆ c i ∪ t.biUnion x := by
      intro a ha
      obtain ⟨j, hj, haj⟩ := mem_biUnion.mp ha
      by_cases hd : Disjoint (y i) (y j)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, hd⟩, haj⟩)
      · exact mem_union_left _ (hoverlap i hi j hj (hmin j hj) hd haj)
    have hy : y i ∪ t.biUnion y ⊆ s.biUnion y := by
      intro b hb
      rcases mem_union.mp hb with h | h
      · exact mem_biUnion.mpr ⟨i, hi, h⟩
      · obtain ⟨j, hj, hbj⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨j, hsub hj, hbj⟩
    have hdis : Disjoint (y i) (t.biUnion y) := by
      refine disjoint_left.mpr fun b hbi hb => ?_
      obtain ⟨j, hj, hbj⟩ := mem_biUnion.mp hb
      exact disjoint_left.mp (mem_filter.mp hj).2 hbi hbj
    calc
      mass (s.biUnion x) ≤ mass (c i ∪ t.biUnion x) := mass_mono hx
      _ ≤ mass (c i) + mass (t.biUnion x) := mass_union_le _ _
      _ ≤ K * mass (y i) + K * mass (t.biUnion y) := add_le_add (hcharge i hi) hsmall
      _ = K * mass (y i ∪ t.biUnion y) := by rw [mass_union hdis, mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mass_mono hy) hK

end Passage
