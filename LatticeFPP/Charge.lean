module

public import LatticeFPP.Sections

@[expose] public section

/-!
# Counting prefixes with many completions

The cap concerns the input set. The test for a heavy prefix can concern
an arbitrary second set. Charging the input part of the test to the
second set costs only the factor by which the cap was tightened.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP.Frame

variable {Ω Ξ Y : Type*} [Fintype Ω] (f : Frame Ω Ξ Y)

/-- The witnessing cuts and representatives, including redundant ones. -/
def witnesses (b : Finset ℕ) (v : Finset Ω) (r : ℝ) : Finset (ℕ × Ω) :=
  (b ×ˢ univ).filter fun i =>
    mass (f.codes i.1 i.2) < r * mass (f.part i.1 v i.2)

variable {f} {b b' : Finset ℕ} {u v : Finset Ω} {r m g : ℝ} {i : ℕ × Ω}

theorem mem_witnesses : i ∈ f.witnesses b v r ↔ i.1 ∈ b ∧
    mass (f.codes i.1 i.2) < r * mass (f.part i.1 v i.2) := by
  simp only [witnesses, mem_filter, mem_product, mem_univ, and_true]

theorem heavy_eq (f : Frame Ω Ξ Y) (b : Finset ℕ) (u v : Finset Ω) (r : ℝ) :
    u.filter (f.Heavy b v r) =
      (f.witnesses b v r).biUnion fun i => f.part i.1 u i.2 := by
  ext x
  constructor
  · intro h
    obtain ⟨hxu, k, hk, h⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨(k, x), mem_witnesses.mpr ⟨hk, h⟩, mem_part.mpr ⟨hxu, rfl⟩⟩
  · intro h
    obtain ⟨⟨k, y⟩, hy, hx⟩ := mem_biUnion.mp h
    obtain ⟨hk, hv⟩ := mem_witnesses.mp hy
    obtain ⟨hxu, he⟩ := mem_part.mp hx
    refine mem_filter.mpr ⟨hxu, k, hk, ?_⟩
    rw [part_eq he, f.size _ _ _ he]
    exact hv

theorem Bound.charge (h : f.Bound b u m) (hb : b' ⊆ b)
    (hm : 0 < m) (hg : 0 ≤ g) (v : Finset Ω) :
    mass (u.filter (f.Heavy b' v (m * g))) ≤ g * mass (v.filter (f.Heavy b' v (m * g))) := by
  rw [heavy_eq, heavy_eq]
  refine ordered_packing _ (fun i => (i.1 : ℝ)) _ (fun i => f.part i.1 u i.2) _ hg ?_ ?_ ?_
  · intro i hi
    have hl := (f.codes_pos i.1 i.2).trans (mem_witnesses.mp hi).2
    exact mass_pos.mp (pos_of_mul_pos_right hl (mul_nonneg hm.le hg))
  · intro i hi
    obtain ⟨hk, hv⟩ := mem_witnesses.mp hi
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc]
    exact (h _ (hb hk) _).trans hv.le
  · intro i _ j _ hij hmeet
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hmeet
    have i_le_j : i.1 ≤ j.1 := Nat.cast_le.mp hij
    have he := f.earlier _ _ i_le_j _ _ (mem_part.mp hy').2
    intro x hx
    obtain ⟨hxu, hx⟩ := mem_part.mp hx
    exact mem_part.mpr ⟨hxu, (f.earlier _ _ i_le_j _ _ hx).trans
      (he.symm.trans (mem_part.mp hy).2)⟩

theorem Heavy.congr {x y : Ω} (h : f.Heavy b v r x)
    (he : ∀ k ∈ b, f.key k y = f.key k x) : f.Heavy b v r y := by
  obtain ⟨k, hk, h⟩ := h
  refine ⟨k, hk, ?_⟩
  rw [part_eq (he k hk), f.size _ _ _ (he k hk)]
  exact h

end LatticeFPP.Frame
