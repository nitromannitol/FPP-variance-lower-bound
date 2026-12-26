module

public import Passage.Relation
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Matching marked inputs to configurations

Under uniform counting measure a maximal matching suffices. The right
witness remains part of every edge, so a second operation can depend on
the actual decrease relative to that witness.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω E : Type*}

/-- A matching maximal under inclusion for any finite list of labelled edges. -/
theorem maximal_matching (s : Finset E) (f : E → X) (g : E → Ω) :
    ∃ t ⊆ s, Set.InjOn f ↑t ∧ Set.InjOn g ↑t ∧
      ∀ e ∈ s, f e ∈ t.image f ∨ g e ∈ t.image g := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Subset.rfl, ?_, ?_, ?_⟩
    · exact fun e he => False.elim (notMem_empty e he)
    · exact fun e he => False.elim (notMem_empty e he)
    · exact fun e he => False.elim (notMem_empty e he)
  | @insert a s ha ih =>
    obtain ⟨t, ht, hf, hg, hs⟩ := ih
    by_cases h : f a ∈ t.image f ∨ g a ∈ t.image g
    · refine ⟨t, ht.trans (subset_insert _ _), hf, hg, ?_⟩
      intro e he
      rcases mem_insert.mp he with rfl | he'
      · exact h
      · exact hs e he'
    · have hat : a ∉ (t : Set E) := fun h' => ha (ht h')
      refine ⟨insert a t, insert_subset_insert a ht, ?_, ?_, ?_⟩
      · rw [coe_insert, Set.injOn_insert hat]
        refine ⟨hf, fun ⟨e, he, he'⟩ => ?_⟩
        exact h (Or.inl (mem_image.mpr ⟨e, he, he'⟩))
      · rw [coe_insert, Set.injOn_insert hat]
        refine ⟨hg, fun ⟨e, he, he'⟩ => ?_⟩
        exact h (Or.inr (mem_image.mpr ⟨e, he, he'⟩))
      · intro e he
        rw [image_insert, image_insert]
        rcases mem_insert.mp he with rfl | he'
        · exact Or.inl (mem_insert_self _ _)
        exact (hs e he').imp (mem_insert_of_mem) (mem_insert_of_mem)

/-- The two witnesses and output of a modification. -/
structure Edge (X Ω : Type*) where
  left : X
  right : X
  out : Ω

namespace Link

variable [Fintype Ω]

/-- All edges of a relation with both witnesses in the marked family. -/
def edges (r : Link X Ω) (u : Finset X) : Finset (Edge X Ω) :=
  ((u ×ˢ u ×ˢ (univ : Finset Ω)).image
    (fun t => Edge.mk t.1 t.2.1 t.2.2)).filter (fun e => r e.left e.right e.out)

variable {r : Link X Ω} {u : Finset X} {e : Edge X Ω}

@[simp] theorem mem_edges :
    e ∈ r.edges u ↔ e.left ∈ u ∧ e.right ∈ u ∧ r e.left e.right e.out := by
  constructor
  · intro h
    obtain ⟨h', hlink⟩ := mem_filter.mp h
    obtain ⟨⟨x,z,y⟩, hp, rfl⟩ := mem_image.mp h'
    exact ⟨(mem_product.mp hp).1, (mem_product.mp (mem_product.mp hp).2).1, hlink⟩
  · intro h
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(e.left, e.right, e.out), ?_, rfl⟩, h.2.2⟩
    exact mem_product.mpr ⟨h.1, mem_product.mpr ⟨h.2.1, mem_univ _⟩⟩

/-- Either many left witnesses have a small neighborhood, or sufficiently many
can be assigned distinct outputs. -/
theorem match_or_restrict (r : Link X Ω) (u : Finset X) {a : ℝ} (ha : a ≤ 1) :
    (∃ i ⊆ u, mass u ≤ 2 * mass i ∧ mass (r.reach i u) ≤ a * mass i) ∨
    ∃ t ⊆ r.edges u, Set.InjOn (@Edge.left X Ω) ↑t ∧ Set.InjOn (@Edge.out X Ω) ↑t ∧
      a * mass u ≤ 2 * mass t := by
  obtain ⟨t, ht, hl, ho, hmax⟩ := maximal_matching (r.edges u) Edge.left Edge.out
  by_cases h : a * mass u ≤ 2 * mass t
  · exact Or.inr ⟨t, ht, hl, ho, h⟩
  left
  let i := u \ t.image Edge.left
  have hsub : t.image Edge.left ⊆ u := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact (mem_edges.mp (ht hw)).1
  have hsplit : mass i + mass t = mass u := by
    rw [← mass_image hl]
    exact mass_sdiff hsub
  have hbig : mass u ≤ 2 * mass i := by
    linarith only [hsplit, h, mul_le_mul_of_nonneg_right ha (mass_nonneg u)]
  refine ⟨i, sdiff_subset, hbig, ?_⟩
  have hsmall : r.reach i u ⊆ t.image Edge.out := by
    intro y hy
    obtain ⟨x, hx, z, hz, hlink⟩ := mem_reach.mp hy
    have he : Edge.mk x z y ∈ r.edges u :=
      mem_edges.mpr ⟨(mem_sdiff.mp hx).1, hz, hlink⟩
    exact (hmax _ he).resolve_left (mem_sdiff.mp hx).2
  have ha' : 0 ≤ a := by
    by_contra! hlt
    exact h ((mul_nonpos_of_nonpos_of_nonneg hlt.le (mass_nonneg u)).trans
      (mul_nonneg (by norm_num) (mass_nonneg t)))
  have hle := mul_le_mul_of_nonneg_left hbig ha'
  exact (mass_mono hsmall).trans ((mass_image ho).le.trans (by linarith only [h, hle]))

end Link

end Passage
