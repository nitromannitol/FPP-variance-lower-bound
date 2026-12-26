module

public import Passage.Packing
public import Passage.Gains
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Families of prefixes of a selected path

A cut has a key determining the path, the exterior data and the prefix.
Its possible completions are encoded by elements of a common finite set Y.
The codes for distinct keys at the same cut must be disjoint. The size of
the code set may vary from one key to another.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP

/-- At each index there is an observation with a set of completion codes.
The observations are increasingly informative. -/
structure Frame (Ω Ξ Y : Type*) [Fintype Ω] where
  key : ℕ → Ω → Ξ
  codes : ℕ → Ω → Finset Y
  earlier : ∀ i j, i ≤ j → ∀ x y, key j x = key j y → key i x = key i y
  size : ∀ k x y, key k x = key k y → mass (codes k x) = mass (codes k y)
  full : ∀ k x, mass (univ.filter fun y => key k y = key k x) ≤ mass (codes k x)
  decode : ∀ k x y, ¬Disjoint (codes k x) (codes k y) → key k x = key k y

namespace Frame

variable {Ω Ξ Y : Type*} [Fintype Ω] (f : Frame Ω Ξ Y)

/-- The part of a set with a prescribed observation. -/
def part (k : ℕ) (u : Finset Ω) (x : Ω) : Finset Ω :=
  u.filter fun y => f.key k y = f.key k x

/-- An upper bound on the number of completions of every prefix at every cut. -/
def Bound (b : Finset ℕ) (u : Finset Ω) (m : ℝ) : Prop :=
  ∀ k ∈ b, ∀ x, m * mass (f.part k u x) ≤ mass (f.codes k x)

/-- A large number of completions at some cut. -/
def Heavy (b : Finset ℕ) (v : Finset Ω) (r : ℝ) (x : Ω) : Prop :=
  ∃ k ∈ b, mass (f.codes k x) < r * mass (f.part k v x)

variable {f} {b b' : Finset ℕ} {u v u' : Finset Ω} {r m g : ℝ} {k : ℕ} {x y : Ω}

theorem mem_part : y ∈ f.part k u x ↔ y ∈ u ∧ f.key k y = f.key k x := mem_filter

theorem part_eq (h : f.key k x = f.key k y) (u : Finset Ω) :
    f.part k u x = f.part k u y := by simp only [part, h]

theorem part_mono (h : u' ⊆ u) : f.part k u' x ⊆ f.part k u x := filter_subset_filter _ h

theorem start (f : Frame Ω Ξ Y) (b : Finset ℕ) (u : Finset Ω) : f.Bound b u 1 := by
  intro k _ x
  rw [one_mul]
  exact (mass_mono (part_mono (subset_univ u))).trans (f.full k x)

theorem Bound.restrict (h : f.Bound b u m) (hm : 0 ≤ m) (hb : b' ⊆ b) (hu : u' ⊆ u) :
    f.Bound b' u' m := by
  intro k hk x
  exact (mul_le_mul_of_nonneg_left (mass_mono (part_mono hu)) hm).trans (h k (hb hk) x)

/-- Removing heavy prefixes improves the simultaneous cap even when the
numbers of possible suffixes at consecutive cuts have no monotonicity. -/
theorem trim (f : Frame Ω Ξ Y) (b : Finset ℕ) (u : Finset Ω) (hr : 0 ≤ r) :
    f.Bound b (u \ u.filter (f.Heavy b u r)) r := by
  intro k hk x
  by_cases h : mass (f.codes k x) < r * mass (f.part k u x)
  · have e : f.part k (u \ u.filter (f.Heavy b u r)) x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy, hkey⟩ := mem_part.mp hy
      obtain ⟨hu, hno⟩ := mem_sdiff.mp hy
      apply hno
      refine mem_filter.mpr ⟨hu, k, hk, ?_⟩
      rw [part_eq hkey, f.size _ _ _ hkey]
      exact h
    rw [e, mass_empty, mul_zero]
    exact mass_nonneg _
  · exact (mul_le_mul_of_nonneg_left (mass_mono (part_mono sdiff_subset)) hr).trans
      (le_of_not_gt h)

/-- Inheritance along any partial matching preserving observations. -/
theorem Bound.inherit {E : Type*} {t : Finset E} (h : f.Bound b u m)
    (hm : 0 ≤ m) (hb : b' ⊆ b) (l q : E → Ω) (hl : Set.InjOn l ↑t)
    (hu : ∀ e ∈ t, l e ∈ u)
    (hkey : ∀ e ∈ t, ∀ k ∈ b', f.key k (l e) = f.key k (q e)) :
    f.Bound b' (t.image q) m := by
  intro k hk x
  let s := t.filter fun e => f.key k (q e) = f.key k x
  have hs : s ⊆ t := filter_subset _ _
  have hsub : f.part k (t.image q) x ⊆ s.image q := by
    intro y hy
    obtain ⟨hy, hky⟩ := mem_part.mp hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hky⟩, rfl⟩
  have hm1 : mass s ≤ mass (f.part k u x) := by
    refine mass_inject l ?_ (hl.mono hs)
    intro e he
    exact mem_part.mpr ⟨hu e (hs he), (hkey e (hs he) k hk).trans (mem_filter.mp he).2⟩
  have hm2 : mass (s.image q) ≤ mass s := Nat.cast_le.mpr card_image_le
  exact (mul_le_mul_of_nonneg_left ((mass_mono hsub).trans (hm2.trans hm1)) hm).trans
    (h k (hb hk) x)

theorem codes_pos (f : Frame Ω Ξ Y) (k : ℕ) (x : Ω) : 0 < mass (f.codes k x) := by
  apply lt_of_lt_of_le _ (f.full k x)
  exact mass_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

/-- At a single cut the code sets of distinct prefixes do not overlap. -/
theorem Bound.total [Fintype Y] (h : f.Bound b u m) (hm : 0 < m) (hb : b.Nonempty) :
    m * mass u ≤ mass (univ : Finset Y) := by
  obtain ⟨k, hk⟩ := hb
  have hcov : u ⊆ u.biUnion (f.part k u) := by
    intro x hx
    exact mem_biUnion.mpr ⟨x, hx, mem_part.mpr ⟨hx, rfl⟩⟩
  have hp := ordered_packing u (fun _ => 0) (f.part k u) (f.part k u) (f.codes k)
    (show 0 ≤ 1 / m by positivity)
    (fun x _ => mass_pos.mp (f.codes_pos k x))
    (fun x _ => by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
      exact h k hk x)
    (fun x _ y _ _ hxy => (part_eq (f.decode k x y hxy).symm u).subset)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm, mul_comm] at hp
  exact (mul_le_mul_of_nonneg_left (mass_mono hcov) hm.le).trans
    (hp.trans (mass_mono (subset_univ _)))

end Frame

end LatticeFPP
