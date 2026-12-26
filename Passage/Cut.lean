module

public import Passage.Counting

@[expose] public section

/-!
# Cuts and counts of marked completions

A marked input records its configuration and the locations on its designated
path. A cut observes an initial part of a configuration. For each allowed
location, we compare the number of completions whose path visits it to the
total number of completions. The bound transfers to all coarser cuts.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

/-- Observations of a marked input. -/
structure View (X Ω L : Type*) where
  /-- Underlying index configuration. -/
  cfg : X → Ω
  /-- Locations visited by the designated path. -/
  sees : X → L → Prop

/-- Information revealed at one cut and the locations that can be tested. -/
structure Cut (Ω L Ξ : Type*) where
  /-- Observed prefix. -/
  key : Ω → Ξ
  /-- Admissible locations. -/
  allowed : L → Prop

variable {X Ω L Ξ : Type*}

namespace Cut

/-- Configurations in a section of a set. -/
def fiber (c : Cut Ω L Ξ) (v : Finset Ω) (ξ : Ξ) : Finset Ω :=
  v.filter fun y => c.key y = ξ

/-- Marked inputs with a specified prefix. -/
def states (c : Cut Ω L Ξ) (o : View X Ω L) (u : Finset X) (ξ : Ξ) : Finset X :=
  u.filter fun x => c.key (o.cfg x) = ξ

/-- Marked inputs with a specified prefix visiting a location. -/
def atPoint (c : Cut Ω L Ξ) (o : View X Ω L) (u : Finset X) (ξ : Ξ) (p : L) :
    Finset X := (c.states o u ξ).filter fun x => o.sees x p

@[simp] theorem mem_fiber {c : Cut Ω L Ξ} {v : Finset Ω} {ξ : Ξ} {y : Ω} :
    y ∈ c.fiber v ξ ↔ y ∈ v ∧ c.key y = ξ := mem_filter

@[simp] theorem mem_states {c : Cut Ω L Ξ} {o : View X Ω L} {u : Finset X} {ξ : Ξ} {x : X} :
    x ∈ c.states o u ξ ↔ x ∈ u ∧ c.key (o.cfg x) = ξ := mem_filter

@[simp] theorem mem_atPoint {c : Cut Ω L Ξ} {o : View X Ω L} {u : Finset X} {ξ : Ξ}
    {p : L} {x : X} : x ∈ c.atPoint o u ξ p ↔ x ∈ u ∧ c.key (o.cfg x) = ξ ∧ o.sees x p := by
  simp only [atPoint, mem_filter, mem_states, and_assoc]

variable [Fintype Ω]

/-- At this cut the conditional mass of each location is at most the inverse of m. -/
def Cap (c : Cut Ω L Ξ) (o : View X Ω L) (u : Finset X) (m : ℝ) : Prop :=
  ∀ p, c.allowed p → ∀ ξ, m * mass (c.atPoint o u ξ p) ≤ mass (c.fiber univ ξ)

/-- An input whose marked path hits an allowed location with too many completions. -/
def popular (c : Cut Ω L Ξ) (o : View X Ω L) (u : Finset X) (m : ℝ) (x : X) : Prop :=
  ∃ p, c.allowed p ∧ o.sees x p ∧
    mass (c.fiber univ (c.key (o.cfg x))) <
      m * mass (c.atPoint o u (c.key (o.cfg x)) p)

variable {c c' : Cut Ω L Ξ} {o : View X Ω L} {u u' : Finset X} {m : ℝ}

theorem cap_one (h : Set.InjOn o.cfg ↑u) (c : Cut Ω L Ξ) : c.Cap o u 1 := by
  intro p _ ξ
  rw [one_mul]
  apply mass_inject o.cfg
  · intro x hx
    exact mem_fiber.mpr ⟨mem_univ _, (mem_atPoint.mp hx).2.1⟩
  · intro x hx y hy hxy
    exact h (mem_atPoint.mp hx).1 (mem_atPoint.mp hy).1 hxy

theorem Cap.restrict (h : c.Cap o u m) (hm : 0 ≤ m) (hu : u' ⊆ u) : c.Cap o u' m := by
  intro p hp ξ
  refine le_trans (mul_le_mul_of_nonneg_left (mass_mono ?_) hm) (h p hp ξ)
  intro x hx
  obtain ⟨hxu, hxξ, hxp⟩ := mem_atPoint.mp hx
  exact mem_atPoint.mpr ⟨hu hxu, hxξ, hxp⟩

/-- A partial injection mapping new states to old ones preserves a cap when
it preserves the prefix and each observed location. -/
theorem Cap.pull (h : c.Cap o u m) (hm : 0 ≤ m) (f : X → X)
    (hf : Set.InjOn f ↑u') (hmem : ∀ x ∈ u', f x ∈ u)
    (hkey : ∀ x ∈ u', c.key (o.cfg (f x)) = c.key (o.cfg x))
    (hsees : ∀ x ∈ u', ∀ p, c.allowed p → o.sees x p → o.sees (f x) p) :
    c.Cap o u' m := by
  intro p hp ξ
  refine le_trans (mul_le_mul_of_nonneg_left (mass_inject f ?_ ?_) hm) (h p hp ξ)
  · intro x hx
    obtain ⟨hxu, hxξ, hxp⟩ := mem_atPoint.mp hx
    exact mem_atPoint.mpr ⟨hmem x hxu, (hkey x hxu).trans hxξ, hsees x hxu p hp hxp⟩
  · intro x hx y hy hxy
    exact hf (mem_atPoint.mp hx).1 (mem_atPoint.mp hy).1 hxy

/-- Discarding all popular inputs forces the desired bound at the cut. -/
theorem cap_of_not_popular (hm : 0 ≤ m) (hu : u' ⊆ u)
    (h : ∀ x ∈ u', ¬c.popular o u m x) : c.Cap o u' m := by
  intro p hp ξ
  rcases (c.atPoint o u' ξ p).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he, mass_empty, mul_zero]
    exact mass_nonneg _
  obtain ⟨hxu, hxξ, hxp⟩ := mem_atPoint.mp hx
  have hle : m * mass (c.atPoint o u ξ p) ≤ mass (c.fiber univ ξ) := by
    apply le_of_not_gt
    intro hgt
    exact h x hxu ⟨p, hp, hxp, by simpa only [hxξ] using hgt⟩
  refine le_trans (mul_le_mul_of_nonneg_left (mass_mono ?_) hm) hle
  intro z hz
  exact mem_atPoint.mpr ⟨hu (mem_atPoint.mp hz).1, (mem_atPoint.mp hz).2⟩

variable [Fintype Ξ]

/-- Averaging over the additional information transfers all relevant bounds. -/
theorem Cap.coarsen (h : c.Cap o u m)
    (ha : ∀ p, c'.allowed p → c.allowed p)
    (hk : ∀ y z, c.key y = c.key z → c'.key y = c'.key z) :
    c'.Cap o u m := by
  intro p hp ξ
  rw [← sum_mass_fiber (c'.atPoint o u ξ p) (fun x => c.key (o.cfg x)),
    ← sum_mass_fiber (c'.fiber univ ξ) c.key, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases he : ∃ y, c.key y = i ∧ c'.key y = ξ
  · obtain ⟨y, hy, hy'⟩ := he
    have ho : ∀ z, c.key z = i → c'.key z = ξ :=
      fun z hz => (hk z y (hz.trans hy.symm)).trans hy'
    have hA : (c'.atPoint o u ξ p).filter (fun x => c.key (o.cfg x) = i) =
        c.atPoint o u i p := by
      ext x
      simp only [mem_filter, mem_atPoint]
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, ho _ h.2.1, h.2.2⟩, h.2.1⟩⟩
    have hB : (c'.fiber univ ξ).filter (fun z => c.key z = i) = c.fiber univ i := by
      ext z
      simp only [mem_filter, mem_fiber, mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨ho z h, h⟩⟩
    rw [hA, hB]
    exact h p (ha p hp) i
  · have hA : (c'.atPoint o u ξ p).filter (fun x => c.key (o.cfg x) = i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hxu, hxi⟩ := mem_filter.mp hx
      exact he ⟨o.cfg x, hxi, (mem_atPoint.mp hxu).2.1⟩
    rw [hA, mass_empty, mul_zero]
    exact mass_nonneg _

/-- One section with a finite covering by locations controls total mass. -/
theorem Cap.total (h : c.Cap o u m) (hm : 0 ≤ m) (P : Finset L)
    (ha : ∀ p ∈ P, c.allowed p) (hcover : ∀ x ∈ u, ∃ p ∈ P, o.sees x p) :
    m * mass u ≤ mass P * mass (univ : Finset Ω) := by
  have hu : u ⊆ P.biUnion (fun p => u.filter fun x => o.sees x p) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := hcover x hx
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, hxp⟩⟩
  have hle := (mass_mono hu).trans (mass_biUnion_le _ _)
  refine le_trans (mul_le_mul_of_nonneg_left hle hm) ?_
  rw [mul_sum, ← sum_mass_const]
  refine sum_le_sum fun p hp => ?_
  have hsum : ∑ ξ, mass (c.atPoint o u ξ p) = mass (u.filter fun x => o.sees x p) := by
    rw [← sum_mass_fiber (u.filter fun x => o.sees x p) (fun x => c.key (o.cfg x))]
    apply sum_congr rfl
    intro i _
    congr 1
    ext x
    simp only [mem_atPoint, mem_filter, and_comm, and_left_comm]
  rw [← hsum, mul_sum, ← sum_mass_fiber univ c.key]
  exact sum_le_sum (fun ξ _ => h p (ha p hp) ξ)

end Cut

end Passage
