module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Counting in finite spaces

The counting mass of a family of marked inputs is used only when different
members have different underlying configurations. No measurable choice of
a mark on an infinite sample space is required.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Y I : Type*}

/-- Counting mass, with the same normalization for inputs and outputs. -/
def mass (s : Finset X) : ℝ := s.card

theorem mass_nonneg (s : Finset X) : 0 ≤ mass s :=
  Nat.cast_nonneg _

@[simp] theorem mass_empty : mass (∅ : Finset X) = 0 := by
  rw [mass, card_empty, Nat.cast_zero]

theorem mass_pos {s : Finset X} : 0 < mass s ↔ s.Nonempty := by
  rw [mass, Nat.cast_pos, card_pos]

theorem mass_mono {s t : Finset X} (h : s ⊆ t) : mass s ≤ mass t :=
  Nat.cast_le.mpr (card_le_card h)

theorem mass_union_le (s t : Finset X) : mass (s ∪ t) ≤ mass s + mass t := by
  unfold mass
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (card_union_le _ _)

theorem mass_union {s t : Finset X} (h : Disjoint s t) :
    mass (s ∪ t) = mass s + mass t := by
  rw [mass, card_union_of_disjoint h, Nat.cast_add]
  rfl

theorem mass_image {s : Finset X} {f : X → Y} (h : Set.InjOn f ↑s) :
    mass (s.image f) = mass s := by
  rw [mass, card_image_of_injOn h]
  rfl

theorem mass_inject {s : Finset X} {t : Finset Y} (f : X → Y)
    (ht : ∀ x ∈ s, f x ∈ t) (hf : Set.InjOn f ↑s) : mass s ≤ mass t :=
  Nat.cast_le.mpr (card_le_card_of_injOn f (fun x hx => ht x hx) hf)

theorem mass_filter_add (s : Finset X) (p : X → Prop) :
    mass (s.filter p) + mass (s.filter fun x => ¬p x) = mass s := by
  unfold mass
  rw [← Nat.cast_add, card_filter_add_card_filter_not]

theorem mass_sdiff {s t : Finset X} (h : t ⊆ s) :
    mass (s \ t) + mass t = mass s := by
  unfold mass
  rw [← Nat.cast_add, card_sdiff_add_card_eq_card h]

theorem mass_biUnion_le (s : Finset I) (f : I → Finset X) :
    mass (s.biUnion f) ≤ ∑ i ∈ s, mass (f i) := by
  unfold mass
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr card_biUnion_le

theorem sum_mass_const (s : Finset X) (b : ℝ) : ∑ _ ∈ s, b = mass s * b := by
  rw [sum_const, nsmul_eq_mul]
  rfl

theorem sum_mass_fiber [Fintype I] (s : Finset X) (f : X → I) :
    ∑ i, mass (s.filter fun x => f x = i) = mass s := by
  simp only [mass, ← sum_boole]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, nsmul_eq_mul, mul_one]

theorem sum_mass_filter (s : Finset X) (t : Finset Y) (r : X → Y → Prop) :
    ∑ x ∈ s, mass (t.filter (r x)) =
      ∑ y ∈ t, mass (s.filter fun x => r x y) := by
  simp only [mass, ← sum_boole]
  rw [sum_comm]

/-- Bounds an input family by counting edges first from the left and then from the right. -/
theorem count_relation (s : Finset X) (t : Finset Y) (r : X → Y → Prop)
    {a b : ℝ} (hleft : ∀ x ∈ s, a ≤ mass (t.filter (r x)))
    (hright : ∀ y ∈ t, mass (s.filter fun x => r x y) ≤ b) :
    mass s * a ≤ mass t * b := by
  calc
    mass s * a = ∑ _ ∈ s, a := (sum_mass_const _ _).symm
    _ ≤ ∑ x ∈ s, mass (t.filter (r x)) := sum_le_sum hleft
    _ = ∑ y ∈ t, mass (s.filter fun x => r x y) := sum_mass_filter _ _ _
    _ ≤ ∑ _ ∈ t, b := sum_le_sum hright
    _ = mass t * b := sum_mass_const _ _

/-- A partition with finitely many possible values has a large cell. -/
theorem exists_large_fiber [Fintype I] [Nonempty I] (s : Finset X) (f : X → I) :
    ∃ i, mass s ≤ mass (univ : Finset I) * mass (s.filter fun x => f x = i) := by
  obtain ⟨i, -, h⟩ := exists_max_image univ
    (fun i => mass (s.filter fun x => f x = i)) univ_nonempty
  refine ⟨i, ?_⟩
  calc
    mass s = ∑ j, mass (s.filter fun x => f x = j) := (sum_mass_fiber _ _).symm
    _ ≤ ∑ _ : I, mass (s.filter fun x => f x = i) := sum_le_sum h
    _ = _ := sum_mass_const _ _

end Passage
