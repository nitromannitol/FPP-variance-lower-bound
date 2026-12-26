module

public import LatticeFPP.Hybrid
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Consecutive positions of the path

For the half-open span [i,j) we use the edges in the suffix beginning
at i which have disappeared from the suffix at j. On a simple path
these are exactly the edges in the indicated subwalk.
-/

open Finset
open scoped Classical

noncomputable section

namespace LatticeFPP

structure Span where
  lo : ℕ
  hi : ℕ

namespace Span

variable {E : Type*} (B : Span)

/-- Indexed by the number of edges already traversed. -/
def cuts := Icc B.lo B.hi

def inside (C : Span) := C.lo ≤ B.lo ∧ B.hi ≤ C.hi

def before (C : Span) := B.hi ≤ C.lo

def edges (p : List E) : Finset E :=
  (p.drop B.lo).toFinset \ (p.drop B.hi).toFinset

def chunk (i L : ℕ) : Span := ⟨i, i + L⟩

variable {B C D : Span} {p : List E} {e : E} {i j L : ℕ}

theorem mem : e ∈ B.edges p ↔ e ∈ p.drop B.lo ∧ e ∉ p.drop B.hi := by
  simp only [edges, mem_sdiff, List.mem_toFinset]

theorem inside.trans (h : B.inside C) (h' : C.inside D) : B.inside D :=
  ⟨h'.1.trans h.1, h.2.trans h'.2⟩

theorem inside.cuts (h : B.inside C) : B.cuts ⊆ C.cuts := by
  intro k hk
  obtain ⟨hl, hu⟩ := mem_Icc.mp hk
  exact mem_Icc.mpr ⟨h.1.trans hl, hu.trans h.2⟩

theorem inside.edges (h : B.inside C) (p : List E) : B.edges p ⊆ C.edges p := by
  intro e he
  obtain ⟨hl, hh⟩ := mem.mp he
  exact mem.mpr ⟨drop_subset p h.1 hl, fun hm => hh (drop_subset p h.2 hm)⟩

theorem in_path (h : e ∈ B.edges p) : e ∈ p :=
  List.drop_subset _ _ (mem.mp h).1

theorem after (h : e ∈ B.edges p) (hi : i ≤ B.lo) : e ∈ p.drop i :=
  drop_subset p hi (mem.mp h).1

theorem prior (h : e ∈ B.edges p) (hj : B.hi ≤ j) : e ∉ p.drop j :=
  fun he => (mem.mp h).2 (drop_subset p hj he)

theorem before.disjoint (h : B.before C) (p : List E) :
    Disjoint (B.edges p) (C.edges p) := by
  exact disjoint_left.mpr fun _ he he' => (mem.mp he).2 (after he' h)

theorem chunk_inside : (chunk i L).inside B ↔ B.lo ≤ i ∧ i + L ≤ B.hi := Iff.rfl

theorem chunk_eq (p : List E) (hp : p.Nodup) (i L : ℕ) :
    (chunk i L).edges p = ((p.drop i).take L).toFinset := by
  have hnd := (List.drop_sublist i p).nodup hp
  have hd : (p.drop i).take L |>.Disjoint ((p.drop i).drop L) := by
    apply List.Nodup.disjoint
    rw [List.take_append_drop]
    exact hnd
  ext e
  rw [mem, List.mem_toFinset]
  change (e ∈ p.drop i ∧ e ∉ p.drop (i + L)) ↔ _
  rw [← List.drop_drop]
  constructor
  · rintro ⟨he, he'⟩
    have ht : e ∈ (p.drop i).take L ++ (p.drop i).drop L := by
      rw [List.take_append_drop]
      exact he
    exact (List.mem_append.mp ht).resolve_right he'
  · exact fun he => ⟨List.take_subset _ _ he, hd he⟩

theorem chunk_card (p : List E) (hp : p.Nodup) (i L : ℕ) :
    ((chunk i L).edges p).card ≤ L := by
  rw [chunk_eq _ hp]
  rw [List.toFinset_card_of_nodup ((List.take_sublist _ _).nodup
    ((List.drop_sublist i p).nodup hp)), List.length_take]
  exact min_le_left _ _

end Span

end LatticeFPP
