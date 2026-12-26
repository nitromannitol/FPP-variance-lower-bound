module

public import Passage.Relation

@[expose] public section

/-!
# Prefix and suffix recombination

A fixed prefix and a fixed suffix determine a unique configuration.
For the comparisons it suffices to require a recombination operation on
configurations, without choosing labels for unattained observations.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω Ξ Υ L I : Type*}

/-- A cut with complementary information and a way to replace the prefix. -/
structure Split (c : Cut Ω L Ξ) (Υ : Type*) where
  /-- Unobserved part of the configuration. -/
  tail : Ω → Υ
  /-- Use exactly the first argument's prefix and the second argument's suffix. -/
  join : Ω → Ω → Ω
  key_join : ∀ y z, c.key (join y z) = c.key y
  tail_join : ∀ y z, tail (join y z) = tail z
  ext : ∀ y z, c.key y = c.key z → tail y = tail z → y = z

namespace Split

variable {c : Cut Ω L Ξ} (d : Split c Υ)

theorem join_injective (y : Ω) {z w : Ω} (h : c.key z = c.key w)
    (h' : d.join y z = d.join y w) : z = w := by
  apply d.ext z w h
  rw [← d.tail_join y z, h', d.tail_join]

theorem join_same {y z : Ω} (h : d.tail y = d.tail z) : d.join y z = y :=
  d.ext _ _ (d.key_join y z) ((d.tail_join y z).trans h.symm)

include d in
theorem uniform [Fintype Ω] : Markers.UniformCut c := by
  have hle : ∀ z y, mass (c.fiber univ (c.key z)) ≤ mass (c.fiber univ (c.key y)) := by
    intro z y
    refine mass_inject (d.join y) (fun w _ => Cut.mem_fiber.mpr ⟨mem_univ _, d.key_join y w⟩)
      (fun w hw w' hw' => d.join_injective y ?_)
    exact (Cut.mem_fiber.mp hw).2.trans (Cut.mem_fiber.mp hw').2.symm
  exact fun y z => le_antisymm (hle y z) (hle z y)

/-- Distinct input suffixes survive a common change before the cut. -/
theorem copies {a : Markers X Ω I} {o : View X Ω L} {u : Finset X} {v : Finset Ω}
    {z : X} {p : L} {y : Ω} {i : I} (hi : i ∈ a.labels)
    (hinj : Set.InjOn o.cfg ↑u) (hz : z ∈ u) (hp : o.sees z p)
    (htail : d.tail y = d.tail (o.cfg z))
    (h : ∀ x ∈ u, c.key (o.cfg x) = c.key (o.cfg z) → o.sees x p →
      d.join y (o.cfg x) ∈ v ∧ a.forces i (d.join y (o.cfg x))) :
    a.Copies c o u v z p y := by
  have hy := h z hz rfl hp
  rw [d.join_same htail] at hy
  refine ⟨i, hi, hy.2, hy.1, fun x => d.join y (o.cfg x), ?_, ?_⟩
  · intro x hx w hw hjoin
    obtain ⟨hxu, hxξ, -⟩ := Cut.mem_atPoint.mp hx
    obtain ⟨hwu, hwξ, -⟩ := Cut.mem_atPoint.mp hw
    exact hinj hxu hwu (d.join_injective y (hxξ.trans hwξ.symm) hjoin)
  · intro x hx
    obtain ⟨hxu, hxξ, hxp⟩ := Cut.mem_atPoint.mp hx
    obtain ⟨hv, hf⟩ := h x hxu hxξ hxp
    exact Markers.mem_sectionOut.mpr ⟨hv, d.key_join _ _, hf⟩

end Split

end Passage
