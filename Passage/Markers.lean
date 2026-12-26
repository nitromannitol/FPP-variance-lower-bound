module

public import Passage.Cut
public import Passage.Packing

@[expose] public section

/-!
# Comparing completion counts at one cut

A marker can be a single location or a list. Membership of a marked input in
the enlarged class costs a bounded multiple of a single location test. We
sum this cost over a disjoint family of sections selected by rank.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

/-- Data for a family of markers at one cut. -/
structure Markers (X Ω I : Type*) where
  /-- Labels available in this comparison. -/
  labels : Finset I
  /-- Position determining the order of greedy selection. -/
  rank : I → ℝ
  /-- The designated path visits this marker. -/
  matchesPath : I → X → Prop
  /-- A relaxed form of the marker visit. -/
  covers : I → X → Prop
  /-- Every sufficiently good path in this configuration visits the marker. -/
  forces : I → Ω → Prop

namespace Markers

variable {X Ω I L Ξ : Type*}

variable (a : Markers X Ω I) (c : Cut Ω L Ξ) (o : View X Ω L)
    (u : Finset X) (v : Finset Ω)

/-- The output section on which a marker is forced. -/
def sectionOut (ξ : Ξ) (i : I) : Finset Ω := (c.fiber v ξ).filter (a.forces i)

/-- Geometric overlap condition at a common observed prefix. -/
def Overlap : Prop :=
  ∀ i ∈ a.labels, ∀ j ∈ a.labels, a.rank i ≤ a.rank j →
    ∀ y ∈ v, a.forces i y → a.forces j y →
    ∀ x ∈ u, c.key (o.cfg x) = c.key y → a.matchesPath j x → a.covers i x

variable [Fintype Ω]

/-- A label is eligible if the output probability in the section is large. -/
def eligible (m : ℝ) (ξ : Ξ) : Finset I :=
  a.labels.filter fun i => mass (c.fiber univ ξ) < m * mass (a.sectionOut c v ξ i)

/-- Marked inputs that match some eligible label at their own prefix. -/
def affected (m : ℝ) : Finset X :=
  u.filter fun x => ∃ i ∈ a.eligible c v m (c.key (o.cfg x)), a.matchesPath i x

/-- Outputs forcing some eligible marker at their own prefix. -/
def charged (m : ℝ) : Finset Ω :=
  v.filter fun y => ∃ i ∈ a.eligible c v m (c.key y), a.forces i y

variable {a c o u v} {m b K : ℝ}

omit [Fintype Ω] in
@[simp] theorem mem_sectionOut {ξ : Ξ} {i : I} {y : Ω} :
    y ∈ a.sectionOut c v ξ i ↔ y ∈ v ∧ c.key y = ξ ∧ a.forces i y := by
  simp only [sectionOut, mem_filter, Cut.mem_fiber, and_assoc]

@[simp] theorem mem_eligible {ξ : Ξ} {i : I} :
    i ∈ a.eligible c v m ξ ↔ i ∈ a.labels ∧
      mass (c.fiber univ ξ) < m * mass (a.sectionOut c v ξ i) := mem_filter

@[simp] theorem mem_affected {x : X} :
    x ∈ a.affected c o u v m ↔
      x ∈ u ∧ ∃ i ∈ a.eligible c v m (c.key (o.cfg x)), a.matchesPath i x := mem_filter

@[simp] theorem mem_charged {y : Ω} :
    y ∈ a.charged c v m ↔ y ∈ v ∧ ∃ i ∈ a.eligible c v m (c.key y), a.forces i y :=
  mem_filter

variable (a c o u v)

/-- Local cost estimate for one relaxed visit. -/
def Cost (m K : ℝ) : Prop :=
  ∀ ξ, ∀ i ∈ a.labels, m * mass ((c.states o u ξ).filter (a.covers i)) ≤
    K * mass (c.fiber univ ξ)

variable {a c o u v}

theorem affected_subset : a.affected c o u v m ⊆ u := filter_subset _ _

theorem charged_subset : a.charged c v m ⊆ v := filter_subset _ _

theorem states_affected (ξ : Ξ) :
    c.states o (a.affected c o u v m) ξ =
      (a.eligible c v m ξ).biUnion
        (fun i => (c.states o u ξ).filter (a.matchesPath i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxa, hkey⟩ := Cut.mem_states.mp hx
    obtain ⟨hxu, i, hi, hxi⟩ := mem_affected.mp hxa
    rw [hkey] at hi
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨Cut.mem_states.mpr ⟨hxu, hkey⟩, hxi⟩⟩
  · intro hx
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨hxs, hmatch⟩ := mem_filter.mp hxi
    obtain ⟨hxu, hkey⟩ := Cut.mem_states.mp hxs
    rw [← hkey] at hi
    exact Cut.mem_states.mpr ⟨mem_affected.mpr ⟨hxu, i, hi, hmatch⟩, hkey⟩

theorem fiber_charged (ξ : Ξ) :
    c.fiber (a.charged c v m) ξ =
      (a.eligible c v m ξ).biUnion (a.sectionOut c v ξ) := by
  ext y
  constructor
  · intro hy
    obtain ⟨hya, hkey⟩ := Cut.mem_fiber.mp hy
    obtain ⟨hyv, i, hi, hyi⟩ := mem_charged.mp hya
    rw [hkey] at hi
    exact mem_biUnion.mpr ⟨i, hi, mem_sectionOut.mpr ⟨hyv, hkey, hyi⟩⟩
  · intro hy
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
    obtain ⟨hyv, hkey, hforce⟩ := mem_sectionOut.mp hyi
    rw [← hkey] at hi
    exact Cut.mem_fiber.mpr ⟨mem_charged.mpr ⟨hyv, i, hi, hforce⟩, hkey⟩

/-- Charge all eligible configurations, even when one section forces many labels. -/
theorem affected_bound [Fintype Ξ] (hm : 0 < m) (hb : 0 ≤ b) (hk : 0 ≤ K)
    (hover : a.Overlap c o u v) (hcost : a.Cost c o u m K) :
    mass (a.affected c o u v (m * b)) ≤ K * b * mass (a.charged c v (m * b)) := by
  rw [← sum_mass_fiber (a.affected c o u v (m * b)) (fun x => c.key (o.cfg x)),
    ← sum_mass_fiber (a.charged c v (m * b)) c.key, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  change mass (c.states o _ ξ) ≤ K * b * mass (c.fiber _ ξ)
  rw [states_affected, fiber_charged]
  refine ordered_packing _ a.rank _ (fun i => (c.states o u ξ).filter (a.covers i)) _
    (mul_nonneg hk hb) ?_ ?_ ?_
  · intro i hi
    obtain ⟨-, hlt⟩ := mem_eligible.mp hi
    by_contra he
    have hzero := not_nonempty_iff_eq_empty.mp he
    rw [hzero, mass_empty, mul_zero] at hlt
    exact (mass_nonneg _).not_gt hlt
  · intro i hi
    obtain ⟨hi', hlt⟩ := mem_eligible.mp hi
    apply le_of_mul_le_mul_left _ hm
    calc
      _ ≤ K * mass (c.fiber univ ξ) := hcost ξ i hi'
      _ ≤ K * (m * b * mass (a.sectionOut c v ξ i)) := mul_le_mul_of_nonneg_left hlt.le hk
      _ = _ := by rw [← mul_assoc, ← mul_assoc, mul_comm K m, mul_assoc m K, mul_assoc m]
  · intro i hi j hj hij hd x hx
    obtain ⟨y, hyi, hyj⟩ := not_disjoint_iff.mp hd
    obtain ⟨hy, hyξ, hfi⟩ := mem_sectionOut.mp hyi
    obtain ⟨hx', hxj⟩ := mem_filter.mp hx
    obtain ⟨hxu, hxξ⟩ := Cut.mem_states.mp hx'
    exact mem_filter.mpr ⟨hx', hover i (mem_eligible.mp hi).1 j (mem_eligible.mp hj).1 hij
      y hy hfi (mem_sectionOut.mp hyj).2.2 x hxu (hxξ.trans hyξ.symm) hxj⟩

end Markers

end Passage
