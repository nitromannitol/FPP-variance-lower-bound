module

public import Passage.Planes

@[expose] public section

/-!
# Counting simple insertions

The same activated-plane estimate is used both at a single-patch target
and to append one extra patch to a shorter change on the left.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω L Ξ I : Type*} [Fintype Ω] {c : Insertion}

/-- Average number of extensions including inputs on which no insertion is made. -/
def Insertion.quota (c : Insertion) : ℝ := c.p * c.M / 2

theorem Insertion.quota_pos (c : Insertion) : 0 < c.quota :=
  div_pos (mul_pos c.hp c.hM) (by norm_num)

theorem Insertion.cap (c : Insertion) : c.κ * c.M ≤ c.K * c.quota := by
  unfold Insertion.quota
  linarith only [mul_le_mul_of_nonneg_right c.hscale c.hM.le]

namespace Plane

variable {s : Finset I} {f : I → X} {y : I → Ω} (j : Plane X Ω L c)

/-- Positive average number of extensions when the plane is regular for at least half. -/
theorem forward (hloc : ∀ i ∈ s, j.loc (f i) ∈ j.labels)
    (hreg : mass s ≤ 2 * mass (s.filter fun i => j.regular (f i))) :
    c.quota * mass s ≤ ∑ i ∈ s, mass (j.post (f i) (y i)) := by
  let t := s.filter fun i => j.regular (f i)
  calc
    _ ≤ mass t * (c.p * c.M) := by
      unfold Insertion.quota
      linarith only [mul_le_mul_of_nonneg_right hreg (mul_pos c.hp c.hM).le]
    _ = ∑ _ ∈ t, c.p * c.M := (sum_mass_const _ _).symm
    _ ≤ ∑ i ∈ t, mass (j.post (f i) (y i)) := by
      refine sum_le_sum (fun i hi => ?_)
      obtain ⟨his, hreg'⟩ := mem_filter.mp hi
      rw [post, ite_eq_left hreg']
      exact j.fast _ (hloc i his) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => mass_nonneg _)

/-- Each output determines a finite neighbourhood of possible patch centres.
At each of these centres only the original filling has been forgotten. -/
theorem backward (hloc : ∀ i ∈ s, j.loc (f i) ∈ j.labels)
    (hinj : Set.InjOn y ↑s)
    (hforce : ∀ i ∈ s, ∀ z ∈ j.post (f i) (y i), j.forces (j.loc (f i)) z)
    (z : Ω) :
    mass (s.filter fun i => z ∈ j.post (f i) (y i)) ≤ c.K * c.quota := by
  obtain ⟨w, hw⟩ := j.hits_ne z
  have hw' := j.hits_sub z hw
  let P := fun q => univ.filter fun y => z ∈ j.fill q y
  have hcount : mass ((j.hood w).biUnion P) ≤ c.κ * c.M := by
    refine (mass_biUnion_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ j.hood w, c.M := sum_le_sum fun q hq => j.inverse q (j.sub w hw' hq) z
      _ ≤ _ := by
        rw [sum_mass_const]
        exact mul_le_mul_of_nonneg_right (j.degree w hw') c.hM.le
  refine le_trans (mass_inject y ?_ (hinj.mono (filter_subset _ _))) (hcount.trans c.cap)
  intro i hi
  obtain ⟨his, hpost⟩ := mem_filter.mp hi
  have hwloc := j.symm _ (hloc i his) _ (hforce i his z hpost hw)
  refine mem_biUnion.mpr ⟨_, hwloc, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  unfold post at hpost
  split at hpost
  · exact hpost
  · exact (notMem_empty _ hpost).elim

end Plane

/-- A collection of possible planes in a strip. The regularity statement
is pointwise on accepted marks. -/
structure Strip (o : View X Ω L) (B : Block X Ω L Ξ) (c : Insertion) where
  domain : Finset ℕ
  nonempty : domain.Nonempty
  plane : ℕ → Plane X Ω L c
  loc : ∀ j ∈ domain, ∀ x, B.accepts x → (plane j).loc x ∈ (plane j).labels
  sees : ∀ j ∈ domain, ∀ x, B.accepts x → o.sees x ((plane j).loc x)
  often : ∀ x, B.accepts x → mass domain ≤
    2 * mass (domain.filter fun j => (plane j).regular x)

namespace Strip

variable {o : View X Ω L} {B : Block X Ω L Ξ} {s : Finset I} {f : I → X}
    (a : Strip o B c)

/-- One plane works simultaneously for half of any finite list of accepted marks,
including repetitions in the list. -/
theorem choose_plane (h : ∀ i ∈ s, B.accepts (f i)) :
    ∃ j ∈ a.domain, mass s ≤ 2 * mass (s.filter fun i => (a.plane j).regular (f i)) := by
  let t := fun j => s.filter fun i => (a.plane j).regular (f i)
  obtain ⟨j, hj, hmax⟩ := exists_max_image a.domain (fun k => mass (t k)) a.nonempty
  refine ⟨j, hj, ?_⟩
  apply le_of_mul_le_mul_right _ (mass_pos.mpr a.nonempty)
  calc
    _ = ∑ _ ∈ s, mass a.domain := (sum_mass_const _ _).symm
    _ ≤ ∑ i ∈ s, 2 * mass (a.domain.filter fun k => (a.plane k).regular (f i)) :=
      sum_le_sum fun i hi => a.often _ (h i hi)
    _ = 2 * ∑ k ∈ a.domain, mass (t k) := by
      rw [← mul_sum, sum_mass_filter s a.domain (fun i k => (a.plane k).regular (f i))]
    _ ≤ 2 * ∑ _ ∈ a.domain, mass (t j) := mul_le_mul_of_nonneg_left (sum_le_sum hmax) (by norm_num)
    _ = _ := by rw [sum_mass_const, mul_comm (mass a.domain), mul_assoc]

/-- The unit estimate is uniform in the number of configurations. -/
theorem unit_mass {u : Finset X} (hu : Set.InjOn o.cfg ↑u)
    (hacc : ∀ x ∈ u, B.accepts x)
    (hunit : ∀ j ∈ a.domain, ∀ x, B.accepts x →
      ∀ z ∈ (a.plane j).post x (o.cfg x),
        B.raw x x z ∧ (a.plane j).forces ((a.plane j).loc x) z) :
    mass u ≤ c.K * mass (B.raw.outputs u) := by
  obtain ⟨j, hj, hreg⟩ := a.choose_plane (s := u) (f := id) hacc
  let p := a.plane j
  have hl : ∀ x ∈ u, p.loc (id x) ∈ p.labels :=
    fun x hx => a.loc j hj x (hacc x hx)
  have hf := p.forward (y := o.cfg) hl hreg
  have hb := p.backward hl hu (fun x hx z hz => (hunit j hj x (hacc x hx) z hz).2)
  apply le_of_mul_le_mul_left _ c.quota_pos
  have hs : ∀ x ∈ u, p.post x (o.cfg x) ⊆ B.raw.outputs u := by
    intro x hx z hz
    exact Link.mem_outputs.mpr ⟨x, hx, x, hx, (hunit j hj x (hacc x hx) z hz).1⟩
  calc
    _ ≤ ∑ x ∈ u, mass (p.post x (o.cfg x)) := hf
    _ = ∑ z ∈ B.raw.outputs u, mass (u.filter fun x => z ∈ p.post x (o.cfg x)) := by
      convert sum_mass_filter u (B.raw.outputs u) (fun x z => z ∈ p.post x (o.cfg x)) using 1
      · refine sum_congr rfl fun x hx => congrArg mass ?_
        ext z
        simp only [mem_filter]
        exact ⟨fun hz => ⟨hs x hx hz, hz⟩, And.right⟩
      · refine sum_congr rfl fun z _ => congrArg mass ?_
        ext x
        simp only [mem_filter]
    _ ≤ ∑ _ ∈ B.raw.outputs u, c.K * c.quota := sum_le_sum (fun z _ => hb z)
    _ = _ := by rw [sum_mass_const]; ring

end Strip

end Passage
