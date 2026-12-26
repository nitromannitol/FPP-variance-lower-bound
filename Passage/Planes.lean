module

public import Passage.Targets
public import Passage.Extensions

@[expose] public section

/-!
# One plane and insertion of a fast patch

A plane has a symmetric neighbourhood relation of degree at most κ.
For each configuration we test all rounded first hits on sufficiently
good paths. A forced location is close to all of them.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

/-- The possible costs of inserting one patch. The fast fillings
occupy a fraction at least p, and each patch has M total fillings. -/
structure Insertion where
  κ : ℝ
  p : ℝ
  M : ℝ
  K : ℕ
  hκ : 0 ≤ κ
  hp : 0 < p
  hM : 0 < M
  hK : 1 ≤ K
  hscale : 2 * κ ≤ K * p

/-- At one plane the geometric inputs are a rounded location map on
designated paths, a nonempty set of possible first hits on near paths,
and a test of regularity. The insertion operates on a whole configuration. -/
structure Plane (X Ω L : Type*) [Fintype Ω] (c : Insertion) where
  labels : Finset L
  loc : X → L
  regular : X → Prop
  hits : Ω → Finset L
  hood : L → Finset L
  fill : L → Ω → Finset Ω
  hits_ne : ∀ y, (hits y).Nonempty
  hits_sub : ∀ y, hits y ⊆ labels
  center : ∀ q ∈ labels, q ∈ hood q
  sub : ∀ q ∈ labels, hood q ⊆ labels
  symm : ∀ q ∈ labels, ∀ i ∈ hood q, q ∈ hood i
  degree : ∀ q ∈ labels, mass (hood q) ≤ c.κ
  fast : ∀ q ∈ labels, ∀ y, c.p * c.M ≤ mass (fill q y)
  inverse : ∀ q ∈ labels, ∀ z, mass (univ.filter fun y => z ∈ fill q y) ≤ c.M

variable {X Ω L Ξ : Type*} [Fintype Ω] {c : Insertion}

namespace Plane

variable (j : Plane X Ω L c)

/-- The original input may be charged for a location within three hops. -/
def outer (q : L) : Finset L :=
  (j.hood q).biUnion fun i => (j.hood i).biUnion j.hood

/-- A location near every rounded hit in the output. -/
def forces (q : L) (z : Ω) : Prop := j.hits z ⊆ j.hood q

/-- Perform all fast insertions at this plane if it is regular. -/
def post (x : X) (y : Ω) : Finset Ω :=
  if j.regular x then j.fill (j.loc x) y else ∅

/-- Markers for one plane, with no priority ordering required. -/
def markers : Markers X Ω L where
  labels := j.labels
  rank _ := 0
  matchesPath q x := j.loc x ∈ j.hood q
  covers q x := j.loc x ∈ j.outer q
  forces := j.forces

theorem triple {q i k w : L} (hi : i ∈ j.hood q) (hk : k ∈ j.hood i)
    (hw : w ∈ j.hood k) : w ∈ j.outer q :=
  mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨k, hk, hw⟩⟩

theorem outer_sub {q : L} (hq : q ∈ j.labels) : j.outer q ⊆ j.labels := by
  intro w hw
  obtain ⟨i, hi, hk⟩ := mem_biUnion.mp hw
  obtain ⟨k, hk', hw'⟩ := mem_biUnion.mp hk
  exact j.sub k (j.sub i (j.sub q hq hi) hk') hw'

theorem outer_mass {q : L} (hq : q ∈ j.labels) : mass (j.outer q) ≤ c.κ ^ 3 := by
  have hκ := c.hκ
  calc
    _ ≤ ∑ i ∈ j.hood q, mass ((j.hood i).biUnion j.hood) := mass_biUnion_le _ _
    _ ≤ ∑ _ ∈ j.hood q, c.κ * c.κ := by
      refine sum_le_sum ?_
      intro i hi
      have hi' := j.sub q hq hi
      refine (mass_biUnion_le _ _).trans ?_
      calc
        _ ≤ ∑ _ ∈ j.hood i, c.κ := sum_le_sum fun k hk => j.degree k (j.sub i hi' hk)
        _ ≤ c.κ * c.κ := by
          rw [sum_mass_const]
          exact mul_le_mul_of_nonneg_right (j.degree i hi') hκ
    _ ≤ _ := by
      rw [sum_mass_const, pow_succ', sq]
      exact mul_le_mul_of_nonneg_right (j.degree q hq) (by positivity)

theorem overlap (cut : Cut Ω L Ξ) (o : View X Ω L) (u : Finset X) (v : Finset Ω) :
    j.markers.Overlap cut o u v := by
  intro q hq k hk _ y _ hqy hky x _ _ hmatch
  obtain ⟨i, hi⟩ := j.hits_ne y
  exact j.triple (hqy hi) (j.symm k hk i (hky hi)) hmatch

theorem marker_cost {o : View X Ω L} {u : Finset X} {cut : Cut Ω L Ξ}
    (hallow : ∀ p ∈ j.labels, cut.allowed p)
    (hsee : ∀ x ∈ u, o.sees x (j.loc x)) (q : L) (hq : q ∈ j.markers.labels) :
    ∃ S : Finset L, S.Nonempty ∧ (∀ p ∈ S, cut.allowed p) ∧
      ∀ x ∈ u, j.markers.covers q x → mass S ≤ c.κ ^ 3 * mass (S.filter (o.sees x)) := by
  have h := j.center q hq
  refine ⟨j.outer q, ⟨q, j.triple h h h⟩, fun p hp => hallow p (j.outer_sub hq hp), ?_⟩
  intro x hx hq'
  refine (j.outer_mass hq).trans (le_mul_of_one_le_right (pow_nonneg c.hκ _) ?_)
  have hne : ((j.outer q).filter (o.sees x)).Nonempty :=
    ⟨j.loc x, mem_filter.mpr ⟨hq', hsee x hx⟩⟩
  unfold mass
  exact_mod_cast (card_pos.mpr hne : 1 ≤ _)

end Plane

end Passage
