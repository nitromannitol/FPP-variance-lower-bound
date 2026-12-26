module

public import Passage.Region

@[expose] public section

/-!
# An ordinary descent in the finite model

At the middle child we discard all popular inputs. At the right child
we discard those affected by the output markers. On the left we use
just the popular inputs. The choice among the three is made by the proof.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage.Region

variable {X Ω L Ξ I : Type*} [Fintype Ω] [Fintype Ξ]
    {F : Set (Region X Ω L Ξ)} {o : View X Ω L} {u : Finset X}
    {b A C D : Region X Ω L Ξ} {c : Cut Ω L Ξ}
    {a : Markers X Ω I} {K d : ℕ} {R s m κ : ℝ}

/-- A local comparison and two inclusions imply growth on at least one child. -/
theorem ordinary (hk : 1 ≤ K) (hd : 2 ≤ d)
    (hr : 0 < R) (hm : 0 < m) (hu : 0 < mass u) (hs : 0 < s)
    (hsize : (1 + s) * mass (b.change.outputs u) ≤ R * mass u)
    (hacc : b.Admissible o u) (hb : b.Bound o u m)
    (ha : A ∈ F) (hc : C ∈ F) (he : D ∈ F)
    (hA : b.Child A) (hC : b.Child C) (hD : b.Child D)
    (hcoarse : ∀ c' ∈ C.cuts, (∀ p, c'.allowed p → c.allowed p) ∧
      ∀ y z, c.key y = c.key z → c'.key y = c'.key z)
    (hκ : 0 ≤ κ) (hrκ : 100 * R * (κ * boost K d) ≤ 1)
    (hover : a.Overlap c o u (b.change.outputs u))
    (hcost : a.Cost c o u m κ)
    (hleft : mass (A.change.outputs (u.filter (c.popular o u (m * boost K d)))) ≤
      K * mass (a.charged c (b.change.outputs u) (m * boost K d)))
    (hmid : ∀ x ∈ u, ∀ z ∈ u, ∀ y, C.change x z y → b.change x z y)
    (hright : ∀ x ∈ u, ∀ z ∈ u, ∀ y, D.change x z y →
      b.change x z y ∧ c.key (o.cfg x) = c.key y ∧
      ∀ i ∈ a.labels, a.forces i y → a.matchesPath i x) :
    ∃ y ∈ records o F, y.depth = b.depth + 1 ∧ y.rank ≤ b.rank ∧ 0 < y.m ∧
      y.m ≤ m * boost K d ∧ 0 < y.u ∧ ∃ t, 0 < t ∧ t ≤ 3 / 2 * s + 1 ∧
      (1 + t) * y.v ≤ R * y.u ∧
      gain d * potential K d m (mass u) s ≤ potential K d y.m y.u t := by
  let f := u.filter (c.popular o u (m * boost K d))
  let v := b.change.outputs u
  let e := a.affected c o u v (m * boost K d)
  let w := a.charged c v (m * boost K d)
  have hfu : f ⊆ u := filter_subset _ _
  have hft : mass (u \ f) = mass u - mass f := eq_sub_of_add_eq (mass_sdiff hfu)
  have hm' := mul_pos hm (boost_pos K d)
  have hmle := le_mul_of_one_le_right hm.le (boost_one_le K d)
  by_cases htest : 2 * (1 + s) * mass f ≤ s * mass u
  · have him : C.change.outputs (u \ f) ⊆ v := Link.outputs_subset sdiff_subset hmid
    obtain ⟨hu', hv', hgain⟩ := middle_step K hd hm.le hr.le hs hu (mass_nonneg f)
      hsize htest (mass_mono him)
    rw [← hft] at hu' hv' hgain
    have hrec := stage_mem hc (hacc.restrict hC (show u \ f ⊆ u from sdiff_subset))
      (improve_bound hm'.le c hcoarse) hm'
    exact ⟨_, hrec, hC.1, hC.2.1, hm', le_rfl, hu', s / 2, by positivity,
      by linarith only [hs], hv', hgain⟩
  by_cases htest' : 36 / 100 * s * R * mass u ≤ (1 + s) ^ 2 * K * mass w
  · have hbound : mass e ≤ κ * boost K d * mass w :=
      Markers.affected_bound hm (boost_pos K d).le hκ hover hcost
    have hew : 100 * R * mass e ≤ mass w := by
      calc
        _ ≤ 100 * R * (κ * boost K d * mass w) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 100 * R * (κ * boost K d) * mass w := (mul_assoc _ _ _).symm
        _ ≤ mass w := mul_le_of_le_one_left (mass_nonneg _) hrκ
    have he' : e ⊆ u := Markers.affected_subset
    have hw' : w ⊆ v := Markers.charged_subset
    have him : D.change.outputs (u \ e) ⊆ v \ w :=
      Markers.right_inclusion hright (m * boost K d)
    have hnew : mass (D.change.outputs (u \ e)) ≤ mass v - mass w :=
      (mass_mono him).trans_eq (eq_sub_of_add_eq (mass_sdiff hw'))
    obtain ⟨hu', hv', hgain⟩ := right_step hk hd hm.le hr hs hu (mass_nonneg w)
      (mass_mono hw') hew hsize htest' hnew
    have het : mass (u \ e) = mass u - mass e := eq_sub_of_add_eq (mass_sdiff he')
    rw [← het] at hu' hv' hgain
    have hrec := record_subset he hD hacc hb hm (show u \ e ⊆ u from sdiff_subset)
    obtain ⟨hlo, hhi⟩ := stepRight_bounds hk
    refine ⟨_, hrec, hD.1, hD.2.1, hm, hmle, hu', (1 + stepRight K) * s,
      by positivity, ?_, hv', hgain⟩
    linarith only [hs, mul_le_mul_of_nonneg_right hhi hs.le]
  · obtain ⟨hu', hv', hgain⟩ := left_step hk hd hm.le hr.le hs hu
      (lt_of_not_ge htest) (lt_of_not_ge htest') hleft
    have hrec := record_subset ha hA hacc hb hm hfu
    exact ⟨_, hrec, hA.1, hA.2.1, hm, hmle, hu', s + 3 / 8 * (1 + s),
      by positivity, by linarith only [hs], hv', hgain⟩

end Passage.Region
