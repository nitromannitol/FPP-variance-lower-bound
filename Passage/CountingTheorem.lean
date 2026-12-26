module

public import Passage.Extensions
public import Passage.Ordinary
public import Passage.Reduction
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# A lower bound on the size of the image

The theorem is finite. The geometric data describe changes before a cut,
changes after it and composition of two changes. Each description concerns
actual configurations and marked paths. No bound on a multistep ratio is
required except a starting estimate at rank zero.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω L Ξ : Type*} [Fintype Ω] [Fintype Ξ]

/-- Image growth from local prefix operations. The observations contain at most
N possible locations on one cross section. Changes on the left admit extensions
of average degree α and inverse degree at most K α. Each relaxed marker is
covered at cost κ. The launch cut and the marker cut share their observed
prefix but have different allowed locations. The rank-zero estimate uses β. -/
theorem image_lower_bound (I Υ : Type*) (F : Set (Region X Ω L Ξ)) (o : View X Ω L)
    (root : Region X Ω L Ξ) (u₀ : Finset X) (hroot : root ∈ F) (hdepth : root.depth = 0)
    (hu₀ : root.Admissible o u₀) (hsize₀ : 0 < mass u₀)
    {K d J : ℕ} {R S κ β N umin : ℝ} (hK : 1 ≤ K) (hd : 2 ≤ d)
    (hr : 0 < R) (hr' : R ≤ 1) (hκ : 0 ≤ κ) (hrκ : 100 * R * (κ * boost K d) ≤ 1)
    (hS : 256 / R ≤ S) (hβ : 4 ≤ S * β)
    (hfloor : boost K d ^ J * umin * S ^ degree K d * fee K d R ^ root.rank ≤ mass u₀)
    (hfinal : N * mass (univ : Finset Ω) * S ^ degree K d * fee K d R ^ root.rank <
      gain d ^ J * mass u₀)
    (hcover : ∀ b ∈ F, ∃ c ∈ b.cuts, ∃ t : Finset L, mass t ≤ N ∧
      (∀ l ∈ t, c.allowed l) ∧ ∀ x, b.accepts x → ∃ l ∈ t, o.sees x l)
    (hbase : ∀ b ∈ F, b.rank = 0 → ∀ u, b.Admissible o u → umin ≤ mass u →
      β * mass u ≤ mass (b.change.outputs u))
    (hchildren : ∀ b ∈ F, b.depth < J → (0 < b.rank ∨ β < R) →
      ∀ u, b.Admissible o u → 0 < mass u →
      ∃ A ∈ F, ∃ C ∈ F, ∃ D ∈ F, b.Child A ∧ b.Child C ∧ b.Child D ∧
      ∃ c ∈ b.cuts, ∃ ca ∈ b.cuts, ca.key = c.key ∧ ∃ split : Split c Υ,
        (∀ c' ∈ C.cuts, (∀ p, c'.allowed p → c.allowed p) ∧
          ∀ y z, c.key y = c.key z → c'.key y = c'.key z) ∧
        (∀ x ∈ u, ∀ z ∈ u, ∀ y, C.change x z y → b.change x z y) ∧
        ∀ w ⊆ u, ∃ a : Markers X Ω I,
          (∀ i ∈ a.labels, ∃ P : Finset L, P.Nonempty ∧ (∀ p ∈ P, ca.allowed p) ∧
            ∀ x ∈ u, a.covers i x → mass P ≤ κ * mass (P.filter (o.sees x))) ∧
          a.Overlap c o u (b.change.outputs u) ∧
          (∀ x ∈ u, ∀ z ∈ u, ∀ y, D.change x z y →
            b.change x z y ∧ c.key (o.cfg x) = c.key y ∧
            ∀ i ∈ a.labels, a.forces i y → a.matchesPath i x) ∧
          ∃ α : ℝ, 0 < α ∧ ∃ post : Ω → Finset Ω,
            α * mass (A.change.outputs w) ≤ ∑ y ∈ A.change.outputs w, mass (post y) ∧
            (∀ z, mass ((A.change.outputs w).filter fun y => z ∈ post y) ≤ K * α) ∧
            ∀ y ∈ A.change.outputs w, ∀ z ∈ post y, ∃ x ∈ w, ∃ i ∈ a.labels,
              split.tail z = split.tail (o.cfg x) ∧
              ∀ p, c.allowed p → o.sees x p →
                ∀ x' ∈ u, c.key (o.cfg x') = c.key (o.cfg x) → o.sees x' p →
                  split.join z (o.cfg x') ∈ b.change.outputs u ∧
                    a.forces i (split.join z (o.cfg x')))
    (hcompose : ∀ b ∈ F, b.depth < J → 0 < b.rank → ∀ u, b.Admissible o u →
      ∃ D ∈ F, b.Child D ∧ D.rank < b.rank ∧
      ∃ C : Fin 16 → Region X Ω L Ξ, (∀ i, C i ∈ F) ∧
        (∀ i, (C i).depth = b.depth + 1) ∧ (∀ i, (C i).rank < b.rank) ∧
        (∀ i, (C i).cuts ⊆ b.cuts) ∧
        ∃ f : Edge X Ω → X, ∃ bin : Edge X Ω → Fin 16,
          (∀ e ∈ D.change.edges u, o.cfg (f e) = e.out) ∧
          (∀ e ∈ D.change.edges u, (C (bin e)).accepts (f e)) ∧
          (∀ e ∈ D.change.edges u, ∀ c ∈ (C (bin e)).cuts,
            c.key (o.cfg e.left) = c.key (o.cfg (f e))) ∧
          (∀ e ∈ D.change.edges u, ∀ c ∈ (C (bin e)).cuts,
            ∀ p, c.allowed p → o.sees (f e) p → o.sees e.left p) ∧
          ∀ e ∈ D.change.edges u, ∀ e' ∈ D.change.edges u, ∀ y,
            (C (bin e')).change (f e) (f e') y → b.change e.left e'.right y) :
    R * mass u₀ < 2 * mass (root.change.outputs u₀) := by
  have hrec := Region.initial hroot hu₀
  refine descent (Region.records o F) hrec hdepth rfl hsize₀ hr hr' hS hfloor hfinal
    (fun _ hp => Region.record_bound hp hcover) ?_ ?_ ?_
  · intro x hx hxrank hxmin
    obtain ⟨b, hb, u, m, hu, -, -, rfl⟩ := hx
    have hS' : 0 ≤ S := (zero_le_one.trans (slack_base hr hr')).trans hS
    calc
      4 * mass u ≤ S * β * mass u := mul_le_mul_of_nonneg_right hβ (mass_nonneg u)
      _ = S * (β * mass u) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbase b hb hxrank u hu hxmin) hS'
  · intro x hx hxd hxm hxu hxmin s hs hratio
    obtain ⟨b, hb, u, m, hu, hbound, -, rfl⟩ := hx
    change 0 < mass u at hxu
    change (1 + s) * mass (b.change.outputs u) ≤ R * mass u at hratio
    have hstart : 0 < b.rank ∨ β < R := by
      rcases Nat.eq_zero_or_pos b.rank with h | h
      · right
        apply lt_of_mul_lt_mul_right _ hxu.le
        have hgap := hbase _ hb h u hu hxmin
        have hpos := mul_pos hs (mul_pos hr hxu)
        have hl := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 1 + s by positivity)
        by_contra! hbad
        have ht := mul_le_mul_of_nonneg_left hbad (show 0 ≤ 1 + s by positivity)
        linarith only [hl, ht, hpos, hratio]
      exact Or.inl h
    obtain ⟨A, ha, C, hc, D, he, hA, hC, hD, c, -, ca, hca, hkeys, split, hcoarse, hmid, hlocal⟩ :=
      hchildren b hb hxd hstart u hu hxu
    let w := u.filter (c.popular o u (m * boost K d))
    obtain ⟨a, hsee, hover, hright, α, hα, post, hfor, hback, hcopy⟩ :=
      hlocal w (filter_subset _ _)
    have hcost := Markers.cost_of_visits hxm hκ (hbound ca hca) hsee
    have hcost' : a.Cost c o u m κ := by
      unfold Markers.Cost Cut.states Cut.fiber at hcost ⊢
      rw [hkeys] at hcost
      exact hcost
    have hleft := Markers.left_extensions split post (mul_pos hxm (boost_pos K d)).le
      hα hu.1 hfor hback hcopy
    exact Region.ordinary hK hd hr hxm hxu hs hratio hu hbound ha hc he
      hA hC hD hcoarse hκ hrκ hover hcost' hleft hmid hright
  · intro x hx hxd hxm _ _ hxrank hsmall
    obtain ⟨b, hb, u, m, hu, hbound, -, rfl⟩ := hx
    obtain ⟨D, hd', hD, hrank, C, hc, hcd, hcr, hcuts, f, bin,
      hcfg, hmark, hkey, hsees, hlink⟩ := hcompose b hb hxd hxrank u hu
    have hcard : mass (univ : Finset (Fin 16)) ≤ 16 := by
      rw [mass, card_fin]
      norm_num
    exact Region.reduce hr hr' hxm hsmall hu hbound hcard f bin hd' hD hrank
      hc hcd hcr hcuts hcfg hmark hkey hsees hlink

end Passage
