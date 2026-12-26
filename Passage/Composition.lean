module

public import Passage.Matching

@[expose] public section

/-!
# Assignments to matched outputs

The left endpoint of the matched edge supplies the earlier path and
the right endpoint supplies the configuration used in the composition.
Only the right edge must have the requested bin for the inclusion of images.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω L Ξ I E : Type*}

/-- Bound the mass of an image without requiring injectivity. -/
theorem mass_image_le (f : X → Ω) (s : Finset X) : mass (s.image f) ≤ mass s :=
  Nat.cast_le.mpr card_image_le

/-- Moving marks along a partial matching preserves all inherited tests. -/
theorem Cut.Cap.transport [Fintype Ω] {u : Finset X} {c : Cut Ω L Ξ}
    {o : View X Ω L} {m : ℝ} (h : c.Cap o u m) (hm : 0 ≤ m)
    {t : Finset E} (f g : E → X) (hinj : Set.InjOn g ↑t)
    (hu : ∀ e ∈ t, g e ∈ u)
    (hkey : ∀ e ∈ t, c.key (o.cfg (g e)) = c.key (o.cfg (f e)))
    (hsees : ∀ e ∈ t, ∀ p, c.allowed p → o.sees (f e) p → o.sees (g e) p) :
    c.Cap o (t.image f) m := by
  intro p hp ξ
  let s := t.filter fun e => g e ∈ c.atPoint o u ξ p
  have hs : s ⊆ t := filter_subset _ _
  have him : c.atPoint o (t.image f) ξ p ⊆ s.image f := by
    intro x hx
    obtain ⟨hxt, hxξ, hxp⟩ := Cut.mem_atPoint.mp hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hxt
    have hg : g e ∈ c.atPoint o u ξ p := Cut.mem_atPoint.mpr
      ⟨hu e he, (hkey e he).trans hxξ, hsees e he p hp hxp⟩
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hg⟩, rfl⟩
  have hmass : mass s ≤ mass (c.atPoint o u ξ p) :=
    mass_inject g (fun _ he => (mem_filter.mp he).2) (hinj.mono hs)
  have hle := (mass_mono him).trans ((mass_image_le _ _).trans hmass)
  exact (mul_le_mul_of_nonneg_left hle hm).trans (h p hp ξ)

/-- Distinct matched outputs give the same number of states, still distinct
after forgetting their new paths. -/
theorem assignment {t : Finset (Edge X Ω)} (f : Edge X Ω → X) (cfg : X → Ω)
    (h : ∀ e ∈ t, cfg (f e) = e.out) (hinj : Set.InjOn (@Edge.out X Ω) ↑t) :
    mass (t.image f) = mass t ∧ Set.InjOn cfg ↑(t.image f) := by
  have hi : Set.InjOn (cfg ∘ f) ↑t := by
    intro e he e' he' hh
    exact hinj he he' ((h e he).symm.trans (hh.trans (h e' he')))
  refine ⟨mass_image (fun _ he _ he' h' => hi he he' (congrArg cfg h')), ?_⟩
  intro x hx z hz h'x
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  obtain ⟨e', he', rfl⟩ := mem_image.mp hz
  exact congrArg f (hi he he' h'x)

namespace Link

variable [Fintype Ω] {u : Finset X}
    {r d : Link X Ω} {c : I → Link X Ω}

/-- Sort the matched edges by their actual decrease and keep a largest bin. -/
theorem match_bin [Fintype I] [Nonempty I] (d : Link X Ω) (u : Finset X)
    (bin : Edge X Ω → I) {a : ℝ} (ha : a ≤ 1) :
    (∃ i ⊆ u, mass u ≤ 2 * mass i ∧ mass (d.reach i u) ≤ a * mass i) ∨
    ∃ j, ∃ t ⊆ d.edges u,
      Set.InjOn (@Edge.left X Ω) ↑t ∧ Set.InjOn (@Edge.out X Ω) ↑t ∧
      (∀ e ∈ t, bin e = j) ∧ a * mass u ≤ 2 * (mass (univ : Finset I) * mass t) := by
  rcases match_or_restrict d u ha with h | ⟨s, hs, hl, ho, hu⟩
  · exact Or.inl h
  obtain ⟨j, hj⟩ := exists_large_fiber s bin
  let t := s.filter (fun e => bin e = j)
  have ht : t ⊆ s := filter_subset _ _
  exact Or.inr ⟨j, t, ht.trans hs, hl.mono ht, ho.mono ht,
    fun _ he => (mem_filter.mp he).2, hu.trans (mul_le_mul_of_nonneg_left hj zero_le_two)⟩

/-- Apply a second operation to assigned states. The two witnesses of the
composed change are taken from different matched edges. -/
theorem outputs_compose {t : Finset (Edge X Ω)}
    (f : Edge X Ω → X) (bin : Edge X Ω → I) (j : I)
    (ht : t ⊆ d.edges u) (hbin : ∀ e ∈ t, bin e = j)
    (hlink : ∀ e ∈ d.edges u, ∀ e' ∈ d.edges u, ∀ y, c (bin e') (f e) (f e') y →
      r e.left e'.right y) :
    (c j).outputs (t.image f) ⊆ r.outputs u := by
  intro y hy
  obtain ⟨x, hx, z, hz, h⟩ := mem_outputs.mp hy
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  obtain ⟨e', he', rfl⟩ := mem_image.mp hz
  rw [← hbin e' he'] at h
  exact mem_outputs.mpr ⟨_, (mem_edges.mp (ht he)).1, _, (mem_edges.mp (ht he')).2.1,
    hlink _ (ht he) _ (ht he') y h⟩

/-- Either the later relation on a restricted family, or a bin of matched
states in an earlier relation, has the required two quantitative bounds. -/
theorem choose_split [Fintype I] [Nonempty I] (f : Edge X Ω → X) (bin : Edge X Ω → I)
    (cfg : X → Ω) (hc : mass (univ : Finset I) ≤ 16)
    {R : ℝ} (hr : 0 ≤ R) (hr' : R ≤ 1)
    (hsmall : 128 * mass (r.outputs u) ≤ R^2 * mass u)
    (hcfg : ∀ e ∈ d.edges u, cfg (f e) = e.out)
    (hlink : ∀ e ∈ d.edges u, ∀ e' ∈ d.edges u, ∀ y, c (bin e') (f e) (f e') y →
      r e.left e'.right y) :
    (∃ i ⊆ u, R * mass u ≤ 64 * mass i ∧ 2 * mass (d.outputs i) ≤ R * mass i) ∨
    ∃ j : I, ∃ t ⊆ d.edges u, Set.InjOn (@Edge.left X Ω) ↑t ∧
      (∀ e ∈ t, bin e = j) ∧ Set.InjOn cfg ↑(t.image f) ∧
      R * mass u ≤ 64 * mass (t.image f) ∧
      2 * mass ((c j).outputs (t.image f)) ≤ R * mass (t.image f) := by
  rcases match_bin d u bin (a := R / 2) (by linarith only [hr']) with
    ⟨i, hi, hiu, hmass⟩ | ⟨j, t, ht, hl, ho, hbin, hu⟩
  · have hle := mass_mono (outputs_sub_reach (r := d) hi)
    refine Or.inl ⟨i, hi, ?_, ?_⟩
    · linarith only [hiu, mul_le_mul_of_nonneg_right hr' (mass_nonneg u), mass_nonneg i]
    · linarith only [hle, hmass]
  · obtain ⟨hmt, hinj⟩ := assignment f cfg (fun e he => hcfg e (ht he)) ho
    have hkeep : R * mass u ≤ 64 * mass (t.image f) := by
      rw [hmt]
      linarith only [hu, mul_le_mul_of_nonneg_right hc (mass_nonneg t)]
    refine Or.inr ⟨j, t, ht, hl, hbin, hinj, hkeep, ?_⟩
    have him := mass_mono (outputs_compose f bin j ht hbin hlink)
    linarith only [him, hsmall, mul_le_mul_of_nonneg_left hkeep hr]

end Link

end Passage
