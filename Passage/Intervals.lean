module

public import Passage.Grouped

@[expose] public section

/-!
# Counting disjoint intervals of output times

We keep the original half-width in the spacing, as well as the width
of the drop band. The estimate is uniform in the centre and half-width.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω P L Ξ Υ : Type*} [Fintype Ω]

/-- Distinct sets of configurations are obtained by pricing changes at
spacings large enough to separate their full output time intervals. -/
theorem interval_packing (T : Ω → ℝ) (outputs : ℝ → Finset Ω)
    {a W B v M : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ W) (hb : 0 < B) (hm : 0 ≤ M)
    (hcount : ∀ b, B / 2 ≤ b → b ≤ B → M ≤ 2 * mass (outputs b))
    (htime : ∀ b, B / 2 ≤ b → b ≤ B → ∀ y ∈ outputs b,
      v - a - b - W ≤ T y ∧ T y ≤ v + a - b) :
    B * M ≤ 16 * (a + W + 1) * mass (univ : Finset Ω) := by
  let δ := 4 * (a + W + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  let k := ⌊B / (2 * δ)⌋₊
  let I := range (k + 1)
  let p := fun i : ℕ => B / 2 + i * δ
  let Y := fun i => outputs (p i)
  have hrange : ∀ i ∈ I, B / 2 ≤ p i ∧ p i ≤ B := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have he : (i : ℝ) ≤ B / (2 * δ) :=
      (Nat.cast_le.mpr hi').trans (Nat.floor_le (by positivity))
    have he' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp he
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    unfold p
    linarith only [he']
  have hex : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ y ∈ Y i, y ∉ Y j := by
    intro i hi j hj hij y hiy hjy
    obtain ⟨hl, -⟩ := htime (p i) (hrange i hi).1 (hrange i hi).2 y hiy
    obtain ⟨-, hu⟩ := htime (p j) (hrange j hj).1 (hrange j hj).2 y hjy
    have hji : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hgap := mul_le_mul_of_nonneg_right hji hδ.le
    have hspace : 2 * a + W < δ := by
      unfold δ
      linarith only [ha, hw]
    unfold p at hl hu
    linarith only [hl, hu, hgap, hspace]
  have hdisj : (↑I : Set ℕ).PairwiseDisjoint Y := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro y hiy hjy
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hex i hi j hj hlt y hiy hjy
    · exact hex j hj i hi hgt y hjy hiy
  have hsum : mass I * M ≤ 2 * mass (univ : Finset Ω) := by
    rw [← sum_mass_const]
    refine le_trans (sum_le_sum (fun i hi => hcount _ (hrange i hi).1 (hrange i hi).2)) ?_
    rw [← mul_sum]
    have hmass : ∑ i ∈ I, mass (Y i) = mass (I.biUnion Y) := by
      simp only [mass, card_biUnion hdisj, Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (hmass.le.trans (mass_mono (subset_univ _))) (by norm_num)
  have hcard : B ≤ 2 * δ * mass I := by
    rw [mass, card_range, Nat.cast_add, Nat.cast_one, mul_comm]
    exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp
      (Nat.lt_floor_add_one _)).le
  calc
    _ ≤ 2 * δ * mass I * M := mul_le_mul_of_nonneg_right hcard hm
    _ = 2 * δ * (mass I * M) := mul_assoc _ _ _
    _ ≤ 2 * δ * (2 * mass (univ : Finset Ω)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by unfold δ; ring

omit [Fintype Ω] in
/-- One designated mark for each member of a finite event. -/
theorem select_marks (cfg : X → Ω) (s : Finset Ω) (accepts : X → Prop)
    (h : ∀ y ∈ s, ∃ x, cfg x = y ∧ accepts x) :
    ∃ u : Finset X, Set.InjOn cfg ↑u ∧ (∀ x ∈ u, accepts x ∧ cfg x ∈ s) ∧ mass u = mass s := by
  let f : ↥s → X := fun y => Classical.choose (h y y.property)
  have hf : ∀ y, cfg (f y) = y.val ∧ accepts (f y) :=
    fun y => Classical.choose_spec (h y y.property)
  have hinj : Function.Injective f := by
    intro y z heq
    exact Subtype.ext (((hf y).1.symm.trans (congrArg cfg heq)).trans (hf z).1)
  refine ⟨s.attach.image f, ?_, ?_, ?_⟩
  · intro x hx x' hx' hc
    obtain ⟨y, -, rfl⟩ := mem_image.mp hx
    obtain ⟨z, -, rfl⟩ := mem_image.mp hx'
    rw [(hf y).1, (hf z).1] at hc
    exact congrArg f (Subtype.ext hc)
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_image.mp hx
    refine ⟨(hf y).2, ?_⟩
    rw [(hf y).1]
    exact y.property
  · rw [mass_image hinj.injOn, mass, card_attach, mass]

namespace GroupData

variable [Fintype Ξ] [Nonempty Ω] {G : ℕ} {B : Block X Ω L Ξ}

/-- Uniform anti-concentration in a finite product, restricted to inputs
admitting the required root mark. No lower bound on the starting event. -/
theorem interval_bound (Υ : Type*) (g : GroupData X Ω P L G)
    (F : Set (Block X Ω L Ξ)) {d t : ℕ} {β S : ℝ}
    (hd : 2 ≤ d) (ht : 1 ≤ t) (hS : 256 / cutoff d ≤ S) (hβ : 4 ≤ S * β)
    (hscale : S ^ (10 * d) ≤ 2 ^ t)
    (hcover : ∀ B ∈ F, B.Covered g.view (locationCount d t))
    (hstep : ∀ B ∈ F, B.depth < 80 * d * t →
      ∃ A ∈ F, ∃ C ∈ F, ∃ D ∈ F, Nonempty (g.Step B A C D Υ))
    (hbase : ∀ B ∈ F, ∀ b r, g.price.Valid b r → b ≤ g.price.base →
      ∀ u, (g.ask B b r).Admissible g.view u →
        minCount d t (mass (univ : Finset Ω)) ≤ mass u →
          β * mass u ≤ mass ((g.ask B b r).change.outputs u))
    (hB : B ∈ F) (hz : B.depth = 0)
    (hlo : 1 ≤ g.price.base) (hhi : g.price.base ≤ 2 ^ t) (hcap : 2 ^ t ≤ g.price.cap)
    (good : Finset Ω) (hgood : ∀ y ∈ good, ∃ x, g.cfg x = y ∧ B.accepts x)
    (v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2 ^ t * (cutoff d * mass (good.filter fun y => |g.T y - v| ≤ a)) ≤
      16 * (a + width g.price.scale (2 ^ t) + 1) * mass (univ : Finset Ω) := by
  let s := good.filter fun y => |g.T y - v| ≤ a
  obtain ⟨u, hinj, hu, heq⟩ := select_marks g.cfg s B.accepts
    (fun y hy => hgood y (mem_filter.mp hy).1)
  have hw : 0 ≤ width g.price.scale (2 ^ t) :=
    mul_nonneg g.price.hscale.le (Real.rpow_nonneg (by positivity) _)
  rw [← heq]
  by_cases hsize : mass (univ : Finset Ω) ≤ 2 ^ t * mass u
  · let Y := fun b => (g.ask B b t).change.outputs u
    refine interval_packing g.T Y ha hw (by positivity)
      (mul_nonneg (cutoff_pos _).le (mass_nonneg _)) ?_ ?_ (v := v)
    · intro b hl hh
      have hb : g.price.Valid b t := by
        refine ⟨?_, hh.trans hcap, hh.trans (le_mul_of_one_le_right (by positivity) hlo)⟩
        linarith only [hlo, hhi, hl]
      exact (grouped_image Υ g F hd ht hS hβ hscale hcover hstep hbase hB hz
        hb le_rfl ⟨hinj, fun x hx => (hu x hx).1⟩ hsize).le
    · intro b hl hh y hy
      obtain ⟨x, hx, z, hz', hraw, hband⟩ := Link.mem_outputs.mp hy
      have htime := abs_le.mp (mem_filter.mp (hu z hz').2).2
      have hwidth : width g.price.scale b ≤ width g.price.scale (2 ^ t) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          ((by positivity : (0 : ℝ) ≤ 2 ^ t / 2).trans hl) hh (by norm_num)) g.price.hscale.le
      unfold band at hband
      rw [hz, Nat.cast_zero, zero_mul] at hband
      constructor <;> linarith only [hband.1, hband.2, htime.1, htime.2, hwidth]
  · calc
      _ ≤ 2 ^ t * mass u := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (mass_nonneg _) (cutoff_le _)) (by positivity)
      _ ≤ mass (univ : Finset Ω) := (lt_of_not_ge hsize).le
      _ ≤ _ := le_mul_of_one_le_left (mass_nonneg _) (by linarith only [ha, hw])

end GroupData

end Passage
