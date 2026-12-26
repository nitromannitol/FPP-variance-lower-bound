module

public import Passage.SimpleBudget
public import Passage.BasePrice
public import Passage.Intervals

@[expose] public section

/-!
# Local operations imply an interval estimate

The assumptions are collected here. They concern single paths or changes,
the spatial hierarchy, the number of locations and the available fillings.
No mass comparison for an event of marked inputs is assumed.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

/-- The two kinds of changes, a set of configurations admitting root marks,
and the conversion of a simple change to a single group. The types allow
infinitely many possible paths and markings. -/
structure Operations (X Ω P L Ξ Υ : Type*) [Fintype Ω]
    (d t m : ℕ) (ht : 2 ≤ t) (C : ℝ) (hC : 0 ≤ C) (c : Insertion) where
  g : GroupData X Ω P L (t ^ 2)
  price : g.price = pricesAt t ht C hC
  blocks : Set (Block X Ω L Ξ)
  depth : ∀ B ∈ blocks, B.depth ≤ 80 * d * t
  cover : ∀ B ∈ blocks, B.Covered g.view (locationCount d t)
  children : ∀ B ∈ blocks, B.depth < 80 * d * t →
    ∃ A ∈ blocks, ∃ M ∈ blocks, ∃ D ∈ blocks, Nonempty (g.Step B A M D Υ)
  root : Block X Ω L Ξ
  mem : root ∈ blocks
  zero : root.depth = 0
  good : Finset Ω
  mark : ∀ y ∈ good, ∃ x, g.cfg x = y ∧ root.accepts x
  firstHit : X → L → Prop
  simple : Simple.Scheme ⟨g.cfg, firstHit⟩ c Ξ Υ (locationCount d t) (d * t)
  oneGroup : ∀ B ∈ blocks, ∃ Z ∈ simple.F (m * t ^ 6), Z.depth = 0 ∧
    (∀ x, B.accepts x → Z.accepts x) ∧
    ∀ x, B.accepts x → ∀ z, B.accepts z → ∀ y, Z.raw x z y →
      B.raw x z y ∧ 2 * (t : ℝ) ^ 6 ≤ g.drop z y ∧ g.drop z y ≤ C * (t : ℝ) ^ 6

/-- Law-dependent overheads, and elementary size restrictions on t. -/
structure ScaleBounds (d t m K : ℕ) (R S : ℝ) : Prop where
  deep : 80 * d ≤ t
  large : (t : ℝ) ^ 6 ≤ 2 ^ t
  preliminary : (256 / R) ^ degree K (amp d) * fee K (amp d) R ^ Nat.clog 2 (m * t ^ 6) ≤ 2 ^ t
  slack : 256 / cutoff d ≤ S
  base : 4 ≤ S * (R / 2)
  grouped : S ^ (10 * d) ≤ 2 ^ t

namespace Operations

variable {X Ω P L Ξ Υ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Ξ]
  {d t m : ℕ} {ht : 2 ≤ t} {C : ℝ} {hC : 0 ≤ C} {c : Insertion}
  {R S : ℝ} (O : Operations X Ω P L Ξ Υ d t m ht C hC c)

/-- Derivation of the small-price estimate for grouped changes. -/
theorem floor_estimate (hd : 2 ≤ d) (hc : SimpleConstants c d R)
    (hsize : ScaleBounds d t m c.K R S)
    (B : Block X Ω L Ξ) (hB : B ∈ O.blocks) (b : ℝ) (r : ℕ)
    (hb : O.g.price.Valid b r) (hb' : b ≤ O.g.price.base) (u : Finset X)
    (hu : (O.g.ask B b r).Admissible O.g.view u)
    (hmin : minCount d t (mass (univ : Finset Ω)) ≤ mass u) :
    R / 2 * mass u ≤ mass ((O.g.ask B b r).change.outputs u) := by
  obtain ⟨Z, hZ, hzero, hacc, hgroup⟩ := O.oneGroup B hB
  have hsub : Z.raw.outputs u ⊆ (O.g.ask B b r).change.outputs u := by
    intro y hy
    obtain ⟨x, hx, z, hz, hraw⟩ := Link.mem_outputs.mp hy
    obtain ⟨hchg, hl, hh⟩ := hgroup x (hu.2 _ hx) z (hu.2 _ hz) y hraw
    refine Link.mem_outputs.mpr ⟨x, hx, z, hz, hchg, ?_⟩
    change band O.g.price.scale O.g.price.margin B.depth b (O.g.drop z y)
    rw [O.price] at hb hb' ⊢
    exact pricesAt_low hsize.deep (O.depth B hB) hb hb' hl hh
  refine le_trans ?_ (mass_mono hsub)
  exact O.simple.comparison hd (by omega) hc hsize.preliminary hZ hzero hu.1
    (fun x hx => hacc _ (hu.2 _ hx)) hmin

/-- Quantitative anti-concentration for a finite configuration space
with the individual operations listed above. -/
theorem interval (hd : 2 ≤ d) (hc : SimpleConstants c d R)
    (hsize : ScaleBounds d t m c.K R S) (v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2 ^ t * (cutoff d * mass (O.good.filter fun y => |O.g.T y - v| ≤ a)) ≤
      16 * (a + width (16 * (2 + C) * (t : ℝ) ^ 5) (2 ^ t) + 1) *
        mass (univ : Finset Ω) := by
  have hbottom : 1 ≤ O.g.price.base := by
    rw [O.price]
    exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ t) : (1 : ℝ) ≤ t)
  have htop : O.g.price.base ≤ 2 ^ t := by rw [O.price]; exact hsize.large
  have hcap : 2 ^ t ≤ O.g.price.cap := by rw [O.price]; exact le_rfl
  have h := GroupData.interval_bound Υ O.g O.blocks hd (by omega) hsize.slack hsize.base
    hsize.grouped O.cover O.children (O.floor_estimate hd hc hsize) O.mem O.zero
    hbottom htop hcap O.good O.mark v ha
  rw [O.price] at h
  exact h

end Operations

end Passage
