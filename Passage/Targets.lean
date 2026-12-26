module

public import Passage.Prices
public import Passage.Region

@[expose] public section

/-!
# Prescribing a time decrease on an unpriced relation

The remaining number of halvings is just a natural upper bound.
It is reset to zero as soon as the target is in the base range.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

/-- A block with a relation before prescribing the decrease. -/
structure Block (X Ω L Ξ : Type*) where
  depth : ℕ
  accepts : X → Prop
  cuts : Set (Cut Ω L Ξ)
  raw : Link X Ω

namespace Block

variable {X Ω L Ξ : Type*}

/-- Descent by one spatial step, including all marks and cuts. -/
def Child (B C : Block X Ω L Ξ) : Prop :=
  C.depth = B.depth + 1 ∧ C.cuts ⊆ B.cuts ∧ ∀ x, B.accepts x → C.accepts x

/-- All admissible paths mark at least one of the specified locations on a cut. -/
def Covered (B : Block X Ω L Ξ) (o : View X Ω L) (N : ℝ) : Prop :=
  ∃ c ∈ B.cuts, ∃ t : Finset L, mass t ≤ N ∧
    (∀ l ∈ t, c.allowed l) ∧ ∀ x, B.accepts x → ∃ l ∈ t, o.sees x l

/-- Use the block at the given rank without any further restriction. -/
def region (B : Block X Ω L Ξ) (r : ℕ) : Region X Ω L Ξ :=
  ⟨B.depth, r, B.accepts, B.cuts, B.raw⟩

theorem Child.region {B C : Block X Ω L Ξ} (h : B.Child C) {r s : ℕ} (hs : s ≤ r) :
    (B.region r).Child (C.region s) :=
  ⟨h.1, hs, h.2⟩

end Block

/-- Parameters for the bands. The field cap bounds every requested target. -/
structure Prices where
  base : ℝ
  scale : ℝ
  margin : ℝ
  cap : ℝ
  hbase : 0 < base
  hscale : 0 < scale
  hmargin : 0 ≤ margin

namespace Prices

variable {X Ω L Ξ : Type*} {B C : Block X Ω L Ξ} {p : Prices} {b s : ℝ} {r i : ℕ}

/-- Largest allowed drop, used when combining two chains. -/
def top (p : Prices) : ℝ := p.cap + width p.scale p.cap

/-- Valid target with a budget of at most r reductions. -/
def Valid (p : Prices) (b : ℝ) (r : ℕ) : Prop :=
  p.base / 16 ^ 6 ≤ b ∧ b ≤ p.cap ∧ b ≤ 2 ^ r * p.base

/-- Below the base, the rank is zero regardless of the remaining budget. -/
def rank (p : Prices) (b : ℝ) (r : ℕ) : ℕ := if b ≤ p.base then 0 else r

theorem rank_le (p : Prices) (b : ℝ) (r : ℕ) : p.rank b r ≤ r := by
  unfold rank
  split <;> omega

theorem Valid.zero (h : p.Valid b r) (hz : p.rank b r = 0) : b ≤ p.base := by
  by_contra! hb
  have he : r = 0 := by simpa only [rank, ite_eq_right hb.not_ge] using hz
  apply hb.not_ge
  simpa only [he, pow_zero, one_mul] using h.2.2

theorem Valid.pos (h : p.Valid b r) : 0 < b :=
  lt_of_lt_of_le (div_pos p.hbase (by norm_num)) h.1

theorem above_base (h : 0 < p.rank b r) : p.base < b := by
  by_contra! hb
  simp [rank, hb] at h

theorem reduce_rank (h : 0 < p.rank b r) (z : ℝ) : p.rank z (r - 1) < p.rank b r := by
  have he : p.rank b r = r := ite_eq_right (not_le.mpr (above_base h))
  rw [he] at h ⊢
  exact lt_of_le_of_lt (p.rank_le _ _) (by omega)

theorem Valid.smaller (h : p.Valid b r) (hr : 0 < p.rank b r)
    {z : ℝ} (hz : p.base / 16 ^ 6 ≤ z) (hhalf : z ≤ b / 2) : p.Valid z (r - 1) := by
  have hr' := hr.trans_le (p.rank_le _ _)
  have he : 2 ^ r * p.base = 2 * (2 ^ (r - 1) * p.base) := by
    conv =>
      lhs
      arg 1
      rw [show r = r - 1 + 1 by omega, pow_succ]
    ring
  have hb := h.pos
  refine ⟨hz, by linarith only [h.2.1, hhalf, hb], ?_⟩
  linarith only [h.2.2, he, hhalf]

theorem Valid.half (h : p.Valid b r) (hr : 0 < p.rank b r) : p.Valid (b / 2) (r - 1) := by
  apply h.smaller hr _ le_rfl
  linarith only [p.hbase, above_base hr]

theorem Valid.remainder (h : p.Valid b r) (hr : 0 < p.rank b r) (j : Fin 16) :
    p.Valid (residual p.base p.scale b j) (r - 1) := by
  obtain ⟨hl, hu⟩ := residual_bounds p.hbase.le (above_base hr).le p.hscale.le j
  exact h.smaller hr hl hu

theorem Valid.drop_le (h : p.Valid b r) (hs : band p.scale p.margin i b s) : s ≤ p.top := by
  have hw : width p.scale b ≤ width p.scale p.cap :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.pos.le h.2.1 (by norm_num)) p.hscale.le
  exact hs.2.trans ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) p.hmargin)).trans
    (add_le_add h.2.1 hw))

/-- An output is required to have the prescribed drop relative to its right witness. -/
def ask (p : Prices) (cfg : X → Ω) (T : Ω → ℝ) (B : Block X Ω L Ξ)
    (b : ℝ) (r : ℕ) : Region X Ω L Ξ where
  depth := B.depth
  rank := p.rank b r
  accepts := B.accepts
  cuts := B.cuts
  change x z y := B.raw x z y ∧ band p.scale p.margin B.depth b (T (cfg z) - T y)

/-- All the regions that can occur during a computation in this family. -/
def regions (p : Prices) (cfg : X → Ω) (T : Ω → ℝ) (F : Set (Block X Ω L Ξ)) :
    Set (Region X Ω L Ξ) :=
  {a | ∃ B ∈ F, ∃ b r, p.Valid b r ∧ a = p.ask cfg T B b r}

theorem child (p : Prices) (cfg : X → Ω) (T : Ω → ℝ)
    (h : B.Child C) {b' : ℝ} {r' : ℕ} (hr : p.rank b' r' ≤ p.rank b r) :
    (p.ask cfg T B b r).Child (p.ask cfg T C b' r') :=
  ⟨h.1, hr, h.2⟩

theorem relax (p : Prices) (h : band p.scale p.margin (i + 1) b s) :
    band p.scale p.margin i b s :=
  band_of_close h (by rw [sub_self, abs_zero]; exact p.hmargin)

end Prices

end Passage
