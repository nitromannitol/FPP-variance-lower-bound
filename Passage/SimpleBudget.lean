module

public import Passage.Dyadic
public import Passage.Simple

@[expose] public section

/-!
# Exact budget for the preliminary estimate

Its constants may depend on the law. We use dt levels with amplification
parameter 600d. The polynomial threshold on the initial event is the same
one that propagates all the way down the grouped iteration.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

variable {X Ω L Ξ Υ : Type*} {d t h K : ℕ} {n u S R : ℝ}

/-- The exponent used to amplify the slack in the preliminary comparison. -/
def amp (d : ℕ) := 600 * d

theorem amp_ge (hd : 2 ≤ d) : 2 ≤ amp d := by unfold amp; omega

theorem simple_margin (hd : 2 ≤ d) :
    140 * d * (d - 1) + 1 + 1 + 2000 * d ^ 2 < 2400 * d ^ 2 := by
  have h := Nat.mul_le_mul_left (140 * d) (Nat.sub_le d 1)
  nlinarith only [hd, h]

/-- The overhead estimate below will hold eventually because h grows
polynomially in t. The total configuration count cancels exactly. -/
theorem simple_budget (hd : 2 ≤ d) (ht : 1 ≤ t) (hn : 0 < n)
    (hmin : minCount d t n ≤ u)
    (hover : S ^ degree K (amp d) * fee K (amp d) R ^ Nat.clog 2 h ≤ 2 ^ t) :
    locationCount d t * n * S ^ degree K (amp d) * fee K (amp d) R ^ Nat.clog 2 h <
      gain (amp d) ^ (d * t) * u := by
  have hpow : locationCount d t * 2 ^ t * 2 ^ (2000 * d ^ 2 * t) <
      gain (amp d) ^ (d * t) := by
    rw [locationCount, gain, amp, ← pow_add, ← pow_add, ← pow_mul]
    apply pow_lt_pow_right₀ (by norm_num)
    convert Nat.mul_lt_mul_of_pos_right (simple_margin hd) ht using 1 <;> ring
  have hle : n ≤ u * 2 ^ (2000 * d ^ 2 * t) := (div_le_iff₀ (by positivity)).mp hmin
  rw [mul_assoc (locationCount d t * n)]
  calc
    _ ≤ locationCount d t * n * 2 ^ t :=
      mul_le_mul_of_nonneg_left hover (by unfold locationCount; positivity)
    _ < _ := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ 2 ^ (2000 * d ^ 2 * t))
      have h' := mul_lt_mul_of_pos_right hpow hn
      have h'' := mul_le_mul_of_nonneg_left hle (pow_nonneg (gain_pos (amp d)).le (d * t))
      linarith only [h', h'']

/-- The hypotheses controlling the constants of the preliminary comparison. -/
structure SimpleConstants (c : Insertion) (d : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  le : R ≤ 1
  unit : R ≤ 1 / (c.K : ℝ)
  cost : 100 * R * (c.κ ^ 3 * boost c.K (amp d)) ≤ 1

/-- Define a positive cutoff once the law-dependent constants are fixed. -/
def simpleCutoff (K d : ℕ) (κ : ℝ) : ℝ :=
  1 / (1 + K + 100 * κ ^ 3 * boost K (amp d))

theorem simpleConstants (c : Insertion) (d : ℕ) :
    SimpleConstants c d (simpleCutoff c.K d c.κ) := by
  have hb := boost_pos c.K (amp d)
  have hκ := c.hκ
  have hk : 0 < (c.K : ℝ) := Nat.cast_pos.mpr c.hK
  have ha : 0 ≤ 100 * c.κ ^ 3 * boost c.K (amp d) := by positivity
  have hp : 0 < 1 + (c.K : ℝ) + 100 * c.κ ^ 3 * boost c.K (amp d) := by positivity
  unfold simpleCutoff
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [ha, hk]
  · exact one_div_le_one_div_of_le hk (by linarith only [ha])
  · rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith only [hk]

variable [Fintype Ω] [Fintype Ξ] [Nonempty Ω]

/-- A convenient form of the preliminary comparison for starting a grouped change. -/
theorem Simple.Scheme.comparison {o : View X Ω L} {c : Insertion} {B : Block X Ω L Ξ}
    (s : Simple.Scheme o c Ξ Υ (locationCount d t) (d * t))
    (hd : 2 ≤ d) (ht : 1 ≤ t) (hc : SimpleConstants c d R)
    (hover : (256 / R) ^ degree c.K (amp d) * fee c.K (amp d) R ^ Nat.clog 2 h ≤ 2 ^ t)
    (hB : B ∈ s.F h) (hz : B.depth = 0) {u : Finset X}
    (hu : Set.InjOn o.cfg ↑u) (hacc : ∀ x ∈ u, B.accepts x)
    (hmin : minCount d t (mass (univ : Finset Ω)) ≤ mass u) :
    R / 2 * mass u ≤ mass (B.raw.outputs u) := by
  have hn := mass_pos.mpr (univ_nonempty : (univ : Finset Ω).Nonempty)
  have hpos := lt_of_lt_of_le (by unfold minCount; positivity) hmin
  have h := s.image (amp_ge hd) hc.pos hc.le hc.unit hc.cost le_rfl hB hz hu hacc hpos
    (simple_budget hd ht hn hmin hover)
  linarith only [h]

end Passage
