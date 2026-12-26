module

public import LatticeFPP.Branches
public import Passage.Dyadic
public import Passage.Power

@[expose] public section

/-!
# From local changes to an interval bound

Use the same growth calculation as for grouped changes in the continuum
argument. Here the time decreases by an integer and the first step has
a direct uniform count.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP

structure Scheme {Ω Ξ Y : Type*} [Fintype Ω] (f : Frame Ω Ξ Y)
    (F : Set (Request Ω)) (J : ℕ) : Prop where
  cut : ∀ b ∈ F, b.cuts.Nonempty
  unit : ∀ b ∈ F, b.rank = 0 → ∀ u : Finset Ω, (∀ x ∈ u, b.accepts x) →
    mass u ≤ 2 * mass (b.out u)
  ordinary : ∀ b ∈ F, b.depth < J →
    ∃ A ∈ F, ∃ C ∈ F, ∃ D ∈ F, b.Child A ∧ b.Child C ∧ b.Child D ∧
      b.Includes A ∧ b.Includes C ∧ b.Includes D ∧ A.Copies f C ∧ D.Preserves f C
  reduce : ∀ b ∈ F, b.depth < J → 0 < b.rank →
    ∃ C ∈ F, ∃ D ∈ F, b.Child C ∧ b.Child D ∧ C.rank < b.rank ∧ D.rank < b.rank ∧
      D.Preserves f C ∧ (∀ x y, b.accepts x → D.move x y → C.accepts y) ∧
      ∀ x y z, D.move x y → C.move y z → b.move x z

namespace Scheme

variable {Ω Ξ Y : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Y]
    {f : Frame Ω Ξ Y} {F : Set (Request Ω)} {b : Request Ω} {u : Finset Ω}
    {d t : ℕ}

/-- For the power estimate the slack is a fixed dimension-dependent constant. -/
def slack (d : ℕ) := 256 / cutoff d

theorem image (H : Scheme f F (80 * d * t)) (hd : 2 ≤ d) (ht : 1 ≤ t)
    (hscale : slack d ^ (10 * d) ≤ 2 ^ t)
    (hcap : mass (univ : Finset Y) ≤ locationCount d t * mass (univ : Finset Ω))
    (hb : b ∈ F) (hz : b.depth = 0) (hrank : b.rank ≤ t)
    (hacc : ∀ x ∈ u, b.accepts x)
    (hsize : mass (univ : Finset Ω) ≤ 2 ^ t * mass u) :
    cutoff d * mass u < 2 * mass (b.out u) := by
  have hrec := Request.record hb hacc (f.start _ _) zero_lt_one
  have hN : 0 < mass (univ : Finset Ω) := mass_pos.mpr univ_nonempty
  have hu : 0 < mass u := pos_of_mul_pos_right (hN.trans_le hsize) (by positivity)
  have hr := cutoff_pos d
  have hr' := cutoff_le d
  have hboost : 100 * cutoff d * boost 1 d ≤ 1 := by
    linarith only [cutoff_charge d]
  refine descent (Request.records f F) (cap := mass (univ : Finset Y))
    (K := 1) (D := d) (J := 80 * d * t) (R := cutoff d) (umin := 0) (S := slack d)
    hrec hz rfl hu hr hr' le_rfl ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [mul_zero, zero_mul]
    exact hu.le
  · have hfee := zero_le_one.trans (fee_one_le 1 d hr hr')
    have hs := (slack_base hr hr').trans_eq (show 256 / cutoff d = slack d by rfl)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcap
        (pow_nonneg (zero_le_one.trans hs) _)) (pow_nonneg hfee _))
      (final_budget hd ht hrank hN hsize hscale)
  · rintro _ ⟨a, ha, v, m, -, hbound, hm, rfl⟩
    exact ⟨hbound.total hm (H.cut a ha), mass_nonneg _⟩
  · rintro _ ⟨a, ha, v, m, hv, -, -, rfl⟩ hzero _
    have h1 := H.unit a ha hzero v hv
    have h2 : 8 ≤ slack d := by
      rw [slack, le_div_iff₀ hr]
      linarith only [hr']
    change 4 * mass v ≤ slack d * mass (a.out v)
    linarith only [h1, mul_le_mul_of_nonneg_right h2 (mass_nonneg (a.out v))]
  · rintro _ ⟨a, ha, v, m, hv, hbound, -, rfl⟩ hdepth hm hv' _ s hs hs'
    obtain ⟨A, hA, C, hC, D, hD, hl, hc, he, ia, ic, ie, copy, keep⟩ :=
      H.ordinary a ha hdepth
    exact Request.branches hd hr hboost hm hv' hs hs' hv hbound
      hA hC hD hl hc he ia ic ie copy keep
  · rintro _ ⟨a, ha, v, m, hv, hbound, -, rfl⟩ hdepth hm _ _ hk hsmall
    obtain ⟨C, hC, D, hD, hc, he, hl, hk', keep, hnew, hcom⟩ :=
      H.reduce a ha hdepth hk
    exact Request.split hr hr' hm hsmall hv hbound hC hD hc he hl hk' keep hnew hcom

/-- An estimate for every interval of radius a and for real-valued times
admitting an integer decrease h for each request h at the root. -/
theorem interval (H : Scheme f F (80 * d * t)) (hd : 2 ≤ d) (ht : 1 ≤ t)
    (hscale : slack d ^ (10 * d) ≤ 2 ^ t)
    (hcap : mass (univ : Finset Y) ≤ locationCount d t * mass (univ : Finset Ω))
    (T : Ω → ℝ) (good : Finset Ω) (root : ℕ → Request Ω)
    (hroot : ∀ h, 1 ≤ h → h ≤ 2 ^ t →
      root h ∈ F ∧ (root h).depth = 0 ∧ (root h).rank ≤ t ∧
      (∀ x ∈ good, (root h).accepts x) ∧
      ∀ x y, (root h).move x y → T y = T x - h)
    (v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2 ^ t * (cutoff d * mass (good.filter fun x => |T x - v| ≤ a)) ≤
      16 * (a + 1 + 1) * mass (univ : Finset Ω) := by
  let U := good.filter fun x => |T x - v| ≤ a
  by_cases hbig : mass (univ : Finset Ω) ≤ 2 ^ t * mass U
  · have hindex : ∀ p : ℝ, 2 ^ t / 2 ≤ p → p ≤ 2 ^ t →
        1 ≤ ⌈p⌉₊ ∧ ⌈p⌉₊ ≤ 2 ^ t := by
      intro p hp hp'
      refine ⟨Nat.ceil_pos.mpr ((by positivity : (0 : ℝ) < 2 ^ t / 2).trans_le hp), ?_⟩
      exact Nat.ceil_le.mpr (by push_cast; exact hp')
    refine interval_packing T (fun p => (root ⌈p⌉₊).out U) ha zero_le_one (by positivity)
      (mul_nonneg (cutoff_pos _).le (mass_nonneg _)) ?_ ?_ (v := v)
    · intro p hp hp'
      obtain ⟨hl, hh⟩ := hindex p hp hp'
      obtain ⟨hb, hz, hr, ha', -⟩ := hroot _ hl hh
      exact (H.image hd ht hscale hcap hb hz hr
        (fun x hx => ha' x (mem_filter.mp hx).1) hbig).le
    · intro p hp hp' y hy
      obtain ⟨hl, hh⟩ := hindex p hp hp'
      obtain ⟨x, hx, hxy⟩ := Request.mem_out.mp hy
      rw [(hroot _ hl hh).2.2.2.2 x y hxy]
      obtain ⟨hx1, hx2⟩ := abs_le.mp (mem_filter.mp hx).2
      have hp0 := (by positivity : (0 : ℝ) ≤ 2 ^ t / 2).trans hp
      constructor <;> linarith only [hx1, hx2, Nat.le_ceil p, Nat.ceil_lt_add_one hp0]
  · calc
      _ ≤ 2 ^ t * mass U := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (mass_nonneg _) (cutoff_le _)) (by positivity)
      _ ≤ mass (univ : Finset Ω) := (lt_of_not_ge hbig).le
      _ ≤ _ := le_mul_of_one_le_left (mass_nonneg _) (by linarith only [ha])

end Scheme

end LatticeFPP
