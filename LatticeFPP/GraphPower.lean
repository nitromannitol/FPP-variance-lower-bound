module

public import LatticeFPP.Scale

@[expose] public section

/-!
# A small-interval theorem for graphs of polynomial size

In these statements every unordered pair is assigned an independent
uniform digit. The graph and all positive offsets are arbitrary subject
to the displayed hypotheses. No regularity of a selected path is assumed.
-/

open Passage Finset Filter
open scoped Classical

noncomputable section

namespace LatticeFPP

def factor (d Q : ℕ) : ℝ := (32 * Q + 66) / cutoff (d+1)

theorem factor_pos (d Q : ℕ) : 0 < factor d Q :=
  div_pos (by positivity) (cutoff_pos _)

variable {V : Type*} [Fintype V] {n Q D d t : ℕ}

theorem normalize_event {x v r : ℝ} (hq : 0 < Q) :
    |x / Q - v| ≤ r ↔ |x - (Q:ℝ)*v| ≤ (Q:ℝ)*r := by
  have hp : (0:ℝ) < Q := by positivity
  rw [show x / Q - v = (x - (Q:ℝ)*v) / Q by field_simp, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm r]

/-- Power bound on normalized passage times for the network. -/
theorem Network.power_at (N : Network V) [NeZero Q]
    (hd : 1 ≤ d) (hn : resolution n (d+1) t) (ht : Enough d t)
    (hvert : Fintype.card V ≤ (5*n)^d)
    (hdeg : 0 < D) (hD : ∀ w, N.graph.degree w ≤ D)
    (hQ : (4*D)^2 ≤ Q)
    (hlen : ∀ p : N.graph.Walk N.src N.dst, n ≤ p.length) (v : ℝ) :
    (n : ℝ) ^ exponent (d+1) * mass ((univ : Finset (Cfg V Q)).filter
      fun x => |N.time x / Q - v| ≤ (n : ℝ) ^ exponent (d+1)) ≤
      factor d Q * mass (univ : Finset (Cfg V Q)) := by
  let r := (n : ℝ) ^ exponent (d+1)
  have hd' : 2 ≤ d+1 := by omega
  have hr : 1 ≤ r := (hn.radius hd').1
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have hsq : r ^ 2 ≤ 2 * 2 ^ t := (hn.radius hd').2.2
  have hcard := ht.card hn hvert
  let Ω := (univ : Finset (Cfg V Q))
  let E := Ω.filter (fun x => |N.time x / Q - v| ≤ r)
  have hE : E = Ω.filter (fun x => |N.time x - (Q:ℝ) * v| ≤ (Q:ℝ) * r) := by
    apply filter_congr
    exact fun _ _ => normalize_event (NeZero.pos Q)
  have hcount : 2 ^ t * (cutoff (d+1) * mass E) ≤ (16 * ((Q:ℝ)*r) + 33) * mass Ω := by
    rw [hE]
    exact N.finite_interval hd' ht.pos (by positivity : 0 < 2 ^ t) ht.scale hcard
      hdeg hD hQ (ht.exception hcard) (fun p => (required_length hn).trans (hlen p))
      _ (by positivity)
  have hN := mass_nonneg Ω
  have hrN := mul_le_mul_of_nonneg_right hr hN
  have hc := cutoff_pos (d+1)
  have hmul := mul_le_mul_of_nonneg_right hsq (mul_nonneg hc.le (mass_nonneg E))
  change r * mass E ≤ factor d Q * mass Ω
  apply le_of_mul_le_mul_left _ (mul_pos (zero_lt_one.trans_le hr) hc)
  rw [factor, show r * cutoff (d+1) * ((32 * (Q:ℝ) + 66) / cutoff (d+1) * mass Ω) =
    r * (32 * Q + 66) * mass Ω by field_simp]
  linarith only [hcount, hmul, hrN]

/-- The threshold length depends only on d. In particular the estimate
is uniform over all positive offsets on the edges. -/
theorem graph_power (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
    ∀ (V : Type*) [Fintype V] (N : Network V) (D Q : ℕ) [NeZero Q],
      Fintype.card V ≤ (5*n)^d → 0 < D → (∀ w, N.graph.degree w ≤ D) →
      (4*D)^2 ≤ Q → (∀ p : N.graph.Walk N.src N.dst, n ≤ p.length) → ∀ v : ℝ,
      (n : ℝ) ^ exponent (d+1) * mass ((univ : Finset (Cfg V Q)).filter
        fun x => |N.time x / Q - v| ≤ (n : ℝ) ^ exponent (d+1)) ≤
        factor d Q * mass (univ : Finset (Cfg V Q)) := by
  filter_upwards [large_length hd] with n hn
  obtain ⟨t, ht, hs⟩ := hn
  intro V _ N D Q _ hv hdeg hD hQ hlen v
  exact N.power_at hd ht hs hv hdeg hD hQ hlen v

end LatticeFPP
