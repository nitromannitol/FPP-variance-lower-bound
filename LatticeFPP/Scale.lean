module

public import LatticeFPP.Finite

@[expose] public section

/-!
# Geometric and counting scales for a graph of polynomial size

Use d+1 as the dimension parameter in the finite estimate. This allows
(5n)^d vertices and needs only n edges as a lower bound on the length
of a path between the two designated vertices.
-/

open Filter Passage
open scoped Classical

noncomputable section

namespace LatticeFPP

structure Enough (d t : ℕ) : Prop where
  pos : 1 ≤ t
  scale : Scheme.slack (d+1) ^ (10 * (d+1)) ≤ 2 ^ t
  degreeCost : (1 + 2 * (140 * (d+1) * d + 1)) * t ≤ 2 ^ t
  volume : (5 : ℝ)^d * 2^(140 * (d+1) * d) ≤ 2 ^ t

theorem enough_eventually (d : ℕ) : ∀ᶠ t in atTop, Enough d t := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  let k := 1 + 2 * (140 * (d+1) * d + 1)
  filter_upwards [eventually_ge_atTop 1,
    hp.eventually (eventually_ge_atTop (Scheme.slack (d+1) ^ (10 * (d+1)))),
    eventual_power 1 k (by norm_num : (1 : ℝ) < 2),
    hp.eventually (eventually_ge_atTop ((5 : ℝ)^d * 2^(140 * (d+1)*d)))] with t ht hs he hv
  refine ⟨ht, hs, ?_, hv⟩
  rw [pow_one] at he
  exact_mod_cast he

variable {n d t H : ℕ}

theorem large_length (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∃ t, resolution n (d+1) t ∧ Enough d t := by
  have h := eventually_resolution (show 2 ≤ d+1 by omega) (enough_eventually d)
  exact tendsto_natCast_atTop_atTop.eventually h

theorem Enough.card (ht : Enough d t) (hn : resolution n (d+1) t)
    (h : H ≤ (5*n)^d) : (H : ℝ) ≤ locationCount (d+1) t := by
  have h1 : (H : ℝ) ≤ (5 * (n : ℝ))^d := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn.2.le d)
    (by positivity : (0 : ℝ) ≤ 5^d)
  rw [mul_pow] at h1
  rw [locationCount, Nat.add_sub_cancel]
  calc
    _ ≤ 5^d * (2 ^ (140 * (d+1) * (t+1)))^d := h1.trans h2
    _ = (5^d * 2 ^ (140 * (d+1) * d)) * 2 ^ (140 * (d+1) * d * t) := by
      rw [← pow_mul, mul_assoc ((5:ℝ)^d), ← pow_add,
        show 140 * (d+1) * (t+1) * d = 140 * (d+1) * d + 140 * (d+1) * d * t by ring]
    _ ≤ 2^t * 2^(140 * (d+1) * d * t) := mul_le_mul_of_nonneg_right ht.volume (by positivity)
    _ = _ := by rw [← pow_add, add_mul, one_mul, add_comm t]

theorem Enough.exception (ht : Enough d t) (h : (H : ℝ) ≤ locationCount (d+1) t) :
    2 ^ t * H ^ 2 ≤ 2 ^ (2 ^ t) := by
  rw [locationCount, Nat.add_sub_cancel] at h
  have h1 : H ≤ 2 ^ ((140 * (d+1) * d + 1) * t) := by exact_mod_cast h
  calc
    _ ≤ 2 ^ t * (2 ^ ((140 * (d+1) * d + 1) * t))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ ≤ 2 ^ (2 ^ t) := by
      rw [← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      convert ht.degreeCost using 1
      ring

theorem required_length (hn : resolution n (d+1) t) :
    2 ^ t * 3 ^ (80 * (d+1) * t) ≤ n := by
  have h1 : 2 ^ (140 * (d+1) * t) ≤ n := by exact_mod_cast hn.1
  have h2 := Nat.pow_le_pow_left (by decide : (3:ℕ)^5 ≤ 2^8) (16 * (d+1) * t)
  rw [← pow_mul, ← pow_mul, show 5 * (16 * (d+1) * t) = 80 * (d+1) * t by ring] at h2
  apply le_trans (Nat.mul_le_mul_left (2^t) h2)
  rw [← pow_add]
  refine le_trans (Nat.pow_le_pow_right (by decide) ?_) h1
  rw [← mul_assoc 8, ← one_mul t, ← mul_assoc (8 * (16 * (d + 1))),
    ← mul_assoc (140 * (d + 1)), mul_one, mul_one, ← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end LatticeFPP
