module

public import Passage.Budget

@[expose] public section

/-!
# Iteration of the finite estimates

The state consists of five real or integer observations at a node. The
argument uses induction on depth, including an explicit lower bound on
the number of inputs still present before invoking the small-target estimate.
-/

noncomputable section

namespace Passage

/-- Numerical observations at one stage. -/
structure Stage where
  /-- Number of steps already taken. -/
  depth : ℕ
  /-- Upper bound on remaining reductions. -/
  rank : ℕ
  /-- Inverse of the completion probability bound. -/
  m : ℝ
  /-- Size of the input family. -/
  u : ℝ
  /-- Size of the output family. -/
  v : ℝ

variable {K D J k₀ j : ℕ} {R S U umin : ℝ} {p : Stage} {s : ℝ}

/-- A lower bound on the initial size propagates to the scale at which
the estimate for rank zero is usable. -/
theorem retained_size (hr : 0 < R) (hr' : R ≤ 1) (hu : 0 < U)
    (hfloor : boost K D ^ J * umin * S ^ degree K D * fee K D R ^ k₀ ≤ U)
    (hdepth : j ≤ J) (hm : p.m ≤ boost K D ^ j) (hpu : 0 < p.u)
    (hs : 0 < s) (hs' : s ≤ S)
    (hprog : gain D ^ j * U * fee K D R ^ p.rank ≤
      potential K D p.m p.u s * fee K D R ^ k₀) : umin ≤ p.u := by
  have hfee := fee_one_le K D hr hr'
  have hf : 0 < fee K D R := zero_lt_one.trans_le hfee
  have hb := boost_pos K D
  have hS := hs.trans_le hs'
  have hlow : U ≤ gain D ^ j * U * fee K D R ^ p.rank := by
    have h := le_mul_of_one_le_left hu.le (one_le_pow₀ (gain_one_le D) (n := j))
    exact h.trans (le_mul_of_one_le_right (hu.le.trans h) (one_le_pow₀ hfee))
  have hhigh : potential K D p.m p.u s ≤ boost K D ^ J * p.u * S ^ degree K D :=
    mul_le_mul (mul_le_mul_of_nonneg_right
      (hm.trans (pow_le_pow_right₀ (boost_one_le K D) hdepth)) hpu.le)
      (pow_le_pow_left₀ hs.le hs' _) (by positivity) (by positivity)
  have h := hfloor.trans ((hlow.trans hprog).trans
    (mul_le_mul_of_nonneg_right hhigh (pow_nonneg hf.le _)))
  apply le_of_mul_le_mul_left _ (pow_pos hb J)
  apply le_of_mul_le_mul_right _ (pow_pos hS (degree K D))
  exact le_of_mul_le_mul_right h (pow_pos hf k₀)

/-- A root with too few outputs would admit a descent of length J whose
potential exceeds the upper bound at the last level. -/
theorem descent (states : Set Stage) {cap : ℝ} (hmem : p ∈ states)
    (hroot : p.depth = 0) (hrootm : p.m = 1) (hrootu : 0 < p.u)
    (hr : 0 < R) (hr' : R ≤ 1) (hS : 256 / R ≤ S)
    (hfloor : boost K D ^ J * umin * S ^ degree K D * fee K D R ^ p.rank ≤ p.u)
    (hfinal : cap * S ^ degree K D * fee K D R ^ p.rank < gain D ^ J * p.u)
    (hcap : ∀ x ∈ states, x.m * x.u ≤ cap ∧ 0 ≤ x.v)
    (hbase : ∀ x ∈ states, x.rank = 0 → umin ≤ x.u → 4 * x.u ≤ S * x.v)
    (htrial : ∀ x ∈ states, x.depth < J → 0 < x.m → 0 < x.u → umin ≤ x.u →
      ∀ t, 0 < t → (1 + t) * x.v ≤ R * x.u →
      ∃ y ∈ states, y.depth = x.depth + 1 ∧ y.rank ≤ x.rank ∧ 0 < y.m ∧
        y.m ≤ x.m * boost K D ∧ 0 < y.u ∧ ∃ t', 0 < t' ∧ t' ≤ 3 / 2 * t + 1 ∧
        (1 + t') * y.v ≤ R * y.u ∧
        gain D * potential K D x.m x.u t ≤ potential K D y.m y.u t')
    (hsplit : ∀ x ∈ states, x.depth < J → 0 < x.m → 0 < x.u → umin ≤ x.u →
      0 < x.rank → 128 * x.v ≤ R ^ 2 * x.u →
      ∃ y ∈ states, y.depth = x.depth + 1 ∧ y.rank < x.rank ∧ y.m = x.m ∧
        R * x.u ≤ 64 * y.u ∧ 2 * y.v ≤ R * y.u) :
    R * p.u < 2 * p.v := by
  by_contra! hbad
  have hbaseS := slack_base hr hr'
  have hSpos : 0 < S := zero_lt_one.trans_le (hbaseS.trans hS)
  have hfee := fee_one_le K D hr hr'
  have hf : 0 < fee K D R := zero_lt_one.trans_le hfee
  have run : ∀ j ≤ J, ∃ x ∈ states, x.depth = j ∧ 0 < x.m ∧
      x.m ≤ boost K D ^ j ∧ 0 < x.u ∧ ∃ t, 0 < t ∧ t ≤ S ∧
      (0 < x.rank → t ≤ 256 / R) ∧ (1 + t) * x.v ≤ R * x.u ∧
      gain D ^ j * p.u * fee K D R ^ x.rank ≤
        potential K D x.m x.u t * fee K D R ^ p.rank := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨p, hmem, hroot, by rw [hrootm]; norm_num, by rw [hrootm, pow_zero],
        hrootu, 1, zero_lt_one, hbaseS.trans hS, fun _ => hbaseS, ?_, ?_⟩
      · linarith only [hbad]
      · simp only [potential, hrootm, pow_zero, one_pow, one_mul, mul_one, le_refl]
    | succ j ih =>
      intro hj
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨x, hx, hd, hm, hm', hu, t, ht, ht', hlarge, hv, hprog⟩ := ih hj'
      have hd' : x.depth < J := hd ▸ (show j < J from hj)
      have hmin := retained_size hr hr' hrootu hfloor hj' hm' hu ht ht' hprog
      have hm1 : x.m * boost K D ≤ boost K D ^ (j + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right hm' (boost_pos _ _).le
      by_cases hred : 0 < x.rank ∧ 128 ≤ R * t
      · have htest := reduction_test hr (hcap x hx).2 hv hred.2
        obtain ⟨y, hy, hyd, hyr, hym, hyu, hyv⟩ := hsplit x hx hd' hm hu hmin hred.1 htest
        have hypos : 0 < y.u := by linarith only [hyu, mul_pos hr hu]
        have hycap := (le_mul_of_one_le_right hm.le (boost_one_le K D)).trans hm1
        refine ⟨y, hy, hyd.trans (congrArg Nat.succ hd), hym.symm ▸ hm, hym.symm ▸ hycap,
          hypos, 1, zero_lt_one, hbaseS.trans hS, fun _ => hbaseS, ?_, ?_⟩
        · linarith only [hyv]
        · apply after_reduction hr hr' hrootu.le hprog _ hyr
          rw [hym]
          exact reduction_loss K D hm.le hu.le hr ht.le (hlarge hred.1) hyu
      · obtain ⟨y, hy, hyd, hyr, hym, hym', hyu, t', ht1, ht2, hyv, hyprog⟩ :=
          htrial x hx hd' hm hu hmin t ht hv
        have hbound : 0 < x.rank → t' ≤ 256 / R := by
          intro hx'
          exact ht2.trans (ordinary_limit hr hr' (lt_of_not_ge (fun h => hred ⟨hx', h⟩)))
        have htS : t' ≤ S := by
          rcases Nat.eq_zero_or_pos x.rank with hz | hp
          · exact ht2.trans (terminal_limit hu ht hr' hSpos.le hv (hbase x hx hz hmin))
          · exact (hbound hp).trans hS
        exact ⟨y, hy, hyd.trans (congrArg Nat.succ hd), hym, hym'.trans hm1, hyu,
          t', ht1, htS, fun hy' => hbound (hy'.trans_le hyr), hyv,
          after_ordinary hr hr' hrootu.le hprog hyprog hyr⟩
  obtain ⟨x, hx, -, hm, -, hu, t, ht, ht', -, -, hprog⟩ := run J le_rfl
  have hsize := (hcap x hx).1
  have hpot : potential K D x.m x.u t ≤ cap * S ^ degree K D :=
    mul_le_mul hsize (pow_le_pow_left₀ ht.le ht' _) (pow_nonneg ht.le _)
      ((mul_pos hm hu).le.trans hsize)
  have hpos : 0 < gain D := gain_pos _
  have hgain := le_mul_of_one_le_right (show 0 ≤ gain D ^ J * p.u by positivity)
    (one_le_pow₀ (n := x.rank) hfee)
  exact (not_lt_of_ge (hgain.trans (hprog.trans
    (mul_le_mul_of_nonneg_right hpot (pow_nonneg hf.le _))))) hfinal

end Passage
