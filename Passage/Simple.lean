module

public import Passage.SimpleData
public import Passage.CountingTheorem

@[expose] public section

/-!
# Preliminary estimate for exact patch counts

A single activated plane works even when the chosen right witnesses repeat.
The inverse bound is applied to the distinct outputs on the left.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage.Simple

variable {X Ω L Ξ Υ : Type*} [Fintype Ω] {o : View X Ω L} {c : Insertion}
  {B A C D : Block X Ω L Ξ} {u w : Finset X}

/-- Choose witnesses separately for each distinct configuration in the output set. -/
theorem choose_pairs (r : Link X Ω) (w : Finset X) (x₀ : X) :
    ∃ x z : Ω → X, ∀ y ∈ r.outputs w, x y ∈ w ∧ z y ∈ w ∧ r (x y) (z y) y := by
  have he : ∀ y : Ω, ∃ p : X × X, y ∈ r.outputs w →
      p.1 ∈ w ∧ p.2 ∈ w ∧ r p.1 p.2 y := by
    intro y
    by_cases hy : y ∈ r.outputs w
    · obtain ⟨x, hx, z, hz, hr⟩ := Link.mem_outputs.mp hy
      exact ⟨(x, z), fun _ => ⟨hx, hz, hr⟩⟩
    · exact ⟨(x₀, x₀), fun h => (hy h).elim⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice he
  exact ⟨fun y => (p y).1, fun y => (p y).2, hp⟩

/-- Plane selection, insertion and copies from compatible suffixes. -/
theorem Step.extensions (s : Step o c B A C D Υ)
    (hacc : ∀ x ∈ u, B.accepts x) (hsize : 0 < mass u) (hw : w ⊆ u) :
    ∃ j ∈ s.strip.domain, ∃ post : Ω → Finset Ω,
      c.quota * mass (A.raw.outputs w) ≤ ∑ y ∈ A.raw.outputs w, mass (post y) ∧
      (∀ z, mass ((A.raw.outputs w).filter fun y => z ∈ post y) ≤ c.K * c.quota) ∧
      ∀ y ∈ A.raw.outputs w, ∀ z ∈ post y, ∃ x ∈ w, ∃ i ∈ (s.strip.plane j).labels,
        s.win.split.tail z = s.win.split.tail (o.cfg x) ∧
        ∀ p, s.win.c.allowed p → o.sees x p →
        ∀ x' ∈ u, s.win.c.key (o.cfg x') = s.win.c.key (o.cfg x) → o.sees x' p →
          s.win.split.join z (o.cfg x') ∈ B.raw.outputs u ∧
          (s.strip.plane j).forces i (s.win.split.join z (o.cfg x')) := by
  obtain ⟨x₀, -⟩ := mass_pos.mp hsize
  obtain ⟨x, z, hc⟩ := choose_pairs A.raw w x₀
  have ha : ∀ y ∈ A.raw.outputs w, B.accepts (x y) := fun y hy => hacc _ (hw (hc y hy).1)
  have hz : ∀ y ∈ A.raw.outputs w, B.accepts (z y) := fun y hy => hacc _ (hw (hc y hy).2.1)
  obtain ⟨j, hj, hreg⟩ := s.strip.choose_plane hz
  let p := s.strip.plane j
  have hloc : ∀ y ∈ A.raw.outputs w, p.loc (z y) ∈ p.labels :=
    fun y hy => s.strip.loc j hj _ (hz y hy)
  have hf := p.forward (y := id) hloc hreg
  have hb := p.backward (y := id) hloc Function.injective_id.injOn
    (fun y hy _ hv => s.force_self (ha y hy) (hz y hy) (hc y hy).2.2 hj hv)
  refine ⟨j, hj, fun y => p.post (z y) y, hf, hb, ?_⟩
  intro y hy v hv
  obtain ⟨htail, hcopy⟩ := s.extend _ (ha y hy) _ (hz y hy) _ (hc y hy).2.2 j hj v hv
  refine ⟨z y, (hc y hy).2.1, _, hloc y hy, htail, ?_⟩
  intro q hq hsee x' hx' hkey hsee'
  obtain ⟨hr, hforce⟩ := hcopy q hq hsee x' (hacc _ hx') hkey hsee'
  exact ⟨Link.mem_outputs.mpr ⟨x y, hw (hc y hy).1, x', hx', hr⟩, hforce⟩

variable {N : ℝ} {J : ℕ}

/-- The finite regions for exact counts. -/
def Scheme.regions (s : Scheme o c Ξ Υ N J) : Set (Region X Ω L Ξ) :=
  {a | ∃ h, ∃ B ∈ s.F h, a = B.region (Nat.clog 2 h)}

/-- A local unit rule gives a ratio floor at rank zero. -/
theorem Scheme.base (s : Scheme o c Ξ Υ N J) {h : ℕ} (hB : B ∈ s.F h)
    (hrank : Nat.clog 2 h = 0) (hu : (B.region (Nat.clog 2 h)).Admissible o u) :
    1 / (c.K : ℝ) * mass u ≤ mass (B.raw.outputs u) := by
  have hpos := s.positive _ _ hB
  have he : h = 1 := by
    have hle := Nat.le_pow_clog (by decide : 1 < 2) h
    rw [hrank, pow_zero] at hle
    omega
  subst h
  obtain ⟨a, ha⟩ := s.unit B hB
  have hmass := a.unit_mass hu.1 hu.2 ha
  have hk : 0 < (c.K : ℝ) := Nat.cast_pos.mpr c.hK
  rw [one_div, inv_mul_le_iff₀ hk]
  exact hmass

variable [Fintype Ξ]

/-- The comparison for simple chains at all positive counts in the family.
D is a freely chosen amplification parameter and R is independent of the count. -/
theorem Scheme.image (s : Scheme o c Ξ Υ N J) {D : ℕ} {R S : ℝ}
    (hd : 2 ≤ D) (hr : 0 < R) (hr' : R ≤ 1) (hrk : R ≤ 1 / (c.K : ℝ))
    (hrκ : 100 * R * (c.κ ^ 3 * boost c.K D) ≤ 1)
    (hS : 256 / R ≤ S)
    {h : ℕ} (hB : B ∈ s.F h) (hz : B.depth = 0)
    (hu : Set.InjOn o.cfg ↑u) (hacc : ∀ x ∈ u, B.accepts x) (hpos : 0 < mass u)
    (hfinal : N * mass (univ : Finset Ω) * S ^ degree c.K D * fee c.K D R ^ Nat.clog 2 h <
      gain D ^ J * mass u) :
    R * mass u < 2 * mass (B.raw.outputs u) := by
  have hroot : B.region (Nat.clog 2 h) ∈ s.regions := ⟨h, B, hB, rfl⟩
  have hβ : 4 ≤ S * (1 / (c.K : ℝ)) := by
    have hSpos : 0 ≤ S := (zero_le_one.trans (slack_base hr hr')).trans hS
    have hle := (div_le_iff₀ hr).mp hS
    exact le_trans (by linarith only [hle]) (mul_le_mul_of_nonneg_left hrk hSpos)
  refine image_lower_bound L Υ s.regions o _ u hroot hz ⟨hu, hacc⟩ hpos c.hK hd hr hr'
    (pow_nonneg c.hκ _) hrκ hS hβ (umin := 0) (by simpa using hpos.le)
    hfinal ?_ ?_ ?_ ?_
  · rintro _ ⟨k, W, hW, rfl⟩
    exact s.cover k W hW
  · rintro _ ⟨k, W, hW, rfl⟩ hk v hv _
    exact s.base hW hk hv
  · rintro _ ⟨k, W, hW, rfl⟩ hi hstep v hv hv'
    have hk : 2 ≤ k := by
      have hrank : 0 < Nat.clog 2 k := hstep.resolve_right (not_lt.mpr hrk)
      have hp := s.positive k W hW
      by_contra! hbad
      rw [show k = 1 by omega, Nat.clog_one_right] at hrank
      omega
    obtain ⟨A, hA, C, hC, E, hE, ⟨a⟩⟩ := s.step k hk W hW hi
    refine ⟨A.region (Nat.clog 2 (k - 1)), ⟨_, _, hA, rfl⟩,
      C.region (Nat.clog 2 k), ⟨_, _, hC, rfl⟩, E.region (Nat.clog 2 k), ⟨_, _, hE, rfl⟩,
      a.hA.region (Nat.clog_mono_right 2 (Nat.sub_le _ _)), a.hC.region le_rfl,
      a.hD.region le_rfl, a.win.c, a.win.hc, a.win.ca, a.win.hca, a.win.keys, a.win.split,
      a.win.refine, fun x hx z hz' => a.middle x (hv.2 _ hx) z (hv.2 _ hz'), ?_⟩
    intro w hw
    obtain ⟨j, hj, post, hf, hb, hcopy⟩ := a.extensions hv.2 hv' hw
    let p := a.strip.plane j
    refine ⟨p.markers,
      p.marker_cost (a.allow j hj) (fun x hx => a.strip.sees j hj _ (hv.2 _ hx)),
      p.overlap _ _ _ _, ?_, c.quota, c.quota_pos, post, hf, hb, hcopy⟩
    intro x hx z hz' y hy
    obtain ⟨hraw, hkey, hhit⟩ := a.right x (hv.2 _ hx) z (hv.2 _ hz') y hy
    exact ⟨hraw, hkey, fun _ _ hforce => hforce (hhit j hj)⟩
  · rintro _ ⟨k, W, hW, rfl⟩ hi hrank v hv
    change 0 < Nat.clog 2 k at hrank
    have hk : 2 ≤ k := by
      have hp := s.positive k W hW
      by_contra! hbad
      rw [show k = 1 by omega, Nat.clog_one_right] at hrank
      omega
    obtain ⟨E, hE, C, hC, ⟨a⟩⟩ := s.split k hk W hW hi
    obtain ⟨he, hc⟩ := smaller_rank hk
    let Ec := E.region (Nat.clog 2 (k / 2))
    let Cc := C.region (Nat.clog 2 (k - k / 2))
    have hinh : ∀ e ∈ E.raw.edges v, o.cfg (a.lift e) = e.out ∧ C.accepts (a.lift e) ∧
        ∀ c ∈ C.cuts, c.key (o.cfg e.left) = c.key (o.cfg (a.lift e)) ∧
          ∀ p, c.allowed p → o.sees (a.lift e) p → o.sees e.left p := by
      intro e he'
      obtain ⟨hl, hz', hraw⟩ := Link.mem_edges.mp he'
      exact a.inherit e (hv.2 _ hl) (hv.2 _ hz') hraw
    refine ⟨Ec, ⟨_, _, hE, rfl⟩, a.hD.region he.le, he, fun _ => Cc,
      fun _ => ⟨_, _, hC, rfl⟩, fun _ => a.depth, fun _ => hc, fun _ => a.cuts, a.lift, fun _ => 0,
      fun e he' => (hinh e he').1, fun e he' => (hinh e he').2.1,
      fun e he' c hc' => ((hinh e he').2.2 c hc').1,
      fun e he' c hc' => ((hinh e he').2.2 c hc').2, ?_⟩
    intro e h e' h'
    obtain ⟨hl, hz', hraw⟩ := Link.mem_edges.mp h
    obtain ⟨hl', hw, hraw'⟩ := Link.mem_edges.mp h'
    exact a.combine e (hv.2 _ hl) (hv.2 _ hz') hraw e' (hv.2 _ hl') (hv.2 _ hw) hraw'

end Passage.Simple
