module

public import Passage.GroupedData
public import Passage.CountingTheorem
public import Passage.Dyadic

@[expose] public section

/-!
# Image bound for prescribed prices

The fixed scale is encoded by t, with an ambient length of order 2^(140dt).
All the comparisons use sets of marks injective on configurations.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage

theorem mass_singleton {Ω : Type*} (x : Ω) : mass ({x} : Finset Ω) = 1 := by
  rw [mass, card_singleton, Nat.cast_one]

namespace GroupData

variable {X Ω P L Ξ Υ : Type*} {G : ℕ} {g : GroupData X Ω P L G}
  {B A C D : Block X Ω L Ξ} {b : ℝ} {r : ℕ} {u : Finset X}

namespace Step

variable (s : g.Step B A C D Υ)

/-- The relaxed visit to a list is covered at cost four by its underlying locations. -/
theorem location_cost (q : Fin G → L) (hq : q ∈ s.lists) :
    ∃ R : Finset L, R.Nonempty ∧ (∀ p ∈ R, s.win.ca.allowed p) ∧
      ∀ x ∈ u, (g.markers s.lists).covers q x →
        mass R ≤ 4 * mass (R.filter (g.view.sees x)) := by
  let R := univ.image q
  have hqmono : StrictMono (g.axis ∘ q) := by
    intro i j hij
    exact lt_of_lt_of_le (lt_add_of_pos_right _ g.hgap) (s.separated q hq i j hij)
  have hinj : Function.Injective q :=
    fun _ _ h => hqmono.injective (congrArg g.axis h)
  let k := mid g.hG
  refine ⟨R, ⟨q k, mem_image_of_mem q (mem_univ _)⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := mem_image.mp hp
    exact s.allowed q hq i
  · intro x _ hx
    have hsub : (visits g.hit q (g.path x)).image q ⊆ R.filter (g.view.sees x) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem q (mem_univ _), mem_visits.mp hi⟩
    have hle := mass_mono hsub
    rw [mass_image hinj.injOn] at hle
    rw [show R = univ.image q from rfl, mass_image hinj.injOn, mass, card_fin]
    exact (mass_visits (hit := g.hit) (q := q) (p := g.path x) hx).trans
      (mul_le_mul_of_nonneg_left hle (by norm_num))

variable [Fintype Ω]

theorem overlap (hu : (g.ask B b r).Admissible g.view u) :
    (g.markers s.lists).Overlap s.win.c g.view u ((g.ask B b r).change.outputs u) := by
  apply list_overlap g.hgap.le s.separated
  intro y hy
  obtain ⟨x, hx, z, hz, h⟩ := Link.mem_outputs.mp hy
  obtain ⟨π, hπ, hsplice⟩ := s.splice x (hu.2 _ hx) z (hu.2 _ hz) y h.1
  exact ⟨π, hπ, fun w hw => hsplice w (hu.2 _ hw)⟩

omit [Fintype Ω] in
theorem right_preserves (hu : (g.ask B b r).Admissible g.view u)
    (x : X) (hx : x ∈ u) (z : X) (hz : z ∈ u) (y : Ω)
    (hy : (g.ask D b r).change x z y) :
    (g.ask B b r).change x z y ∧ s.win.c.key (g.cfg x) = s.win.c.key y ∧
    ∀ q ∈ s.lists, (g.markers s.lists).forces q y → (g.markers s.lists).matchesPath q x := by
  obtain ⟨hraw, hkey, π, hπ, hkeep⟩ := s.right x (hu.2 _ hx) z (hu.2 _ hz) y hy.1
  have hband : band g.price.scale g.price.margin D.depth b (g.drop z y) := hy.2
  rw [s.hD.1] at hband
  exact ⟨⟨hraw, g.price.relax hband⟩, hkey,
    fun q hq hf => list_match_of_extension hf hπ (hkeep q hq)⟩

theorem left_copies (hu : (g.ask B b r).Admissible g.view u)
    {w : Finset X} (hw : w ⊆ u) (y : Ω) (hy : y ∈ (g.ask A b r).change.outputs w) :
    ∃ z ∈ w, ∃ q ∈ s.lists, s.win.split.tail y = s.win.split.tail (g.cfg z) ∧
      ∀ p, s.win.c.allowed p → g.hit (g.path z) p →
        ∀ z' ∈ u, s.win.c.key (g.cfg z') = s.win.c.key (g.cfg z) → g.hit (g.path z') p →
          s.win.split.join y (g.cfg z') ∈ (g.ask B b r).change.outputs u ∧
            (g.markers s.lists).forces q (s.win.split.join y (g.cfg z')) := by
  obtain ⟨x, hx, z, hz, hdr⟩ := Link.mem_outputs.mp hy
  obtain ⟨q, hq, htail, hc⟩ := s.copy x (hu.2 _ (hw hx)) z (hu.2 _ (hw hz)) y hdr.1
  have hband : band g.price.scale g.price.margin A.depth b (g.drop z y) := hdr.2
  rw [s.hA.1] at hband
  refine ⟨z, hz, q, hq, htail, ?_⟩
  intro p hp hzp z' hz' hkey hzp'
  obtain ⟨hraw, hf, hclose⟩ := hc p hp hzp z' (hu.2 _ hz') hkey hzp'
  exact ⟨Link.mem_outputs.mpr ⟨x, hw hx, z', hz', hraw, band_of_close hband hclose⟩, hf⟩

end Step

variable [Fintype Ω]

/-- Pick one of the sixteen residual prices for each change on the right,
without any constraint on which left and right changes are simultaneous. -/
theorem Step.bins (s : g.Step B A C D Υ)
    (hb : g.price.Valid b r) (hr : 0 < g.price.rank b r)
    (hu : (g.ask B b r).Admissible g.view u) :
    ∃ bin : Edge X Ω → Fin 16,
    ∀ e ∈ (g.ask D (b / 2) (r - 1)).change.edges u,
    ∀ e' ∈ (g.ask D (b / 2) (r - 1)).change.edges u,
      ∀ y, (g.ask C (residual g.price.base g.price.scale b (bin e')) (r - 1)).change
        (s.lift e) (s.lift e') y → (g.ask B b r).change e.left e'.right y := by
  let E := (g.ask D (b / 2) (r - 1)).change.edges u
  have hex : ∀ e : Edge X Ω, ∃ j : Fin 16, e ∈ E →
      ∀ v, band g.price.scale g.price.margin (B.depth + 1)
        (residual g.price.base g.price.scale b j) v →
        band g.price.scale g.price.margin B.depth b (g.drop e.right e.out + v) := by
    intro e
    by_cases he : e ∈ E
    · have hband : band g.price.scale g.price.margin D.depth (b / 2)
          (g.drop e.right e.out) := (Link.mem_edges.mp he).2.2.2
      rw [s.hD.1] at hband
      obtain ⟨j, hj⟩ := split_band g.price.hbase (Prices.above_base hr).le
        g.price.hscale g.price.hmargin hband
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun he' => (he he').elim⟩
  obtain ⟨bin, hbin⟩ := Classical.axiomOfChoice hex
  refine ⟨bin, ?_⟩
  intro e he e' he' y hy
  obtain ⟨hl, hz, hraw, -⟩ := Link.mem_edges.mp he
  obtain ⟨hl', hz', hraw', -⟩ := Link.mem_edges.mp he'
  have hband : band g.price.scale g.price.margin C.depth
      (residual g.price.base g.price.scale b (bin e')) (g.drop (s.lift e') y) := hy.2
  rw [s.hC.1] at hband
  have hsum := hbin e' he' _ hband
  have hcfg := (s.inherit e' (hu.2 _ hl') (hu.2 _ hz') hraw').1
  have heq : g.drop e'.right e'.out + g.drop (s.lift e') y = g.drop e'.right y := by
    unfold drop
    rw [hcfg, sub_add_sub_cancel]
  rw [heq] at hsum
  exact ⟨s.combine e (hu.2 _ hl) (hu.2 _ hz) hraw e' (hu.2 _ hl') (hu.2 _ hz') hraw'
    y hy.1 (hb.drop_le hsum), hsum⟩

variable [Fintype Ξ] [Nonempty Ω]

/-- For a prescribed target and enough starting configurations, the set of
outputs has a fixed positive fraction of the starting size. The only lower
bound taken as input is for the small prices. -/
theorem grouped_image (Υ : Type*) (g : GroupData X Ω P L G)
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
    (hB : B ∈ F) (hz : B.depth = 0) (hb : g.price.Valid b r) (hr : r ≤ t)
    (hu : (g.ask B b r).Admissible g.view u)
    (hsize : mass (univ : Finset Ω) ≤ 2 ^ t * mass u) :
    cutoff d * mass u < 2 * mass ((g.ask B b r).change.outputs u) := by
  let F' := g.price.regions g.cfg g.T F
  have hroot : g.ask B b r ∈ F' := ⟨B, hB, b, r, hb, rfl⟩
  have hn := mass_pos.mpr (univ_nonempty : (univ : Finset Ω).Nonempty)
  have hu' : 0 < mass u :=
    pos_of_mul_pos_right (hn.trans_le hsize) (by positivity : (0 : ℝ) ≤ 2 ^ t)
  have hrank : (g.ask B b r).rank ≤ t := (g.price.rank_le _ _).trans hr
  refine image_lower_bound (Fin G → L) Υ F' g.view _ u hroot hz hu hu'
    (show 1 ≤ (1 : ℕ) from le_rfl) hd (cutoff_pos _) (cutoff_le _) (by norm_num)
    (cutoff_charge d) hS hβ (mass_budget hd hrank hn.le hsize hscale)
    (final_budget hd ht hrank hn hsize hscale) ?_ ?_ ?_ ?_
  · rintro _ ⟨W, hW, a, k, -, rfl⟩
    exact hcover W hW
  · rintro _ ⟨W, hW, a, k, ha, rfl⟩ hk
    exact hbase W hW a k ha (ha.zero hk)
  · rintro _ ⟨W, hW, a, k, ha, rfl⟩ hi _ v hv _
    obtain ⟨A, hA, C, hC, D, hD, ⟨s⟩⟩ := hstep W hW hi
    refine ⟨g.ask A a k, ⟨A, hA, a, k, ha, rfl⟩, g.ask C a k, ⟨C, hC, a, k, ha, rfl⟩,
      g.ask D a k, ⟨D, hD, a, k, ha, rfl⟩,
      g.price.child _ _ s.hA le_rfl, g.price.child _ _ s.hC le_rfl, g.price.child _ _ s.hD le_rfl,
      s.win.c, s.win.hc, s.win.ca, s.win.hca, s.win.keys, s.win.split, s.win.refine, ?_, ?_⟩
    · intro x hx z hz' y hy
      have hband : band g.price.scale g.price.margin C.depth a (g.drop z y) := hy.2
      rw [s.hC.1] at hband
      exact ⟨s.middle x (hv.2 _ hx) z (hv.2 _ hz') y hy.1, g.price.relax hband⟩
    · intro w hw
      refine ⟨g.markers s.lists, s.location_cost, s.overlap hv, s.right_preserves hv,
        1, zero_lt_one, fun y => {y}, ?_, ?_, ?_⟩
      · simp only [mass_singleton, sum_mass_const, mul_one, one_mul, le_refl]
      · intro z
        rw [Nat.cast_one, one_mul, ← mass_singleton z]
        exact mass_mono (fun y hy => mem_singleton.mpr (mem_singleton.mp (mem_filter.mp hy).2).symm)
      · intro y hy z hz'
        rw [mem_singleton.mp hz']
        exact s.left_copies hv hw y hy
  · rintro _ ⟨W, hW, a, k, ha, rfl⟩ hi hk v hv
    obtain ⟨A, hA, C, hC, D, hD, ⟨s⟩⟩ := hstep W hW hi
    change 0 < g.price.rank a k at hk
    obtain ⟨bin, hbin⟩ := s.bins ha hk hv
    let R := residual g.price.base g.price.scale a
    let Dw := g.ask D (a / 2) (k - 1)
    have hinh : ∀ e ∈ Dw.change.edges v, g.cfg (s.lift e) = e.out ∧ C.accepts (s.lift e) ∧
        ∀ c ∈ C.cuts, c.key (g.cfg e.left) = c.key (g.cfg (s.lift e)) ∧
        ∀ p, c.allowed p → g.hit (g.path (s.lift e)) p → g.hit (g.path e.left) p := by
      intro e he
      obtain ⟨hl, hz', hr', -⟩ := Link.mem_edges.mp he
      exact s.inherit e (hv.2 _ hl) (hv.2 _ hz') hr'
    refine ⟨Dw, ⟨D, hD, _, _, ha.half hk, rfl⟩,
      g.price.child _ _ s.hD (Prices.reduce_rank hk _).le, Prices.reduce_rank hk _,
      fun j => g.ask C (R j) (k - 1), fun j => ⟨C, hC, _, _, ha.remainder hk j, rfl⟩,
      fun _ => s.hC.1, fun _ => Prices.reduce_rank hk _, fun _ => s.hC.2.1, s.lift, bin,
      fun e he => (hinh e he).1, fun e he => (hinh e he).2.1,
      fun e he c hc => ((hinh e he).2.2 c hc).1, fun e he c hc => ((hinh e he).2.2 c hc).2,
      hbin⟩

end GroupData

end Passage
