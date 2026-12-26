module

public import LatticeFPP.Request

@[expose] public section

/-!
# Descending into a subblock

Three ordered subblocks suffice. They need not have equal sizes. A move in
the first block transfers to all completions at each middle cut. A move
in the last block leaves the relevant observations unchanged.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP.Request

variable {Ω Ξ Y : Type*} [Fintype Ω] {f : Frame Ω Ξ Y} {F : Set (Request Ω)}
    {b A C D : Request Ω} {u : Finset Ω} {d : ℕ} {R m s : ℝ}

/-- One ordinary step with a gain of at least 2^(4d). -/
theorem branches (hd : 2 ≤ d) (hr : 0 < R) (hrb : 100 * R * boost 1 d ≤ 1)
    (hm : 0 < m) (hu : 0 < mass u) (hs : 0 < s)
    (hsize : (1 + s) * mass (b.out u) ≤ R * mass u)
    (hacc : ∀ x ∈ u, b.accepts x) (hb : f.Bound b.cuts u m)
    (ha : A ∈ F) (hc : C ∈ F) (he : D ∈ F)
    (hA : b.Child A) (hC : b.Child C) (hD : b.Child D)
    (ia : b.Includes A) (ic : b.Includes C) (ie : b.Includes D)
    (hcopy : A.Copies f C) (hkeep : D.Preserves f C) :
    ∃ y ∈ records f F, y.depth = b.depth + 1 ∧ y.rank ≤ b.rank ∧ 0 < y.m ∧
      y.m ≤ m * boost 1 d ∧ 0 < y.u ∧ ∃ t, 0 < t ∧ t ≤ 3 / 2 * s + 1 ∧
      (1 + t) * y.v ≤ R * y.u ∧
      gain d * potential 1 d m (mass u) s ≤ potential 1 d y.m y.u t := by
  let v := b.out u
  let r := m * boost 1 d
  let popular := u.filter (f.Heavy C.cuts u r)
  let e := u.filter (f.Heavy C.cuts v r)
  let w := v.filter (f.Heavy C.cuts v r)
  have hfu : popular ⊆ u := filter_subset _ _
  have hft : mass (u \ popular) = mass u - mass popular := eq_sub_of_add_eq (mass_sdiff hfu)
  have hr' : 0 < r := mul_pos hm (boost_pos 1 d)
  have hmle := le_mul_of_one_le_right hm.le (boost_one_le 1 d)
  by_cases htest : 2 * (1 + s) * mass popular ≤ s * mass u
  · have him : C.out (u \ popular) ⊆ v := ic.sub sdiff_subset
    obtain ⟨hu', hv', hgain⟩ := middle_step 1 hd hm.le hr.le hs hu (mass_nonneg popular)
      hsize htest (mass_mono him)
    rw [← hft] at hu' hv' hgain
    have hrec := record hc (fun x hx => hC.2.2.2 x (hacc x (mem_sdiff.mp hx).1))
      (f.trim C.cuts u hr'.le) hr'
    exact ⟨_, hrec, hC.1, hC.2.1, hr', le_rfl, hu', s / 2, by positivity,
      by linarith only [hs], hv', hgain⟩
  by_cases htest' : 36 / 100 * s * R * mass u ≤ (1 + s) ^ 2 * (1 : ℕ) * mass w
  · have hbound : mass e ≤ boost 1 d * mass w :=
      hb.charge hC.2.2.1 hm (boost_pos 1 d).le v
    have hew : 100 * R * mass e ≤ mass w := by
      calc
        _ ≤ 100 * R * (boost 1 d * mass w) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = 100 * R * boost 1 d * mass w := (mul_assoc _ _ _).symm
        _ ≤ mass w := mul_le_of_le_one_left (mass_nonneg _) hrb
    have he' : e ⊆ u := filter_subset _ _
    have hw' : w ⊆ v := filter_subset _ _
    have him : D.out (u \ e) ⊆ v \ w := hkeep.inclusion ie u r
    have hnew : mass (D.out (u \ e)) ≤ mass v - mass w :=
      (mass_mono him).trans_eq (eq_sub_of_add_eq (mass_sdiff hw'))
    obtain ⟨hu', hv', hgain⟩ := right_step (K := 1) le_rfl hd hm.le hr hs hu (mass_nonneg w)
      (mass_mono hw') hew hsize htest' hnew
    have het : mass (u \ e) = mass u - mass e := eq_sub_of_add_eq (mass_sdiff he')
    rw [← het] at hu' hv' hgain
    have hrec := child_record he hD hacc hb hm (show u \ e ⊆ u from sdiff_subset)
    obtain ⟨hlo, hhi⟩ := stepRight_bounds (K := 1) le_rfl
    refine ⟨_, hrec, hD.1, hD.2.1, hm, hmle, hu', (1 + stepRight 1) * s,
      by positivity, ?_, hv', hgain⟩
    linarith only [hs, mul_le_mul_of_nonneg_right hhi hs.le]
  · have hleft : mass (A.out popular) ≤ (1 : ℕ) * mass w := by
      rw [Nat.cast_one, one_mul]
      exact mass_mono (hcopy.inclusion ia u hr'.le)
    obtain ⟨hu', hv', hgain⟩ := left_step (K := 1) le_rfl hd hm.le hr.le hs hu
      (lt_of_not_ge htest) (lt_of_not_ge htest') hleft
    have hrec := child_record ha hA hacc hb hm hfu
    exact ⟨_, hrec, hA.1, hA.2.1, hm, hmle, hu', s + 3 / 8 * (1 + s),
      by positivity, by linarith only [hs], hv', hgain⟩

/-- A later move followed by an earlier move realizes the parent request. -/
theorem split (hr : 0 < R) (hr' : R ≤ 1) (hm : 0 < m)
    (hsmall : 128 * mass (b.out u) ≤ R ^ 2 * mass u)
    (hacc : ∀ x ∈ u, b.accepts x) (hb : f.Bound b.cuts u m)
    (hc : C ∈ F) (he : D ∈ F) (hC : b.Child C) (hD : b.Child D)
    (hl : C.rank < b.rank) (hrank : D.rank < b.rank)
    (hkeep : D.Preserves f C)
    (hnew : ∀ x y, b.accepts x → D.move x y → C.accepts y)
    (hcom : ∀ x y z, D.move x y → C.move y z → b.move x z) :
    ∃ y ∈ records f F, y.depth = b.depth + 1 ∧ y.rank < b.rank ∧ y.m = m ∧
      R * mass u ≤ 64 * y.u ∧ 2 * y.v ≤ R * y.u := by
  have hcount : mass (univ : Finset Unit) ≤ 16 := by norm_num [mass]
  rcases Link.choose_split (d := D.link) (c := fun _ : Unit => C.link)
    (r := b.link) Edge.out (fun _ => ()) id hcount hr.le hr' hsmall
    (fun _ _ => rfl) (fun e h _ _ y h' => hcom _ _ y (Link.mem_edges.mp h).2.2 h') with
    ⟨i, hi, hiu, hmass⟩ | ⟨_, t, ht, hleft, -, -, hkeepMass, him⟩
  · exact ⟨_, child_record he hD hacc hb hm hi, hD.1, hrank, rfl, hiu, hmass⟩
  have hmem : ∀ z ∈ t.image Edge.out, C.accepts z := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.mp hz
    obtain ⟨hx, -, hm⟩ := Link.mem_edges.mp (ht he)
    exact hnew _ _ (hacc _ hx) hm
  have hbound := hb.inherit hm.le hC.2.2.1 Edge.left Edge.out hleft
    (fun _ he => (Link.mem_edges.mp (ht he)).1)
    (fun _ he => hkeep _ _ (Link.mem_edges.mp (ht he)).2.2)
  exact ⟨_, record hc hmem hbound hm, hC.1, hl, rfl, hkeepMass, him⟩

end LatticeFPP.Request
