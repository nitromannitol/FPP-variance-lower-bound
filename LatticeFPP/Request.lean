module

public import LatticeFPP.Charge
public import Passage.Composition
public import Passage.Descent

@[expose] public section

/-!
# Localized changes on a selected path

A request includes its depth in a subdivision and its remaining rank.
Each change is made from a single configuration. We use the matching
lemma for changes with two witnesses by leaving the second one unused.
-/

open Finset Passage
open scoped Classical

noncomputable section

namespace LatticeFPP

structure Request (Ω : Type*) where
  depth : ℕ
  rank : ℕ
  cuts : Finset ℕ
  accepts : Ω → Prop
  move : Ω → Ω → Prop

namespace Request

variable {Ω Ξ Y : Type*} [Fintype Ω] (b : Request Ω)

/-- A smaller block with a possibly lower rank. -/
def Child (a : Request Ω) : Prop :=
  a.depth = b.depth + 1 ∧ a.rank ≤ b.rank ∧ a.cuts ⊆ b.cuts ∧
    ∀ x, b.accepts x → a.accepts x

/-- Changes allowed in the smaller block are also allowed at the parent. -/
def Includes (a : Request Ω) : Prop := ∀ x y, a.move x y → b.move x y

/-- Changes in the right block preserve all keys of the middle block. -/
def Preserves (f : Frame Ω Ξ Y) (a : Request Ω) : Prop :=
  ∀ x y, b.move x y → ∀ k ∈ a.cuts, f.key k x = f.key k y

/-- An earlier change can be copied on all completions at each middle cut. -/
def Copies (f : Frame Ω Ξ Y) (a : Request Ω) : Prop :=
  ∀ x y, b.move x y → ∀ k ∈ a.cuts, mass (f.codes k y) ≤ mass (f.codes k x) ∧
    ∃ q : Ω → Ω, Set.InjOn q {z | f.key k z = f.key k x} ∧
      ∀ z, f.key k z = f.key k x → b.move z (q z) ∧ f.key k (q z) = f.key k y

def link : Link Ω Ω := fun x _ y => b.move x y

def out (u : Finset Ω) := b.link.outputs u

def stage (u : Finset Ω) (m : ℝ) : Stage :=
  ⟨b.depth, b.rank, m, mass u, mass (b.out u)⟩

/-- Numerical stages realized by sets in permitted blocks. -/
def records (f : Frame Ω Ξ Y) (F : Set (Request Ω)) : Set Stage :=
  {p | ∃ b ∈ F, ∃ u m, (∀ x ∈ u, b.accepts x) ∧ f.Bound b.cuts u m ∧
    0 < m ∧ p = b.stage u m}

variable {b} {f : Frame Ω Ξ Y} {a c d : Request Ω} {F : Set (Request Ω)}
    {u u' : Finset Ω} {m r : ℝ} {y : Ω}

@[simp] theorem mem_out : y ∈ b.out u ↔ ∃ x ∈ u, b.move x y := by
  constructor
  · intro h
    obtain ⟨x, hx, _, _, h'⟩ := Link.mem_outputs.mp h
    exact ⟨x, hx, h'⟩
  · rintro ⟨x, hx, h⟩
    exact Link.mem_outputs.mpr ⟨x, hx, x, hx, h⟩

theorem Includes.sub (h : b.Includes a) (hu : u' ⊆ u) : a.out u' ⊆ b.out u := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_out.mp hy
  exact mem_out.mpr ⟨x, hu hx, h x y hxy⟩

theorem record (hb : b ∈ F) (ha : ∀ x ∈ u, b.accepts x) (hc : f.Bound b.cuts u m)
    (hm : 0 < m) : b.stage u m ∈ records f F := ⟨b, hb, u, m, ha, hc, hm, rfl⟩

theorem child_record (ha : a ∈ F) (h : b.Child a) (hacc : ∀ x ∈ u, b.accepts x)
    (hc : f.Bound b.cuts u m) (hm : 0 < m) (hu : u' ⊆ u) : a.stage u' m ∈ records f F :=
  record ha (fun x hx => h.2.2.2 x (hacc _ (hu hx))) (hc.restrict hm.le h.2.2.1 hu) hm

theorem Copies.inclusion (h : a.Copies f c) (ha : b.Includes a) (u : Finset Ω) (hr : 0 ≤ r) :
    a.out (u.filter (f.Heavy c.cuts u r)) ⊆ (b.out u).filter (f.Heavy c.cuts (b.out u) r) := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_out.mp hy
  obtain ⟨hxu, k, hk, hv⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_out.mpr ⟨x, hxu, ha x y hxy⟩, k, hk, ?_⟩
  obtain ⟨hsize, q, hi, hq⟩ := h x y hxy k hk
  refine (hsize.trans_lt hv).trans_le (mul_le_mul_of_nonneg_left ?_ hr)
  refine mass_inject q ?_ (hi.mono ?_)
  · intro z hz
    obtain ⟨hzu, hkey⟩ := Frame.mem_part.mp hz
    obtain ⟨hm, hk⟩ := hq z hkey
    exact Frame.mem_part.mpr ⟨mem_out.mpr ⟨z, hzu, ha _ _ hm⟩, hk⟩
  · exact fun _ hz => (Frame.mem_part.mp hz).2

theorem Preserves.inclusion (h : d.Preserves f c) (hd : b.Includes d) (u : Finset Ω) (r : ℝ) :
    d.out (u \ u.filter (f.Heavy c.cuts (b.out u) r)) ⊆
      b.out u \ (b.out u).filter (f.Heavy c.cuts (b.out u) r) := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_out.mp hy
  obtain ⟨hxu, hno⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_out.mpr ⟨x, hxu, hd x y hxy⟩, fun hh => hno ?_⟩
  exact mem_filter.mpr ⟨hxu, (mem_filter.mp hh).2.congr (h x y hxy)⟩

end Request

end LatticeFPP
