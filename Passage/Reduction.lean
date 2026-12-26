module

public import Passage.Region

@[expose] public section

/-!
# A descent to a smaller target

Use an assignment on the later subblock and apply an earlier modification
to the states it supplies. Each bin chooses its own earlier prescription.
-/

open Finset
open scoped Classical

noncomputable section

namespace Passage.Region

variable {X Ω L Ξ I : Type*} [Fintype Ω] [Fintype I] [Nonempty I]
    {F : Set (Region X Ω L Ξ)} {o : View X Ω L} {u : Finset X}
    {b D : Region X Ω L Ξ} {C : I → Region X Ω L Ξ} {R m : ℝ}

/-- Matching and composition preserve the completion bound and reduce the rank. -/
theorem reduce (hr : 0 < R) (hr' : R ≤ 1) (hm : 0 < m)
    (hsmall : 128 * mass (b.change.outputs u) ≤ R ^ 2 * mass u)
    (hacc : b.Admissible o u) (hb : b.Bound o u m)
    (hcard : mass (univ : Finset I) ≤ 16)
    (f : Edge X Ω → X) (bin : Edge X Ω → I)
    (hd : D ∈ F) (hD : b.Child D) (hrank : D.rank < b.rank)
    (hc : ∀ i, C i ∈ F)
    (hcdepth : ∀ i, (C i).depth = b.depth + 1)
    (hcrank : ∀ i, (C i).rank < b.rank)
    (hcuts : ∀ i, (C i).cuts ⊆ b.cuts)
    (hcfg : ∀ e ∈ D.change.edges u, o.cfg (f e) = e.out)
    (hmark : ∀ e ∈ D.change.edges u, (C (bin e)).accepts (f e))
    (hkey : ∀ e ∈ D.change.edges u, ∀ c ∈ (C (bin e)).cuts,
      c.key (o.cfg e.left) = c.key (o.cfg (f e)))
    (hsees : ∀ e ∈ D.change.edges u, ∀ c ∈ (C (bin e)).cuts,
      ∀ p, c.allowed p → o.sees (f e) p → o.sees e.left p)
    (hlink : ∀ e ∈ D.change.edges u, ∀ e' ∈ D.change.edges u,
      ∀ y, (C (bin e')).change (f e) (f e') y → b.change e.left e'.right y) :
    ∃ y ∈ records o F, y.depth = b.depth + 1 ∧ y.rank < b.rank ∧ y.m = m ∧
      R * mass u ≤ 64 * y.u ∧ 2 * y.v ≤ R * y.u := by
  rcases Link.choose_split (c := fun i => (C i).change) f bin o.cfg hcard hr.le hr'
      hsmall hcfg hlink with ⟨i, hi, hiu, hmass⟩ | ⟨j, t, ht, hl, hbin, hinj, hkeep, him⟩
  · have hsub := record_subset hd hD hacc hb hm hi
    exact ⟨_, hsub, hD.1, hrank, rfl, hiu, hmass⟩
  have hmem : (C j).Admissible o (t.image f) := by
    refine ⟨hinj, ?_⟩
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    rw [← hbin e he]
    exact hmark e (ht he)
  have hbound : (C j).Bound o (t.image f) m := by
    intro c h
    refine (hb c (hcuts j h)).transport hm.le f Edge.left hl
      (fun e he => (Link.mem_edges.mp (ht he)).1) ?_ ?_
    · intro e he
      exact hkey _ (ht he) _ (by rw [hbin e he]; exact h)
    · intro e he
      exact hsees _ (ht he) _ (by rw [hbin e he]; exact h)
  have hrec := stage_mem (hc j) hmem hbound hm
  exact ⟨_, hrec, hcdepth j, hcrank j, rfl, hkeep, him⟩

end Passage.Region
