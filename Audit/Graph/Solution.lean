module

public import LatticeFPP

@[expose] public section

noncomputable section
namespace CheckGraph

open Filter Finset
open scoped Classical

def time {V : Type*} (G : SimpleGraph V) (o z : V) (b : Sym2 V → ℝ)
    {Q : ℕ} (x : Sym2 V → Fin Q) : ℝ :=
  sInf (Set.range fun p : G.Walk o z => (p.edges.map fun e => b e + (x e).val).sum)

theorem graph_widths (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (o z : V),
    Nonempty (G.Walk o z) → ∀ (b : Sym2 V → ℝ), (∀ e, 0 < b e) →
    ∀ (D Q : ℕ) [NeZero Q], Fintype.card V ≤ (5*n)^d → 0 < D →
    (∀ w, G.degree w ≤ D) → (4*D)^2 ≤ Q →
    (∀ p : G.Walk o z, n ≤ p.length) → ∀ v r : ℝ, 0 ≤ r →
      (n : ℝ) ^ (1 / (140 * ((d:ℝ) + 1)) : ℝ) *
        (((univ : Finset (Sym2 V → Fin Q)).filter
          fun x => |time G o z b x / Q - v| ≤ r).card : ℝ) ≤
      ((32 * Q * r + 66) / (1 / 2 ^ (15 * (d+1) + 9))) *
        ((univ : Finset (Sym2 V → Fin Q)).card : ℝ) := by
  filter_upwards [LatticeFPP.graph_widths d hd] with n h
  intro V _ G o z hc b hb D Q _ hv hD hg hQ hl v r hr
  let N : LatticeFPP.Network V := ⟨G, o, z, hc, b, hb⟩
  have eq : time G o z b (Q := Q) = fun x => N.time x := by
    funext x
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨N.walk x, rfl⟩
    · rintro _ ⟨p, rfl⟩
      exact N.time_le x p
  rw [eq]
  exact h V N D Q hv hD hg hQ hl v r hr

end CheckGraph
