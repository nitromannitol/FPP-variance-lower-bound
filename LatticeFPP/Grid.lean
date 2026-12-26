module

public import LatticeFPP.Routes
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The infinite nearest-neighbor lattice and a finite box

Vertices are integer vectors. An undirected step changes exactly one
coordinate by plus or minus one. We use a box of radius 2n to study the
passage time from zero to the point at coordinate distance n.
-/

open SimpleGraph SimpleGraph.Walk
open scoped Classical

noncomputable section

namespace LatticeFPP

abbrev Point (d : ℕ) := Fin d → ℤ

variable {d n : ℕ}

def step (x : Point d) (a : Fin d × Bool) : Point d :=
  fun i => if i = a.1 then x i + (if a.2 then 1 else -1) else x i

theorem step_back (x : Point d) (a : Fin d × Bool) : step (step x a) (a.1, !a.2) = x := by
  funext i
  rcases a with ⟨j, _ | _⟩ <;> by_cases h : i = j <;> simp [step, h]

def grid (d : ℕ) : SimpleGraph (Point d) where
  Adj x y := ∃ a : Fin d × Bool, step x a = y
  symm := by
    constructor
    rintro x _ ⟨a, rfl⟩
    exact ⟨_, step_back x a⟩
  loopless := by
    constructor
    rintro x ⟨a, h⟩
    have he := congrFun h a.1
    rcases a with ⟨_, _ | _⟩ <;> simp [step] at he

/-- Point at distance n along a positive coordinate axis. -/
def along (i : Fin d) (n : ℕ) : Point d := fun j => if j = i then n else 0

theorem along_step (i : Fin d) (n : ℕ) : (grid d).Adj (along i n) (along i (n+1)) := by
  refine ⟨(i,true), ?_⟩
  funext j
  by_cases hj : j = i <;> simp [along, step, hj]

def straight (i : Fin d) : (n : ℕ) → (grid d).Walk 0 (along i n)
  | 0 => Walk.nil.copy rfl (by funext j; simp [along])
  | n+1 => (straight i n).concat (along_step i n)

@[simp] theorem straight_length (i : Fin d) (n : ℕ) : (straight i n).length = n := by
  induction n with
  | zero => rw [straight, length_copy, length_nil]
  | succ n ih => rw [straight, length_concat, ih]

variable {u v : Point d}

/-- The displacement of each coordinate is at most the number of steps. -/
theorem displacement (p : (grid d).Walk u v) (i : Fin d) :
    u i - p.length ≤ v i ∧ v i ≤ u i + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [length_cons]
    have ht : a i - 1 ≤ b i ∧ b i ≤ a i + 1 := by
      obtain ⟨s, he⟩ := hab
      rw [← he]
      unfold step
      split_ifs <;> omega
    omega

theorem length_along (i : Fin d) (p : (grid d).Walk 0 (along i n)) : n ≤ p.length := by
  have h := (displacement p i).2
  simpa [along] using h

def cube (d n : ℕ) : Set (Point d) :=
  {x | ∀ i, x i ∈ Set.Icc (-(2 * (n:ℤ))) (2 * n)}

abbrev Box (d n : ℕ) := ↥(cube d n)

def cubeEquiv (d n : ℕ) :
    Box d n ≃ (Fin d → ↥(Set.Icc (-(2 * (n:ℤ))) (2 * n))) where
  toFun p i := ⟨p.val i, p.property i⟩
  invFun x := ⟨fun i => (x i).val, fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance boxFintype (d n : ℕ) : Fintype (Box d n) :=
  Fintype.ofEquiv _ (cubeEquiv d n).symm

theorem box_card (d n : ℕ) (hn : 1 ≤ n) : Fintype.card (Box d n) ≤ (5*n)^d := by
  rw [Fintype.card_congr (cubeEquiv d n), Fintype.card_fun, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  have hc := Int.card_fintype_Icc_of_le (a := -(2 * (n:ℤ))) (b := 2 * n) (by omega)
  omega

theorem in_cube {p : (grid d).Walk 0 v} (h : p.length ≤ 2*n) :
    ∀ x ∈ p.support, x ∈ cube d n := by
  intro x hx i
  have hle : (p.takeUntil x hx).length ≤ p.length := by
    have he := congrArg length (p.take_spec hx)
    rw [length_append] at he
    omega
  have ht := displacement (p.takeUntil x hx) i
  rw [Pi.zero_apply] at ht
  exact Set.mem_Icc.mpr ⟨by omega, by omega⟩

def start (d n : ℕ) : Box d n := ⟨0, fun _ => by simp⟩

def finish (i : Fin d) (n : ℕ) : Box d n :=
  ⟨along i n, by
    intro j
    rw [Set.mem_Icc]
    unfold along
    split <;> omega⟩

def boxGraph (d n : ℕ) : SimpleGraph (Box d n) := (grid d).induce (cube d n)

def includeBox (d n : ℕ) : boxGraph d n →g grid d :=
  (SimpleGraph.Embedding.induce (cube d n)).toHom

def straightBox (i : Fin d) (n : ℕ) : (boxGraph d n).Walk (start d n) (finish i n) :=
  (straight i n).induce _ (in_cube (by rw [straight_length]; omega))

theorem length_box (i : Fin d) (p : (boxGraph d n).Walk (start d n) (finish i n)) :
    n ≤ p.length := by
  rw [← length_map (includeBox d n)]
  exact length_along i (p.map (includeBox d n))

theorem box_degree (x : Box d n) : (boxGraph d n).degree x ≤ 2*d := by
  have h : ∀ y : (boxGraph d n).neighborSet x, ∃ a, step x.val a = y.val.val :=
    fun y => y.property
  let f := fun y => (h y).choose
  have hf : Function.Injective f := fun y z he =>
    Subtype.ext (Subtype.ext (by rw [← (h y).choose_spec, ← (h z).choose_spec]; exact congrArg _ he))
  rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_le_of_injective f hf).trans_eq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm])

end LatticeFPP
