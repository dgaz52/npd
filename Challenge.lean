module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# NP = D: nondeterministic polynomial time equals Diophantine sets with short witnesses

Source: L. Adleman and K. Manders, *Diophantine complexity*, 17th Annual Symposium on Foundations
of Computer Science (FOCS 1976), IEEE, 1976, 81–88, doi:10.1109/SFCS.1976.24. Cited below as [AM76].

[AM76] defines the class **D** of sets `L ⊆ ℕ` for which there is one polynomial `F` with integer
coefficients such that `x ∈ L` exactly when `F(x, w₁, …, w_k) = 0` has a solution in natural
numbers whose binary length is bounded by a polynomial in the length of `x`. Every set in D is in
NP, since a machine can guess the witnesses and check the equation. Adleman and Manders asked
whether conversely every NP set is in D. The theorem was first proved by J. Yu
(hexagon:2612.00279, 2026).

This file states `NP = D`. It imports Mathlib only.

* A set of natural numbers is in NP (`InNP`) when a nondeterministic Turing machine with one
  two-way infinite tape, started on the binary digits of `x`, can reach its accepting state within
  `p(ℓ(x))` steps exactly when `x ∈ L`; here `ℓ = Nat.size` is the binary length and `p` is a
  polynomial.
* A set is in D (`InD`) when there are `k`, one polynomial `F ∈ ℤ[x, w₁, …, w_k]` and a polynomial
  `p` such that `x ∈ L` exactly when `F(x, w) = 0` for some `w ∈ ℕ^k` with every `w_i < 2^{p(ℓ(x))}`.
-/

namespace ShortNPD

/-- A nondeterministic Turing machine with one two-way infinite tape.  A transition `δ` applies in
state `src δ` when the scanned symbol is `rd δ`; it writes `wr δ`, goes to state `dst δ` and moves the
head by `mv δ - 1`. The input alphabet is encoded by `enc`, with `none` for the blank. -/
structure NTM where
  Q : Type
  Γ : Type
  Δ : Type
  [finQ : Finite Q]
  [finΓ : Finite Γ]
  [finΔ : Finite Δ]
  src : Δ → Q
  dst : Δ → Q
  rd : Δ → Γ
  wr : Δ → Γ
  mv : Δ → Fin 3
  start : Q
  acc : Q
  enc : Option Bool → Γ

/-- The content of cell `z` for the input `x`: the binary digits of `x`, the lowest one in cell `0`. -/
def inp (x : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < Nat.size x then some (x.testBit z.toNat) else none

namespace NTM
variable (M : NTM)

/-- A configuration: the state, the head position and the tape. -/
structure Cfg where
  q : M.Q
  head : ℤ
  tape : ℤ → M.Γ

variable {M}

open Classical in
/-- The result of applying the transition `δ`. -/
noncomputable def Cfg.app (c : M.Cfg) (δ : M.Δ) : M.Cfg :=
  ⟨M.dst δ, c.head + ((M.mv δ : ℕ) : ℤ) - 1, fun z => if z = c.head then M.wr δ else c.tape z⟩

/-- One step: some transition applicable in `c` leads to `c'`. -/
def Step (c c' : M.Cfg) : Prop := ∃ δ, M.src δ = c.q ∧ c.tape c.head = M.rd δ ∧ c' = c.app δ

/-- Reachability in exactly the given number of steps. -/
def Reach : ℕ → M.Cfg → M.Cfg → Prop
  | 0, c, c' => c = c'
  | t + 1, c, c' => ∃ d, Step c d ∧ Reach t d c'

variable (M)

/-- The initial configuration on input `x`: start state, head on cell `0`. -/
def init (x : ℕ) : M.Cfg := ⟨M.start, 0, fun z => M.enc (inp x z)⟩

/-- Some run on `x` is in the accepting state after exactly `t` steps. -/
def Accepts (x t : ℕ) : Prop := ∃ c, Reach t (M.init x) c ∧ c.q = M.acc

end NTM

/-- Nondeterministic polynomial time: `x` is in `L` when some run on the binary digits of `x` accepts
within `p (size x)` steps. -/
def InNP (L : Set ℕ) : Prop :=
  ∃ (M : NTM) (p : Polynomial ℕ), ∀ x, x ∈ L ↔ ∃ t ≤ p.eval (Nat.size x), M.Accepts x t

/-- The class D of Adleman and Manders: `x` is in `L` when a fixed polynomial equation
`F (x, w) = 0` has a solution in natural numbers of polynomially many bits. -/
def InD (L : Set ℕ) : Prop :=
  ∃ (k : ℕ) (F : MvPolynomial (Option (Fin k)) ℤ) (p : Polynomial ℕ), ∀ x, x ∈ L ↔
    ∃ w : Fin k → ℕ, (∀ i, w i < 2 ^ p.eval (Nat.size x)) ∧
      MvPolynomial.eval (fun o => ((o.elim x w : ℕ) : ℤ)) F = 0

/-- **NP = D** [AM76]. A set of natural numbers is in NP exactly when it is in D. -/
theorem np_eq_d (L : Set ℕ) : InNP L ↔ InD L := by
  sorry

end ShortNPD
