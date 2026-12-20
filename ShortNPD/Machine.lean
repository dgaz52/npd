/-
Nondeterministic one-tape Turing machines, and the class NP.
-/
module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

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

structure Cfg where
  q : M.Q
  head : ℤ
  tape : ℤ → M.Γ

variable {M}

open Classical in
/-- The result of applying the transition `δ`. -/
noncomputable def Cfg.app (c : M.Cfg) (δ : M.Δ) : M.Cfg :=
  ⟨M.dst δ, c.head + ((M.mv δ : ℕ) : ℤ) - 1, fun z => if z = c.head then M.wr δ else c.tape z⟩

def Step (c c' : M.Cfg) : Prop := ∃ δ, M.src δ = c.q ∧ c.tape c.head = M.rd δ ∧ c' = c.app δ

/-- Reachability in exactly the given number of steps. -/
def Reach : ℕ → M.Cfg → M.Cfg → Prop
  | 0, c, c' => c = c'
  | t + 1, c, c' => ∃ d, Step c d ∧ Reach t d c'

variable (M)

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

end ShortNPD
