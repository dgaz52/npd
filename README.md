# NP = D in Lean 4

This repository contains a Lean 4 proof that the class **D** of Adleman and Manders equals **NP**:

> L. Adleman and K. Manders, *Diophantine complexity*, 17th Annual Symposium on Foundations of
> Computer Science (FOCS 1976), 81–88, doi:10.1109/SFCS.1976.24.

**Theorem.** A set `L ⊆ ℕ` is accepted by a nondeterministic Turing machine in polynomial time if and
only if there is one integer polynomial `F(x, w₁, …, w_k)` and a polynomial `p` such that

```
x ∈ L  ⟺  F(x, w) = 0 for some w ∈ ℕ^k with every w_i < 2^{p(ℓ(x))},
```

where `ℓ(x)` is the binary length of `x`.

```lean
theorem ShortNPD.np_eq_d (L : Set ℕ) : ShortNPD.InNP L ↔ ShortNPD.InD L
```

The theorem depends on the axioms `propext`, `Quot.sound` and `Classical.choice` only.

The inclusion D ⊆ NP is the easy direction. NP ⊆ D was asked by Adleman and Manders in 1976 and was
first proved by J. Yu (hexagon:2612.00279, 2026). This development follows a different, shorter
argument. It is independent of Yu's Lean code.

## Layout

| Path | Content |
| --- | --- |
| `Challenge.lean` | The statement, with the definitions it needs. Imports Mathlib only. The proof is `sorry`. |
| `Solution.lean` | The same statement, proved. |
| `comparator.json` | Comparator configuration relating the two. |
| `ShortNPD/` | The proof (18 modules, about 6,000 lines). |
| `formalization.yaml` | Metadata: sources, classification, how the proof was produced. |

Every Lean file uses the Lean module system. The library `ShortNPD` is built by glob (there is no
root file). The Lean 4.36 port updates polynomial coefficient notation in two proof modules.
The statement and definitions are unchanged.

## Definitions

- `InNP L`: there are a nondeterministic Turing machine `M` with one two-way infinite tape and a
  polynomial `p` such that `x ∈ L` exactly when some run of `M` on the binary digits of `x` is in the
  accepting state after at most `p(ℓ(x))` steps. One-tape machines define the usual class NP, since
  a multi-tape machine is simulated with quadratic overhead.
- `InD L`: the definition of [AM76] for sets of natural numbers. The witnesses are natural numbers
  bounded by `2^{p(ℓ(x))}`, i.e. of polynomial binary length.

## Outline of the proof

**NP ⊆ D** (`Basic` to `Main`).

1. **Budgeted equations** (`Basic`, `Family`). This is a calculus of polynomial equations with a
   size budget. The length of the witnesses is kept outside the equation by the bound in `InD`, so
   no growth condition is needed inside it.
2. **Powers** (`PowGadget`). The graph of `y = g^e` is described by Pell equations
   (`Mathlib.NumberTheory.PellMatiyasevic`).
3. **Logarithms** (`LogSeq`, `LogPure`, `CenGadget`). Legendre-type rational approximations to the
   logarithm, built from a three-term recurrence and central coefficients of `((X+a)(X+c))^n`. They
   give `(1 + B)^T` modulo `B^k` for `T` of polynomially many bits.
4. **Binomial coefficients** (`BinPure`, `BinGadget`). `C(T, U)` for huge `T` and small `U`.
5. **Bitwise inclusion** (`Bits`, `InclPure`, `Incl2`, `InclGadget`). One polynomial tests whether
   the binary digits of `a` are among those of `b`, through binomial coefficients modulo the
   primes between `U` and `2U`.
6. **Turing machines** (`Tableau`, `Main`). An accepting run is written as bitwise inclusions and
   linear equations between numbers. The chosen transition is written into the head cell, so the
   three-cell windows determine the computation.

**D ⊆ NP** (`Sweep`, `Monom`, `Equal`). The machine guesses the witnesses digit by digit and keeps all
monomials of bounded degree in the running values on the tape. Each step updates them by a fixed
linear map, which one sweep of a finite automaton with carries performs. The equation `F(x, w) = 0`
and the bounds become linear conditions on these monomials. No multiplication is ever performed.

## What is not formalized

The informal note this follows also gives explicit sizes: witnesses of about `ℓ(x)^8` bits for
inclusion, and `t^16` bits for one-tape time `t`. It also proves soundness over all of `ℤ` (not
only over `ℕ`) and Diophantine definitions of `C(T, U)` and `U!`. These are not part of the Lean
theorem. The Lean theorem is exactly the statement above.

## Building

```
lake exe cache get   # optional: Mathlib build cache
lake build
```

Toolchain: `leanprover/lean4:v4.36.0`. Dependencies, pinned in `lake-manifest.json`:

- Mathlib, <https://github.com/leanprover-community/mathlib4>, commit
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`;
- Mathlib's own dependencies at the commits of Mathlib's manifest.

To check the axioms: `#print axioms ShortNPD.np_eq_d` in a file importing `Solution`.

## Checking the statement and proof

On Linux with bubblewrap installed, run the following commands from the repository root.

```sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
bash scripts/verify-comparator.sh
```

The last command compares `ShortNPD.np_eq_d` in the challenge and solution with Lake Comparator,
NanoDa and con-ron. The challenge deliberately leaves its proof open.

## Licence

This repository is released under the Apache License 2.0; see `LICENSE`. It depends, through Lake,
on Mathlib (Apache-2.0).
