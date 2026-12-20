module

public import ShortNPD.Equal

public section

/-!
# NP = D: the proved theorem

The statement is the one in `Challenge.lean`, with the same name and the same type. The
definitions `ShortNPD.NTM`, `inp`, `NTM.Cfg`, `NTM.Cfg.app`, `NTM.Step`, `NTM.Reach`, `NTM.init`,
`NTM.Accepts`, `InNP` and `InD` used in it come from `ShortNPD.Machine`, where they are declared
exactly as in `Challenge.lean`. The proof is `ShortNPD.np_eq_d_proved`.
-/

/-- **NP = D** [Adleman–Manders 1976]. A set of natural numbers is in NP exactly when it is in D. -/
theorem ShortNPD.np_eq_d (L : Set ℕ) : ShortNPD.InNP L ↔ ShortNPD.InD L :=
  ShortNPD.np_eq_d_proved L
