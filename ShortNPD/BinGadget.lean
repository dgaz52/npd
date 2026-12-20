/-
The gadget for binomial coefficients `C(T, U)`, `T` huge, `U` small.
-/
module

public import ShortNPD.CenGadget
public import ShortNPD.BinPure
public import Mathlib.Data.Nat.Size

@[expose] public section

namespace ShortNPD
namespace Sh
variable {𝔽 : Fam}

/-- Variables: `n a b L p p' q q'`. -/
theorem ldcVar {val : 𝔽.A → Fin 8 → ℕ}
    (h : ∀ x, LDc (val x 0) (val x 1) (val x 2) (val x 3) (val x 4) (val x 5) (val x 6) (val x 7))
    (hb : ∀ x, 0 < val x 2)
    (hn : Po 𝔽 (fun x => val x 0)) (ha : Ex 𝔽 (fun x => val x 1)) (hb2 : Ex 𝔽 (fun x => val x 2))
    (hL : Ex 𝔽 (fun x => val x 3)) (hp : Ex 𝔽 (fun x => val x 4)) :
    Sh 𝔽 (fun v => LDc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) val := by
  let W : Fin 1 → 𝔽.A → ℕ := ![fun x => val x 2 ^ (2 * val x 0 + 1)]
  have hW : ∀ k, Ex 𝔽 (W k) := by
    intro k
    fin_cases k
    show Ex 𝔽 (fun x => val x 2 ^ (2 * val x 0 + 1))
    szb
  let VAL : 𝔽.A → Fin 8 ⊕ Fin 1 → ℕ := fun x => Sum.elim (val x) (fun k => W k x)
  have c1 : Sh 𝔽 (fun v => v (Sum.inl 4) = ShortNPD.cen (v (Sum.inl 1))
      (v (Sum.inl 1) + v (Sum.inl 2)) (v (Sum.inl 0) + 1)) VAL :=
    Sh.cen (by isn) (by isn) (by isn) (by isn) (fun x => (h x).1) ha
      (by show Ex 𝔽 (fun x => val x 1 + val x 2); szb) (by show Po 𝔽 (fun x => val x 0 + 1); szb)
  have c2 : Sh 𝔽 (fun v => v (Sum.inl 5) = ShortNPD.cen (v (Sum.inl 1))
      (v (Sum.inl 1) + v (Sum.inl 2)) (v (Sum.inl 0))) VAL :=
    Sh.cen (by isn) (by isn) (by isn) (by isn) (fun x => (h x).2.1) ha
      (by show Ex 𝔽 (fun x => val x 1 + val x 2); szb) hn
  have c3 : Sh 𝔽 (fun v => v (Sum.inr 0) = v (Sum.inl 2) ^ (2 * v (Sum.inl 0) + 1)) VAL :=
    Sh.pow (by isn) (by isn) (by isn) hb (fun x => rfl) hb2
      (by show Po 𝔽 (fun x => 2 * val x 0 + 1); szb)
  have c4 : Sh 𝔽 (fun v => (v (Sum.inl 0) + 1) * (v (Sum.inl 5) * v (Sum.inl 6)) =
      (v (Sum.inl 0) + 1) * (v (Sum.inl 4) * v (Sum.inl 7)) +
        2 * v (Sum.inl 3) * v (Sum.inr 0)) VAL :=
    Sh.eq (by isn) (by isn) (fun x => (h x).2.2.1)
  have c5 : Sh 𝔽 (fun v => v (Sum.inl 1) * v (Sum.inl 6) ≤
      v (Sum.inl 2) * v (Sum.inl 3) * v (Sum.inl 4)) VAL :=
    Sh.le (by isn) (by isn) (fun x => (h x).2.2.2)
      (by show Ex 𝔽 (fun x => val x 2 * val x 3 * val x 4); szb)
  refine (Sh.ex W hW (c1.and (c2.and (c3.and (c4.and c5))))).mono ?_
  rintro v ⟨w, e1, e2, e3, e4, e5⟩
  simp only [Sum.elim_inl, Sum.elim_inr] at e1 e2 e3 e4 e5
  rw [e3] at e4
  exact ⟨e1, e2, e4, e5⟩

theorem ldc {ι : Type} {val : 𝔽.A → ι → ℕ} {n a b L p p' q q' : (ι → ℕ) → ℕ} (in_ : IsN n)
    (ia : IsN a) (ib : IsN b) (iL : IsN L) (ip : IsN p) (ip' : IsN p') (iq : IsN q) (iq' : IsN q')
    (h : ∀ x, LDc (n (val x)) (a (val x)) (b (val x)) (L (val x)) (p (val x)) (p' (val x))
      (q (val x)) (q' (val x)))
    (hb : ∀ x, 0 < b (val x))
    (hn : Po 𝔽 (fun x => n (val x))) (ha : Ex 𝔽 (fun x => a (val x)))
    (hb2 : Ex 𝔽 (fun x => b (val x)))
    (hL : Ex 𝔽 (fun x => L (val x))) (hp : Ex 𝔽 (fun x => p (val x))) :
    Sh 𝔽 (fun v => LDc (n v) (a v) (b v) (L v) (p v) (p' v) (q v) (q' v)) val :=
  Sh.subst ![n, a, b, L, p, p', q, q'] (by intro k; fin_cases k <;> assumption)
    (ldcVar h hb hn ha hb2 hL hp)

/-- `x = C(T, U)` and `e ≡ ∑_{j ≤ U} C(T, j)` modulo `Q`. -/
def Bin (T U Q x e : ℕ) : Prop :=
  0 < T ∧ 0 < Q ∧ x = T.choose U ∧ e ≡ ∑ j ∈ Finset.range (U + 1), T.choose j [MOD Q]

/-- Variables: `T U Q x e`. -/
theorem binVar {val : 𝔽.A → Fin 5 → ℕ}
    (h : ∀ x, Bin (val x 0) (val x 1) (val x 2) (val x 3) (val x 4)) (hU : ∀ x, 0 < val x 1)
    (bT : Ex 𝔽 (fun x => val x 0)) (bU : Po 𝔽 (fun x => val x 1)) (bQ : Ex 𝔽 (fun x => val x 2))
    (be : Ex 𝔽 (fun x => val x 4)) :
    Sh 𝔽 (fun v => Bin (v 0) (v 1) (v 2) (v 3) (v 4)) val := by
  let t : 𝔽.A → ℕ := fun x => Nat.size (val x 1)
  let n : 𝔽.A → ℕ := fun x => 2 ^ t x - 1
  have hn : ∀ x, n x + 1 = 2 ^ t x := fun x => by
    have : 0 < 2 ^ t x := by positivity
    show 2 ^ t x - 1 + 1 = 2 ^ t x
    omega
  have hUn : ∀ x, val x 1 ≤ n x + 1 := fun x => by rw [hn]; exact (Nat.lt_size_self _).le
  have hn2 : ∀ x, n x + 1 ≤ 2 * val x 1 := by
    intro x
    rw [hn]
    obtain ⟨k, hk⟩ : ∃ k, Nat.size (val x 1) = k + 1 :=
      ⟨Nat.size (val x 1) - 1, by have := Nat.size_pos.mpr (hU x); omega⟩
    have : 2 ^ k ≤ val x 1 := Nat.lt_size.mp (by omega)
    show 2 ^ Nat.size (val x 1) ≤ _
    rw [hk, pow_succ]; omega
  have ht : ∀ x, t x ≤ val x 1 := fun x => Nat.size_le.mpr Nat.lt_two_pow_self
  have hc := fun x => bin_complete (n := n x) (Q := val x 2) (T := val x 0) (U := val x 1) (hn x)
    (h x).2.1 (h x).1 (hUn x) (hU x)
  choose b p p' q q' P P' r r' hb hcop hbB hb0 hbD hl1 hl2 hm hq hq' hr hr' using hc
  -- sizes
  have bn : Po 𝔽 n := (Po.mul (Po.const 2) bU).mono fun x => by have := hn2 x; omega
  have bt : Po 𝔽 t := bU.mono ht
  have bg : Ex 𝔽 (fun x => gP (n x) (val x 2) (val x 0)) := by
    show Ex 𝔽 (fun x => 2 * val x 2 * (val x 0 + (n x + 1)))
    szb
  have bGm : Ex 𝔽 (fun x => gP (n x) (val x 2) (val x 0) ^ (n x + 1)) := by szb
  have bB : Ex 𝔽 (fun x => BP (n x) (val x 2) (val x 0)) := by
    show Ex 𝔽 (fun x => gP (n x) (val x 2) (val x 0) ^ (n x + 1) + 1)
    szb
  have bBU : Ex 𝔽 (fun x => BP (n x) (val x 2) (val x 0) ^ val x 1) := by szb
  have bD : Ex 𝔽 (fun x => DP (n x) (val x 2) (val x 0) (val x 1)) := by
    show Ex 𝔽 (fun x => BP (n x) (val x 2) (val x 0) ^ val x 1 * BP (n x) (val x 2) (val x 0))
    szb
  have bl : Ex 𝔽 (fun x => lP (n x)) := by
    show Ex 𝔽 (fun x => (n x + 1) ^ (n x + 1))
    szb
  have bDp : Ex 𝔽 (fun x => DP (n x) (val x 2) (val x 0) (val x 1) ^ (2 * n x + 6)) := by szb
  have ba : Ex 𝔽 (fun x => aP (n x) (val x 2) (val x 0) (val x 1)) := by
    show Ex 𝔽 (fun x => DP (n x) (val x 2) (val x 0) (val x 1) ^ (2 * n x + 6) + 1)
    szb
  have bL : Ex 𝔽 (fun x => (n x + 1).factorial) := bl.mono fun x => Nat.factorial_le_pow _
  have bb : Ex 𝔽 b := bD.mono fun x => by have := hbD x; omega
  have bcen : ∀ (f : 𝔽.A → ℕ), Ex 𝔽 f → ∀ (k : 𝔽.A → ℕ), Po 𝔽 k → Ex 𝔽 (fun x =>
      ShortNPD.cen (aP (n x) (val x 2) (val x 0) (val x 1))
        (aP (n x) (val x 2) (val x 0) (val x 1) + f x) (k x)) := by
    intro f hf k hk
    refine Ex.mono (g := fun x => ((1 + aP (n x) (val x 2) (val x 0) (val x 1)) *
      (1 + (aP (n x) (val x 2) (val x 0) (val x 1) + f x))) ^ k x) (by szb) fun x => cen_le _ _ _
  have bn1 : Po 𝔽 (fun x => n x + 1) := by szb
  have bp : Ex 𝔽 p := (bcen _ bB _ bn1).mono fun x => (hl1 x).1.le
  have bp' : Ex 𝔽 p' := (bcen _ bB _ bn).mono fun x => (hl1 x).2.1.le
  have bP : Ex 𝔽 P := (bcen _ bb _ bn1).mono fun x => (hl2 x).1.le
  have bP' : Ex 𝔽 P' := (bcen _ bb _ bn).mono fun x => (hl2 x).2.1.le
  have bq : Ex 𝔽 q := Ex.mono ((bB.mul bL).mul bp) hq
  have bq' : Ex 𝔽 q' := Ex.mono (bp'.mul bq) hq'
  have br : Ex 𝔽 r := Ex.mono ((bb.mul bL).mul bP) hr
  have br' : Ex 𝔽 r' := Ex.mono (bP'.mul br) hr'
  -- the last remainder
  let l' : 𝔽.A → ℕ := fun x =>
    ∑ j ∈ Finset.range (val x 1), (val x 0).choose j * BP (n x) (val x 2) (val x 0) ^ j
  have hl' : ∀ x, l' x < BP (n x) (val x 2) (val x 0) ^ val x 1 := fun x =>
    tb_low_lt (h x).1 (T_lt (h x).2.1 (hUn x))
  have hl'2 : ∀ x, 1 + b x = val x 3 * BP (n x) (val x 2) (val x 0) ^ val x 1 + l' x := by
    intro x
    rw [add_comm 1, hb, (h x).2.2.1]
    unfold tb
    rw [Finset.sum_range_succ, add_comm]
  let W : Fin 17 → 𝔽.A → ℕ := ![t, n, fun x => gP (n x) (val x 2) (val x 0) ^ (n x + 1),
    fun x => BP (n x) (val x 2) (val x 0) ^ val x 1, fun x => lP (n x),
    fun x => DP (n x) (val x 2) (val x 0) (val x 1) ^ (2 * n x + 6),
    fun x => (n x + 1).factorial, b, p, p', q, q', P, P', r, r', l']
  have hW : ∀ k, Ex 𝔽 (W k) := by
    intro k
    fin_cases k
    · exact Ex.of_po bt
    · exact Ex.of_po bn
    · exact bGm
    · exact bBU
    · exact bl
    · exact bDp
    · exact bL
    · exact bb
    · exact bp
    · exact bp'
    · exact bq
    · exact bq'
    · exact bP
    · exact bP'
    · exact br
    · exact br'
    · exact bBU.mono fun x => (hl' x).le
  let VAL : 𝔽.A → Fin 5 ⊕ Fin 17 → ℕ := fun x => Sum.elim (val x) (fun k => W k x)
  let T' : (Fin 5 ⊕ Fin 17 → ℕ) → ℕ := fun v => v (Sum.inl 0)
  let U' : (Fin 5 ⊕ Fin 17 → ℕ) → ℕ := fun v => v (Sum.inl 1)
  let Q' : (Fin 5 ⊕ Fin 17 → ℕ) → ℕ := fun v => v (Sum.inl 2)
  let n' : (Fin 5 ⊕ Fin 17 → ℕ) → ℕ := fun v => v (Sum.inr 1)
  let g' : (Fin 5 ⊕ Fin 17 → ℕ) → ℕ := fun v => 2 * Q' v * (T' v + (n' v + 1))
  let B' : (Fin 5 ⊕ Fin 17 → ℕ) → ℕ := fun v => v (Sum.inr 2) + 1
  let D' : (Fin 5 ⊕ Fin 17 → ℕ) → ℕ := fun v => v (Sum.inr 3) * B' v
  let a' : (Fin 5 ⊕ Fin 17 → ℕ) → ℕ := fun v => v (Sum.inr 5) + 1
  have iT : IsN T' := by isn
  have iU : IsN U' := by isn
  have iQ : IsN Q' := by isn
  have inn : IsN n' := by isn
  have ig : IsN g' := ((IsN.const 2).mul iQ).mul (iT.add (inn.add (IsN.const 1)))
  have iB : IsN B' := (IsN.var _).add (IsN.const 1)
  have iD : IsN D' := (IsN.var _).mul iB
  have ia : IsN a' := (IsN.var _).add (IsN.const 1)
  have c1 : Sh 𝔽 (fun v => n' v + 1 = 2 ^ v (Sum.inr 0)) VAL :=
    Sh.pow (IsN.const 2) (IsN.var _) (inn.add (IsN.const 1)) (fun x => by norm_num) hn
      (Ex.const 2) bt
  have c2 : Sh 𝔽 (fun v => v (Sum.inr 2) = g' v ^ (n' v + 1)) VAL :=
    Sh.pow ig (inn.add (IsN.const 1)) (IsN.var _)
      (fun x => lt_of_lt_of_le (by omega) (gP_ge (n := n x) (T := val x 0) (h x).2.1))
      (fun x => rfl) bg bn1
  have c3 : Sh 𝔽 (fun v => v (Sum.inr 3) = B' v ^ U' v) VAL :=
    Sh.pow iB iU (IsN.var _) (fun x => Nat.succ_pos _) (fun x => rfl) bB bU
  have c4 : Sh 𝔽 (fun v => v (Sum.inr 4) = (n' v + 1) ^ (n' v + 1)) VAL :=
    Sh.pow (inn.add (IsN.const 1)) (inn.add (IsN.const 1)) (IsN.var _) (fun x => Nat.succ_pos _)
      (fun x => rfl) (Ex.of_po bn1) bn1
  have hDpos : ∀ x, 0 < DP (n x) (val x 2) (val x 0) (val x 1) := fun x =>
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
  have c5 : Sh 𝔽 (fun v => v (Sum.inr 5) = D' v ^ (2 * n' v + 6)) VAL :=
    Sh.pow iD (((IsN.const 2).mul inn).add (IsN.const 6)) (IsN.var _) hDpos (fun x => rfl) bD
      (by show Po 𝔽 (fun x => 2 * n x + 6); szb)
  have c6 : Sh 𝔽 (fun v => U' v ≤ n' v + 1) VAL :=
    Sh.le iU (inn.add (IsN.const 1)) hUn (Ex.of_po bn1)
  have c7 : Sh 𝔽 (fun v => 0 < T' v) VAL := Sh.pos iT (fun x => (h x).1) bT
  have c8 : Sh 𝔽 (fun v => 0 < Q' v) VAL := Sh.pos iQ (fun x => (h x).2.1) bQ
  have c10 : Sh 𝔽 (fun v => v (Sum.inr 6) ≤ v (Sum.inr 4)) VAL :=
    Sh.le (IsN.var _) (IsN.var _) (fun x => Nat.factorial_le_pow _) bl
  have c11 : Sh 𝔽 (fun v => Nat.Coprime (v (Sum.inr 6)) (B' v)) VAL :=
    Sh.coprime (IsN.var _) iB hcop (fun x => Nat.factorial_pos _) (fun x => Nat.succ_pos _) bL bB
  have c12 : Sh 𝔽 (fun v => v (Sum.inr 7) ≡ 0 [MOD B' v]) VAL :=
    Sh.modEq (IsN.var _) (IsN.const 0) iB hbB bb (Ex.const 0)
  have c13 : Sh 𝔽 (fun v => 0 < v (Sum.inr 7)) VAL := Sh.pos (IsN.var _) hb0 bb
  have c14 : Sh 𝔽 (fun v => 1 + v (Sum.inr 7) < D' v) VAL :=
    Sh.lt ((IsN.const 1).add (IsN.var _)) iD hbD bD
  have c15 : Sh 𝔽 (fun v => LDc (n' v) (a' v) (B' v) (v (Sum.inr 6)) (v (Sum.inr 8))
      (v (Sum.inr 9)) (v (Sum.inr 10)) (v (Sum.inr 11))) VAL :=
    Sh.ldc inn ia iB (IsN.var _) (IsN.var _) (IsN.var _) (IsN.var _) (IsN.var _) hl1
      (fun x => Nat.succ_pos _) bn ba bB bL bp
  have c16 : Sh 𝔽 (fun v => LDc (n' v) (a' v) (v (Sum.inr 7)) (v (Sum.inr 6)) (v (Sum.inr 12))
      (v (Sum.inr 13)) (v (Sum.inr 14)) (v (Sum.inr 15))) VAL :=
    Sh.ldc inn ia (IsN.var _) (IsN.var _) (IsN.var _) (IsN.var _) (IsN.var _) (IsN.var _) hl2
      hb0 bn ba bb bL bP
  have c17 : Sh 𝔽 (fun v => v (Sum.inr 14) * v (Sum.inr 8) ≡
      T' v * (v (Sum.inr 10) * v (Sum.inr 12)) [MOD D' v]) VAL :=
    Sh.modEq ((IsN.var _).mul (IsN.var _)) (iT.mul ((IsN.var _).mul (IsN.var _))) iD hm
      (by show Ex 𝔽 (fun x => r x * p x); szb)
      (by show Ex 𝔽 (fun x => val x 0 * (q x * P x)); szb)
  have c18 : Sh 𝔽 (fun v => 1 + v (Sum.inr 7) = v (Sum.inl 3) * v (Sum.inr 3) + v (Sum.inr 16))
      VAL := Sh.eq ((IsN.const 1).add (IsN.var _)) (((IsN.var _).mul (IsN.var _)).add (IsN.var _))
        hl'2
  have c19 : Sh 𝔽 (fun v => v (Sum.inr 16) < v (Sum.inr 3)) VAL :=
    Sh.lt (IsN.var _) (IsN.var _) hl' bBU
  have c20 : Sh 𝔽 (fun v => v (Sum.inl 4) ≡ 1 + v (Sum.inr 7) [MOD Q' v]) VAL :=
    Sh.modEq (IsN.var _) ((IsN.const 1).add (IsN.var _)) iQ (fun x => by
      show val x 4 ≡ 1 + b x [MOD val x 2]
      rw [add_comm 1, hb]
      exact (h x).2.2.2.trans (tb_mod BP_mod).symm) be
      (by show Ex 𝔽 (fun x => 1 + b x); szb)
  refine (Sh.ex W hW (c1.and (c2.and (c3.and (c4.and (c5.and (c6.and (c7.and (c8.and (c10.and
    (c11.and (c12.and (c13.and (c14.and (c15.and (c16.and (c17.and (c18.and (c19.and
      c20))))))))))))))))))).mono ?_
  rintro v ⟨w, e1, e2, e3, e4, e5, e6, e7, e8, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20⟩
  simp only [Sum.elim_inl, Sum.elim_inr, n', g', B', D', a', T', U', Q'] at *
  have hB : w 2 + 1 = BP (w 1) (v 2) (v 0) := by rw [e2]; rfl
  have hD : w 3 * (w 2 + 1) = DP (w 1) (v 2) (v 0) (v 1) := by rw [e3, hB]; rfl
  have hA : w 5 + 1 = aP (w 1) (v 2) (v 0) (v 1) := by rw [e5, hD]; rfl
  rw [hB] at e11 e12 e3
  rw [hD] at e14 e17
  rw [hA] at e15 e16
  rw [hB] at e15
  rw [e4] at e10
  have key := bin_sound e1 e8 e7 e6 e10 e11 e12 e13 e14 e15 e16 e17
  refine ⟨e7, e8, ?_, ?_⟩
  · rw [key, e3] at e18
    rw [e3] at e19
    exact tb_digit e7 (T_lt e8 e6) e19 e18
  · rw [key] at e20
    exact e20.trans (tb_mod BP_mod)

theorem bin {ι : Type} {val : 𝔽.A → ι → ℕ} {T U Q y e : (ι → ℕ) → ℕ} (iT : IsN T) (iU : IsN U)
    (iQ : IsN Q) (iy : IsN y) (ie : IsN e)
    (h : ∀ x, Bin (T (val x)) (U (val x)) (Q (val x)) (y (val x)) (e (val x)))
    (hU : ∀ x, 0 < U (val x))
    (bT : Ex 𝔽 (fun x => T (val x))) (bU : Po 𝔽 (fun x => U (val x)))
    (bQ : Ex 𝔽 (fun x => Q (val x))) (be : Ex 𝔽 (fun x => e (val x))) :
    Sh 𝔽 (fun v => Bin (T v) (U v) (Q v) (y v) (e v)) val :=
  Sh.subst ![T, U, Q, y, e] (by intro k; fin_cases k <;> assumption) (binVar h hU bT bU bQ be)

end Sh
end ShortNPD
