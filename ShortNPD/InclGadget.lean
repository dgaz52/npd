/-
The gadget for bitwise inclusion.
-/
module

public import ShortNPD.BinGadget
public import ShortNPD.Incl2

@[expose] public section

namespace ShortNPD
namespace Sh
variable {𝔽 : Fam}

theorem sumC {ι : Type} {val : 𝔽.A → ι → ℕ} {w2 MK PK HW G τ Y : (ι → ℕ) → ℕ} (i1 : IsN w2)
    (i2 : IsN MK) (i3 : IsN PK) (i4 : IsN HW) (i5 : IsN G) (i6 : IsN τ) (i7 : IsN Y)
    (h : ∀ x, SumC (w2 (val x)) (MK (val x)) (PK (val x)) (HW (val x)) (G (val x)) (τ (val x))
      (Y (val x)))
    (b1 : Ex 𝔽 (fun x => w2 (val x))) (b2 : Ex 𝔽 (fun x => MK (val x)))
    (b3 : Ex 𝔽 (fun x => PK (val x))) (b4 : Ex 𝔽 (fun x => HW (val x)))
    (b5 : Ex 𝔽 (fun x => G (val x))) (b6 : Ex 𝔽 (fun x => τ (val x))) :
    Sh 𝔽 (fun v => SumC (w2 v) (MK v) (PK v) (HW v) (G v) (τ v) (Y v)) val := by
  have b7 : Ex 𝔽 (fun x => Y (val x)) := b2.mono fun x => (h x).2.1.le
  have c1 : Sh 𝔽 (fun v => Y v * PK v ≡ G v * (HW v * MK v) [MOD MK v * MK v]) val :=
    Sh.modEq (i7.mul i3) (i5.mul (i4.mul i2)) (i2.mul i2) (fun x => (h x).1) (b7.mul b3)
      (b5.mul (b4.mul b2))
  have c2 : Sh 𝔽 (fun v => Y v < MK v) val := Sh.lt i7 i2 (fun x => (h x).2.1) b2
  have c3 : Sh 𝔽 (fun v => w2 v * Y v ≤ τ v * MK v) val :=
    Sh.le (i1.mul i7) (i6.mul i2) (fun x => (h x).2.2.1) (b6.mul b2)
  have c4 : Sh 𝔽 (fun v => τ v * MK v < w2 v * Y v + MK v) val :=
    Sh.lt (i6.mul i2) ((i1.mul i7).add i2) (fun x => (h x).2.2.2) ((b1.mul b7).add b2)
  exact c1.and (c2.and (c3.and c4))

theorem subVar {val : 𝔽.A → Fin 2 → ℕ} (h : ∀ x, Sub (val x 0) (val x 1))
    (b0 : Ex 𝔽 (fun x => val x 0)) (b1 : Ex 𝔽 (fun x => val x 1)) :
    Sh 𝔽 (fun v => Sub (v 0) (v 1)) val := by
  obtain ⟨n, bn, hna, hnb⟩ : ∃ n : 𝔽.A → ℕ, Po 𝔽 n ∧ (∀ x, val x 0 < 2 ^ n x) ∧
      ∀ x, val x 1 < 2 ^ n x := by
    obtain ⟨p, hp, hp2⟩ := b0
    obtain ⟨q, hq, hq2⟩ := b1
    exact ⟨fun x => p (𝔽.sz x) + q (𝔽.sz x), ⟨_, hp.add hq, fun x => le_rfl⟩,
      fun x => (hp2 x).trans_le (two_pow_le (Nat.le_add_right _ _)),
      fun x => (hq2 x).trans_le (two_pow_le (Nat.le_add_left _ _))⟩
  have hpr := fun x => many_primes (n x)
  choose U s hU hUn hs hcard using hpr
  have bU : Po 𝔽 U := Po.mono (g := fun x => 256 * (2 * n x + 1) ^ 2) (by szb) hUn
  have hc := fun x => incl_complete (hU x) (s x) (hs x) (hcard x) (h x) (hna x) (hnb x)
  choose M T T' H S S' Y1 Y2 Y3 Y4 hM hMle hT hTle hT' hT'le hH0 hHle hSle hS'le hcop hch' hdvd hch
    hH hS hS' hSS s1 s2 s3 s4 using hc
  choose P' hP' using hdvd
  -- sizes
  have bkk : Po 𝔽 (fun x => kk (U x)) := by
    show Po 𝔽 (fun x => 2 * U x * (2 * U x)); szb
  have b2U : Po 𝔽 (fun x => 2 * U x) := by szb
  have eU : Ex 𝔽 U := Ex.of_po bU
  have bM : Ex 𝔽 M := Ex.mono (g := fun x => (2 * U x) ^ U x)
    (Ex.pow (Ex.of_po b2U) bU) hMle
  have bMK : Ex 𝔽 (fun x => M x ^ kk (U x)) := by szb
  have bQ : Ex 𝔽 (fun x => M x ^ kk (U x) * M x ^ kk (U x)) := by szb
  have bT : Ex 𝔽 T := Ex.mono ((Ex.const 2).mul bQ) hTle
  have bT' : Ex 𝔽 T' := Ex.mono ((Ex.const 2).mul bQ) hT'le
  have bP : Ex 𝔽 (fun x => T' x + U x) := by szb
  have bPW : Ex 𝔽 (fun x => (T' x + U x) ^ (2 * U x)) := Ex.pow bP b2U
  have bPK : Ex 𝔽 (fun x => (T' x + U x) ^ kk (U x)) := Ex.pow bP bkk
  have bH : Ex 𝔽 H := Ex.mono (bPW.add ((Ex.const 2).mul bQ)) hHle
  have bHW : Ex 𝔽 (fun x => H x ^ (2 * U x)) := Ex.pow bH b2U
  have bS : Ex 𝔽 S := Ex.mono bQ hSle
  have bS' : Ex 𝔽 S' := Ex.mono bQ hS'le
  have bw2 : Ex 𝔽 (fun x => 2 ^ (2 * U x)) := Ex.two_pow b2U
  have bU1 : Po 𝔽 (fun x => U x + 1) := by szb
  let E : 𝔽.A → ℕ := fun x => ∑ j ∈ Finset.range (U x + 1), (T x).choose j
  have bE : Ex 𝔽 E := by
    refine Ex.mono (g := fun x => (U x + 1) * T x ^ U x) (by szb) fun x => ?_
    have := Finset.sum_le_card_nsmul (Finset.range (U x + 1)) (fun j => (T x).choose j) (T x ^ U x)
      (fun j hj => (Nat.choose_le_pow (T x) j).trans (Nat.pow_le_pow_right (hT x) (by
        rw [Finset.mem_range] at hj; omega)))
    simpa using this
  have bch : Ex 𝔽 (fun x => (T x).choose (U x)) :=
    Ex.mono (g := fun x => T x ^ U x) (by szb) fun x => Nat.choose_le_pow _ _
  have bch' : Ex 𝔽 (fun x => (T' x).choose (U x)) :=
    Ex.mono (g := fun x => T' x ^ U x) (by szb) fun x => Nat.choose_le_pow _ _
  have bUU : Ex 𝔽 (fun x => U x ^ U x) := by szb
  let T0 : 𝔽.A → ℕ := fun x => (U x ^ U x + 1) * (U x * U x) + 1
  have bT0 : Ex 𝔽 T0 := by
    show Ex 𝔽 (fun x => (U x ^ U x + 1) * (U x * U x) + 1)
    szb
  have bTU : Ex 𝔽 (fun x => T0 x ^ U x) := by szb
  have bch0 : Ex 𝔽 (fun x => (T0 x).choose (U x)) :=
    bTU.mono fun x => Nat.choose_le_pow _ _
  have bF : Ex 𝔽 (fun x => (U x).factorial) := bUU.mono fun x => Nat.factorial_le_pow _
  have bt : Ex 𝔽 (fun x => 2 ^ n x - 1) := (Ex.two_pow bn).mono fun x => Nat.sub_le _ _
  have bP' : Ex 𝔽 P' := bP.mono fun x => by
    show P' x ≤ T' x + U x
    rw [hP' x]; exact Nat.le_mul_of_pos_left _ (hM x)
  have U0 : ∀ x, 0 < U x := fun x => by have := hU x; omega
  have hff := fun x => fact_floor (U0 x) (Nat.lt_succ_self ((U x ^ U x + 1) * (U x * U x)))
  let W : Fin 26 → 𝔽.A → ℕ := ![U, n, M, fun x => M x ^ kk (U x), T, T', H, S, S', Y1, Y2, Y3, Y4,
    fun x => 2 ^ (2 * U x), fun x => (T' x + U x) ^ kk (U x), fun x => H x ^ (2 * U x),
    fun x => (T' x + U x) ^ (2 * U x), fun x => 2 ^ n x - 1, E, fun x => (T x).choose (U x),
    fun x => (T' x).choose (U x), fun x => U x ^ U x, fun x => (U x).factorial,
    fun x => (T0 x).choose (U x), fun x => T0 x ^ U x, P']
  have hW : ∀ k, Ex 𝔽 (W k) := by
    intro k
    fin_cases k
    · exact eU
    · exact Ex.of_po bn
    · exact bM
    · exact bMK
    · exact bT
    · exact bT'
    · exact bH
    · exact bS
    · exact bS'
    · exact bMK.mono fun x => (s1 x).2.1.le
    · exact bMK.mono fun x => (s2 x).2.1.le
    · exact bMK.mono fun x => (s3 x).2.1.le
    · exact bMK.mono fun x => (s4 x).2.1.le
    · exact bw2
    · exact bPK
    · exact bHW
    · exact bPW
    · exact bt
    · exact bE
    · exact bch
    · exact bch'
    · exact bUU
    · exact bF
    · exact bch0
    · exact bTU
    · exact bP'
  let VAL : 𝔽.A → Fin 2 ⊕ Fin 26 → ℕ := fun x => Sum.elim (val x) (fun k => W k x)
  let u : Fin 26 → (Fin 2 ⊕ Fin 26 → ℕ) → ℕ := fun k v => v (Sum.inr k)
  have iu : ∀ k, IsN (u k) := fun k => IsN.var _
  have ic : ∀ c, IsN (fun _ : Fin 2 ⊕ Fin 26 → ℕ => c) := fun c => IsN.const c
  let Q : (Fin 2 ⊕ Fin 26 → ℕ) → ℕ := fun v => u 3 v * u 3 v
  have iQ : IsN Q := (iu 3).mul (iu 3)
  let P : (Fin 2 ⊕ Fin 26 → ℕ) → ℕ := fun v => u 5 v + u 0 v
  have iP : IsN P := (iu 5).add (iu 0)
  let V2 : (Fin 2 ⊕ Fin 26 → ℕ) → ℕ := fun v => 2 * u 0 v
  have iV2 : IsN V2 := (ic 2).mul (iu 0)
  let T0' : (Fin 2 ⊕ Fin 26 → ℕ) → ℕ := fun v => (u 21 v + 1) * (u 0 v * u 0 v) + 1
  have iT0' : IsN T0' := (((iu 21).add (ic 1)).mul ((iu 0).mul (iu 0))).add (ic 1)
  have d1 : Sh 𝔽 (fun v => 2 ≤ u 0 v) VAL := Sh.le (ic 2) (iu 0) hU eU
  have d2 : Sh 𝔽 (fun v => u 13 v = 2 ^ V2 v) VAL :=
    Sh.pow (ic 2) iV2 (iu 13) (fun x => by norm_num) (fun x => rfl) (Ex.const 2) b2U
  have d3 : Sh 𝔽 (fun v => u 3 v = u 2 v ^ (V2 v * V2 v)) VAL :=
    Sh.pow (iu 2) (iV2.mul iV2) (iu 3) hM (fun x => rfl) bM bkk
  have d4 : Sh 𝔽 (fun v => u 14 v = P v ^ (V2 v * V2 v)) VAL :=
    Sh.pow iP (iV2.mul iV2) (iu 14) (fun x => Nat.add_pos_right _ (U0 x)) (fun x => rfl) bP bkk
  have d5 : Sh 𝔽 (fun v => u 16 v = P v ^ V2 v) VAL :=
    Sh.pow iP iV2 (iu 16) (fun x => Nat.add_pos_right _ (U0 x)) (fun x => rfl) bP b2U
  have d6 : Sh 𝔽 (fun v => 2 * u 6 v + 1 ≡ u 16 v [MOD Q v]) VAL :=
    Sh.modEq (((ic 2).mul (iu 6)).add (ic 1)) (iu 16) iQ hH
      (((Ex.const 2).mul bH).add (Ex.const 1)) bPW
  have d7 : Sh 𝔽 (fun v => u 15 v = u 6 v ^ V2 v) VAL :=
    Sh.pow (iu 6) iV2 (iu 15) hH0 (fun x => rfl) bH b2U
  have d8 : Sh 𝔽 (fun v => u 17 v + 1 = 2 ^ u 1 v) VAL :=
    Sh.pow (ic 2) (iu 1) ((iu 17).add (ic 1)) (fun x => by norm_num) (fun x => by
      show 2 ^ n x - 1 + 1 = 2 ^ n x
      have : 0 < 2 ^ n x := by positivity
      omega) (Ex.const 2) bn
  have d9 : Sh 𝔽 (fun v => u 21 v = u 0 v ^ u 0 v) VAL :=
    Sh.pow (iu 0) (iu 0) (iu 21) U0 (fun x => rfl) eU bU
  have d10 : Sh 𝔽 (fun v => Bin (T0' v) (u 0 v) 1 (u 23 v) 0) VAL :=
    Sh.bin iT0' (iu 0) (ic 1) (iu 23) (ic 0)
      (fun x => ⟨Nat.succ_pos _, Nat.one_pos, rfl, Nat.modEq_one⟩) U0 bT0 bU (Ex.const 1)
      (Ex.const 0)
  have d11 : Sh 𝔽 (fun v => u 24 v = T0' v ^ u 0 v) VAL :=
    Sh.pow iT0' (iu 0) (iu 24) (fun x => Nat.succ_pos _) (fun x => rfl) bT0 bU
  have d12 : Sh 𝔽 (fun v => u 23 v * u 22 v ≤ u 24 v) VAL :=
    Sh.le ((iu 23).mul (iu 22)) (iu 24) (fun x => (hff x).1) bTU
  have d13 : Sh 𝔽 (fun v => u 24 v < u 23 v * (u 22 v + 1)) VAL :=
    Sh.lt (iu 24) ((iu 23).mul ((iu 22).add (ic 1))) (fun x => (hff x).2)
      (bch0.mul (bF.add (Ex.const 1)))
  have d14 : Sh 𝔽 (fun v => Nat.Coprime (u 2 v) (u 22 v)) VAL :=
    Sh.coprime (iu 2) (iu 22) hcop hM (fun x => Nat.factorial_pos _) bM bF
  have d15 : Sh 𝔽 (fun v => 0 < u 2 v) VAL := Sh.pos (iu 2) hM bM
  have d16 : Sh 𝔽 (fun v => Bin (u 5 v) (u 0 v) 1 (u 20 v) 0) VAL :=
    Sh.bin (iu 5) (iu 0) (ic 1) (iu 20) (ic 0)
      (fun x => ⟨hT' x, Nat.one_pos, rfl, Nat.modEq_one⟩) U0 bT' bU (Ex.const 1) (Ex.const 0)
  have d17 : Sh 𝔽 (fun v => u 20 v ≡ 0 [MOD Q v]) VAL :=
    Sh.modEq (iu 20) (ic 0) iQ hch' bch' (Ex.const 0)
  have d18 : Sh 𝔽 (fun v => P v = u 2 v * u 25 v) VAL := Sh.eq iP ((iu 2).mul (iu 25)) hP'
  have d19 : Sh 𝔽 (fun v => Bin (u 4 v) (u 0 v) (Q v) (u 19 v) (u 18 v)) VAL :=
    Sh.bin (iu 4) (iu 0) iQ (iu 19) (iu 18)
      (fun x => ⟨hT x, Nat.mul_pos (Nat.pow_pos (hM x)) (Nat.pow_pos (hM x)), rfl, rfl⟩) U0 bT bU bQ
      bE
  have d20 : Sh 𝔽 (fun v => u 19 v ≡ 0 [MOD Q v]) VAL :=
    Sh.modEq (iu 19) (ic 0) iQ hch bch (Ex.const 0)
  have d21 : Sh 𝔽 (fun v => SumC (u 13 v) (u 3 v) (u 14 v) (u 15 v) 1 (u 1 v) (u 9 v)) VAL :=
    Sh.sumC (iu 13) (iu 3) (iu 14) (iu 15) (ic 1) (iu 1) (iu 9) s1 bw2 bMK bPK bHW (Ex.const 1)
      (Ex.of_po bn)
  have d22 : Sh 𝔽 (fun v => SumC (u 13 v) (u 3 v) (u 14 v) (u 15 v) (u 18 v) (u 17 v) (u 10 v)) VAL :=
    Sh.sumC (iu 13) (iu 3) (iu 14) (iu 15) (iu 18) (iu 17) (iu 10) s2 bw2 bMK bPK bHW bE bt
  have d23 : Sh 𝔽 (fun v => SumC (u 13 v) (u 3 v) (u 14 v) (u 15 v) (u 7 v * u 18 v)
      (v (Sum.inl 0)) (u 11 v)) VAL :=
    Sh.sumC (iu 13) (iu 3) (iu 14) (iu 15) ((iu 7).mul (iu 18)) (IsN.var _) (iu 11) s3 bw2 bMK bPK
      bHW (bS.mul bE) b0
  have d24 : Sh 𝔽 (fun v => SumC (u 13 v) (u 3 v) (u 14 v) (u 15 v) (u 8 v * u 18 v)
      (v (Sum.inl 1)) (u 12 v)) VAL :=
    Sh.sumC (iu 13) (iu 3) (iu 14) (iu 15) ((iu 8).mul (iu 18)) (IsN.var _) (iu 12) s4 bw2 bMK bPK
      bHW (bS'.mul bE) b1
  have d25 : Sh 𝔽 (fun v => u 7 v * u 7 v ≡ u 7 v [MOD Q v]) VAL :=
    Sh.modEq ((iu 7).mul (iu 7)) (iu 7) iQ hS (bS.mul bS) bS
  have d26 : Sh 𝔽 (fun v => u 8 v * u 8 v ≡ u 8 v [MOD Q v]) VAL :=
    Sh.modEq ((iu 8).mul (iu 8)) (iu 8) iQ hS' (bS'.mul bS') bS'
  have d27 : Sh 𝔽 (fun v => u 7 v * u 8 v ≡ u 7 v [MOD Q v]) VAL :=
    Sh.modEq ((iu 7).mul (iu 8)) (iu 7) iQ hSS (bS.mul bS') bS
  have all := (d1.and (d2.and (d3.and (d4.and (d5.and (d6.and (d7.and (d8.and d9)))))))).and
    ((d10.and (d11.and (d12.and (d13.and (d14.and (d15.and (d16.and (d17.and d18)))))))).and
      (d19.and (d20.and (d21.and (d22.and (d23.and (d24.and (d25.and (d26.and d27)))))))))
  refine (Sh.ex W hW all).mono ?_
  rintro v ⟨w, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩, ⟨e10, e11, e12, e13, e14, e15, e16, e17, e18⟩,
    e19, e20, e21, e22, e23, e24, e25, e26, e27⟩
  simp only [Sum.elim_inl, Sum.elim_inr, u, Q, P, V2, T0'] at *
  -- the factorial
  have hU0 : 0 < w 0 := by omega
  rw [e9] at e10 e11
  have hF : w 22 = (w 0).factorial := by
    have hff := fact_floor hU0 (Nat.lt_succ_self ((w 0 ^ w 0 + 1) * (w 0 * w 0)))
    rw [e10.2.2.1, e11] at e12 e13
    exact floor_unique e12 e13 hff.1 hff.2
  rw [hF] at e14
  have ekk : 2 * w 0 * (2 * w 0) = kk (w 0) := rfl
  rw [ekk] at e3 e4
  rw [e3] at e6 e17 e19 e20 e21 e22 e23 e24 e25 e26 e27
  rw [e16.2.2.1] at e17
  rw [e19.2.2.1] at e20
  have hk : 2 ≤ kk (w 0) + kk (w 0) := by
    have : 0 < kk (w 0) := by unfold kk; positivity
    omega
  have h19 := e19.2.2.2
  rw [e5] at e6
  have e6' := e6
  rw [e2, e4, e7] at e21 e22 e23 e24
  obtain ⟨i, B⟩ := basis_sound (E := w 18) (T := w 4) (T' := w 5) (e := kk (w 0) + kk (w 0)) e1 hk
    e15 e14 (by rw [pow_add]; exact e17) ⟨_, e18⟩ (by rw [pow_add]; exact e20)
    (by rw [pow_add]; exact h19)
  exact incl_sound B e6 e21 e8 e22 e25 e26 e27 e23 e24

/-- Bitwise inclusion. -/
theorem sub {ι : Type} {val : 𝔽.A → ι → ℕ} {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g)
    (h : ∀ x, Sub (f (val x)) (g (val x))) (b0 : Ex 𝔽 (fun x => f (val x)))
    (b1 : Ex 𝔽 (fun x => g (val x))) : Sh 𝔽 (fun v => Sub (f v) (g v)) val :=
  Sh.subst ![f, g] (by intro k; fin_cases k <;> assumption) (subVar h b0 b1)

end Sh
end ShortNPD
