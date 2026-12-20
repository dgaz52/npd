/-
Bitwise inclusion through the primes between `U` and `2 U`: the arithmetic.
-/
module

public import ShortNPD.Bits
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace ShortNPD

/-! ### Factorials -/

theorem bern (s c U : ℕ) : (s + c) ^ U ≤ s ^ U + U * c * (s + c) ^ (U - 1) := by
  induction U with
  | zero => simp
  | succ U ih =>
    have h1 : U * c * (s + c) ^ (U - 1) * s ≤ U * c * (s + c) ^ U := by
      rcases U with _ | U
      · simp
      · rw [Nat.add_sub_cancel, pow_succ (s + c) U]
        calc (U + 1) * c * (s + c) ^ U * s ≤ (U + 1) * c * (s + c) ^ U * (s + c) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = _ := by ring
    have h2 := Nat.mul_le_mul_right s ih
    calc (s + c) ^ (U + 1) = (s + c) ^ U * s + c * (s + c) ^ U := by ring
      _ ≤ (s ^ U + U * c * (s + c) ^ (U - 1)) * s + c * (s + c) ^ U := by omega
      _ = s ^ U * s + U * c * (s + c) ^ (U - 1) * s + c * (s + c) ^ U := by ring
      _ ≤ s ^ U * s + U * c * (s + c) ^ U + c * (s + c) ^ U := by omega
      _ = _ := by rw [Nat.add_sub_cancel]; ring

theorem fact_floor {U T : ℕ} (hU : 0 < U) (hT : (U ^ U + 1) * (U * U) < T) :
    T.choose U * U.factorial ≤ T ^ U ∧ T ^ U < T.choose U * (U.factorial + 1) := by
  set f := U.factorial with hf
  have hfU : f ≤ U ^ U := Nat.factorial_le_pow U
  have hf0 : 0 < f := Nat.factorial_pos U
  have hd : T.descFactorial U = f * T.choose U := Nat.descFactorial_eq_factorial_mul_choose T U
  have hUT : U ≤ T := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm, ← hd]; exact Nat.descFactorial_le_pow T U
  · have h1 : (T + 1 - U) ^ U ≤ f * T.choose U := by rw [← hd]; exact Nat.pow_sub_le_descFactorial T U
    have h2 : (T - U) ^ U ≤ (T + 1 - U) ^ U := Nat.pow_le_pow_left (by omega) U
    have h3 := bern (T - U) U U
    rw [Nat.sub_add_cancel hUT] at h3
    have h4 : T ^ U = T * T ^ (U - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hTpos : 0 < T ^ (U - 1) := Nat.pow_pos (by omega)
    have h5 : (f + 1) * (U * U) * T ^ (U - 1) < T * T ^ (U - 1) := by
      apply Nat.mul_lt_mul_of_pos_right _ hTpos
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hT
    rw [← h4] at h5
    have h6 : (f + 1) * T ^ U ≤ (f + 1) * (f * T.choose U) + (f + 1) * (U * U) * T ^ (U - 1) := by
      calc (f + 1) * T ^ U ≤ (f + 1) * (f * T.choose U + U * U * T ^ (U - 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have h7 : f * T ^ U < f * (T.choose U * (f + 1)) := by
      have e1 : (f + 1) * T ^ U = f * T ^ U + T ^ U := by ring
      have e2 : (f + 1) * (f * T.choose U) = f * (T.choose U * (f + 1)) := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left h7

theorem floor_unique {x F G Y : ℕ} (h1 : x * F ≤ Y) (h2 : Y < x * (F + 1)) (h3 : x * G ≤ Y)
    (h4 : Y < x * (G + 1)) : F = G := by
  rcases lt_trichotomy F G with h | h | h
  · have := Nat.mul_le_mul_left x (show F + 1 ≤ G from h); omega
  · exact h
  · have := Nat.mul_le_mul_left x (show G + 1 ≤ F from h); omega

/-! ### Windows -/

theorem window {p e U T : ℕ} (hp : p.Prime) (hU : U < p) (h0 : 0 < U) (he : 0 < e)
    (h : p ^ e ∣ T.choose U) : ∃ i < U, T ≡ i [MOD p ^ e] := by
  rcases lt_or_ge T U with hT | hT
  · exact ⟨T, hT, rfl⟩
  have h1 : p ^ e ∣ ∏ i ∈ Finset.range U, (T - i) := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    exact h.mul_left _
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp ((dvd_pow_self p he.ne').trans h1)
  have hi' := Finset.mem_range.mp hi
  refine ⟨i, hi', ?_⟩
  rw [← Finset.mul_prod_erase _ _ hi] at h1
  have hc : Nat.Coprime (p ^ e) (∏ j ∈ (Finset.range U).erase i, (T - j)) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro j hj
    rw [Finset.mem_erase, Finset.mem_range] at hj
    rw [hp.coprime_iff_not_dvd]
    intro hpj
    rcases lt_or_ge i j with hij | hij
    · have h2 := Nat.dvd_sub hpi hpj
      have := Nat.le_of_dvd (by omega) h2
      omega
    · have h2 := Nat.dvd_sub hpj hpi
      have := Nat.le_of_dvd (by omega) h2
      omega
  have h3 := hc.dvd_of_dvd_mul_right h1
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr h3).symm

theorem choose_mod {p e T i j : ℕ} (hp : p.Prime) (hj : j < p) (h : T ≡ i [MOD p ^ e]) :
    T.choose j ≡ i.choose j [MOD p ^ e] := by
  have h1 : ((p ^ e : ℕ) : ℤ) ∣ (T : ℤ) - i := by
    have := Nat.modEq_iff_dvd.mp h.symm
    exact this
  have h2 := h1.trans (Polynomial.sub_dvd_eval_sub (T : ℤ) i (descPochhammer ℤ j))
  rw [descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h2
  have h3 : j.factorial * T.choose j ≡ j.factorial * i.choose j [MOD p ^ e] :=
    (Nat.modEq_iff_dvd.mpr h2).symm
  refine Nat.ModEq.cancel_left_of_coprime ?_ h3
  apply Nat.Coprime.pow_left
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  omega

theorem sum_mod {α : Type*} (s : Finset α) (f g : α → ℕ) (m : ℕ)
    (h : ∀ a ∈ s, f a ≡ g a [MOD m]) : ∑ a ∈ s, f a ≡ ∑ a ∈ s, g a [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem sum_choose_mod {p e T i U : ℕ} (hp : p.Prime) (hU : U < p) (hi : i < U)
    (h : T ≡ i [MOD p ^ e]) : ∑ j ∈ Finset.range (U + 1), T.choose j ≡ 2 ^ i [MOD p ^ e] := by
  have h1 : ∑ j ∈ Finset.range (U + 1), i.choose j = 2 ^ i := by
    rw [← Nat.sum_range_choose i]
    symm
    apply Finset.sum_subset
    · intro j hj; rw [Finset.mem_range] at *; omega
    · intro j _ hj
      rw [Finset.mem_range] at hj
      exact Nat.choose_eq_zero_of_lt (by omega)
  rw [← h1]
  apply sum_mod
  intro j hj
  rw [Finset.mem_range] at hj
  exact choose_mod hp (by omega) h

/-! ### The basis -/

/-- `M` is a product of distinct primes between `U` and `2 U`; modulo `p ^ e`, `P` is `p` and `E` is
`2 ^ i p`. -/
structure Basis (U M P E e : ℕ) (i : ℕ → ℕ) : Prop where
  hU : 2 ≤ U
  sq : Squarefree M
  lo : ∀ p ∈ M.primeFactors, U < p
  hi : ∀ p ∈ M.primeFactors, p < 2 * U
  hP : ∀ p ∈ M.primeFactors, P ≡ p [MOD p ^ e]
  hE : ∀ p ∈ M.primeFactors, E ≡ 2 ^ i p [MOD p ^ e]
  hi' : ∀ p ∈ M.primeFactors, i p < U

theorem crt_mod {M x y j : ℕ} (hM : Squarefree M) (h : ∀ p ∈ M.primeFactors, x ≡ y [MOD p ^ j]) :
    x ≡ y [MOD M ^ j] := by
  rw [Nat.modEq_iff_dvd]
  have e : ((M ^ j : ℕ) : ℤ) = ∏ p ∈ M.primeFactors, ((p : ℤ) ^ j) := by
    rw [Finset.prod_pow, Nat.cast_pow]
    congr 1
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hM]
    push_cast; rfl
  rw [e]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    apply IsCoprime.pow
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  · intro p hp
    have := Nat.modEq_iff_dvd.mp (h p hp)
    exact_mod_cast this

theorem basis_sound {U M T T' E e : ℕ} (hU : 2 ≤ U) (he : 2 ≤ e) (hM : 0 < M)
    (hf : Nat.Coprime M U.factorial) (h1 : T'.choose U ≡ 0 [MOD M ^ e]) (h2 : M ∣ T' + U)
    (h3 : T.choose U ≡ 0 [MOD M ^ e])
    (h4 : E ≡ ∑ j ∈ Finset.range (U + 1), T.choose j [MOD M ^ e]) :
    ∃ i, Basis U M (T' + U) E e i := by
  have lo : ∀ p ∈ M.primeFactors, U < p := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    by_contra hlt
    have h5 : p ∣ U.factorial := (pp.dvd_factorial).mpr (by omega)
    have h6 : p ∣ M := Nat.dvd_of_mem_primeFactors hp
    have := Nat.dvd_gcd h6 h5
    rw [hf] at this
    exact pp.one_lt.ne' (Nat.dvd_one.mp this)
  have hd : ∀ p ∈ M.primeFactors, p ^ e ∣ M ^ e := fun p hp =>
    pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) e
  have key : ∀ p ∈ M.primeFactors, p < 2 * U ∧ T' + U ≡ p [MOD p ^ e] := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have hpM := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, hi, hT⟩ := window pp (lo p hp) (by omega) (by omega)
      ((hd p hp).trans (Nat.modEq_zero_iff_dvd.mp h1))
    have hT2 := hT.add_right U
    have h5 : p ∣ i + U := by
      have h6 : T' + U ≡ i + U [MOD p] := hT2.of_dvd (dvd_pow_self p (by omega))
      exact (Nat.modEq_zero_iff_dvd.mp (h6.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hpM.trans h2))))
    have h7 : i + U = p := by
      obtain ⟨c, hc⟩ := h5
      have hlo := lo p hp
      have : c < 2 := by
        by_contra hc2
        have := Nat.mul_le_mul_left p (show 2 ≤ c by omega)
        omega
      have : c ≠ 0 := by rintro rfl; omega
      have : c = 1 := by omega
      rw [hc, this, mul_one]
    rw [h7] at hT2
    exact ⟨by omega, hT2⟩
  have hi : ∀ p ∈ M.primeFactors, ∃ i < U, T ≡ i [MOD p ^ e] := fun p hp =>
    window (Nat.prime_of_mem_primeFactors hp) (lo p hp) (by omega) (by omega)
      ((hd p hp).trans (Nat.modEq_zero_iff_dvd.mp h3))
  choose! i hi1 hi2 using hi
  refine ⟨i, hU, ?_, lo, fun p hp => (key p hp).1, fun p hp => (key p hp).2, ?_, hi1⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p pp hpp
    have hp : p ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨pp, (Dvd.intro _ rfl).trans hpp, hM.ne'⟩
    have h5 : T' + U ≡ p [MOD p * p] := by
      apply (key p hp).2.of_dvd
      rw [← pow_two]; exact pow_dvd_pow p he
    have h6 : p * p ∣ p :=
      Nat.modEq_zero_iff_dvd.mp (h5.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hpp.trans h2)))
    have := Nat.le_of_dvd pp.pos h6
    have := pp.two_le
    nlinarith
  · intro p hp
    exact (h4.of_dvd (hd p hp)).trans
      (sum_choose_mod (Nat.prime_of_mem_primeFactors hp) (lo p hp) (hi1 p hp) (hi2 p hp))

theorem Basis.prime_odd {U M P E e : ℕ} {i : ℕ → ℕ} (B : Basis U M P E e i) {p : ℕ}
    (hp : p ∈ M.primeFactors) : p % 2 = 1 := by
  rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with h | h
  · have := B.lo p hp; have := B.hU; omega
  · exact h

theorem Basis.card_le {U M P E e : ℕ} {i : ℕ → ℕ} (B : Basis U M P E e i) :
    M.primeFactors.card ≤ U := by
  have : M.primeFactors ⊆ Finset.Ioo U (2 * U) := by
    intro p hp
    rw [Finset.mem_Ioo]; exact ⟨B.lo p hp, B.hi p hp⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Nat.card_Ioo]; omega

/-! ### Sums over the primes -/

/-- The equations for `τ = ∑ g_p`, where `G ≡ g_p`. -/
def SumC (w2 MK PK HW G τ Y : ℕ) : Prop :=
  Y * PK ≡ G * (HW * MK) [MOD MK * MK] ∧ Y < MK ∧ w2 * Y ≤ τ * MK ∧ τ * MK < w2 * Y + MK

def hw (U p : ℕ) : ℕ := (p ^ (2 * U) - 1) / 2

theorem hw_eq {U p : ℕ} (hp : p % 2 = 1) : 2 * hw U p + 1 = p ^ (2 * U) := by
  have h1 : p ^ (2 * U) % 2 = 1 := by rw [Nat.pow_mod, hp]; simp
  unfold hw; omega

/-- The exponent. -/
def kk (U : ℕ) : ℕ := 2 * U * (2 * U)

def Yv (U M : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ p ∈ M.primeFactors, g p * hw U p ^ (2 * U) * (M / p) ^ kk U

section sums
variable {U M P E : ℕ} {i : ℕ → ℕ}

theorem yv_le (B : Basis U M P E (kk U + kk U) i) (g : ℕ → ℕ) :
    2 ^ (2 * U) * Yv U M g ≤ (∑ p ∈ M.primeFactors, g p) * M ^ kk U := by
  unfold Yv
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  have h1 := hw_eq (U := U) (B.prime_odd hp)
  have h2 : 2 ^ (2 * U) * hw U p ^ (2 * U) ≤ p ^ kk U := by
    rw [← mul_pow, kk, pow_mul p (2 * U) (2 * U)]
    apply Nat.pow_le_pow_left
    omega
  have h3 : p ^ kk U * (M / p) ^ kk U = M ^ kk U := by
    rw [← mul_pow, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
  calc 2 ^ (2 * U) * (g p * hw U p ^ (2 * U) * (M / p) ^ kk U)
      = g p * ((2 ^ (2 * U) * hw U p ^ (2 * U)) * (M / p) ^ kk U) := by ring
    _ ≤ g p * (p ^ kk U * (M / p) ^ kk U) := by gcongr
    _ = _ := by rw [h3]

theorem small (U : ℕ) : U * (2 ^ U * (2 * U)) < 3 ^ (2 * U) := by
  induction U with
  | zero => simp
  | succ U ih =>
    rcases U with _ | U
    · norm_num
    · have e1 : 3 ^ (2 * (U + 1 + 1)) = 9 * 3 ^ (2 * (U + 1)) := by
        rw [show 2 * (U + 1 + 1) = 2 * (U + 1) + 2 by ring, pow_add]; ring
      rw [e1]
      have e2 : (U + 1 + 1) * (2 ^ (U + 1 + 1) * (2 * (U + 1 + 1))) ≤
          9 * ((U + 1) * (2 ^ (U + 1) * (2 * (U + 1)))) := by
        rw [pow_succ 2 (U + 1)]
        have : (U + 2) * (U + 2) * 2 ≤ 9 * ((U + 1) * (U + 1)) := by nlinarith
        calc (U + 1 + 1) * (2 ^ (U + 1) * 2 * (2 * (U + 1 + 1))) =
            2 ^ (U + 1) * 2 * ((U + 2) * (U + 2) * 2) := by ring
          _ ≤ 2 ^ (U + 1) * 2 * (9 * ((U + 1) * (U + 1))) := by gcongr
          _ = _ := by ring
      omega

theorem yv_gt (B : Basis U M P E (kk U + kk U) i) (g : ℕ → ℕ)
    (hg : ∀ p ∈ M.primeFactors, g p < 2 ^ U) :
    (∑ p ∈ M.primeFactors, g p) * M ^ kk U < 2 ^ (2 * U) * Yv U M g + M ^ kk U := by
  have hM : 0 < M ^ kk U := Nat.pow_pos (Nat.pos_of_ne_zero B.sq.ne_zero)
  have hU := B.hU
  -- error terms
  let er : ℕ → ℕ := fun p => g p * (2 * U) * (p ^ (2 * U)) ^ (2 * U - 1) * (M / p) ^ kk U
  have h1 : ∀ p ∈ M.primeFactors, g p * M ^ kk U ≤
      2 ^ (2 * U) * (g p * hw U p ^ (2 * U) * (M / p) ^ kk U) + er p := by
    intro p hp
    have e1 := hw_eq (U := U) (B.prime_odd hp)
    have e3 : p ^ kk U * (M / p) ^ kk U = M ^ kk U := by
      rw [← mul_pow, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
    have e4 := bern (2 * hw U p) 1 (2 * U)
    rw [e1, ← pow_mul, mul_pow] at e4
    have e5 : p ^ kk U ≤ 2 ^ (2 * U) * hw U p ^ (2 * U) + 2 * U * (p ^ (2 * U)) ^ (2 * U - 1) := by
      simpa [kk] using e4
    calc g p * M ^ kk U = g p * (p ^ kk U * (M / p) ^ kk U) := by rw [e3]
      _ ≤ g p * ((2 ^ (2 * U) * hw U p ^ (2 * U) + 2 * U * (p ^ (2 * U)) ^ (2 * U - 1)) *
          (M / p) ^ kk U) := by gcongr
      _ = _ := by simp only [er]; ring
  have h2 : ∀ p ∈ M.primeFactors, U * er p < M ^ kk U := by
    intro p hp
    have e3 : p ^ kk U * (M / p) ^ kk U = M ^ kk U := by
      rw [← mul_pow, Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
    have e6 : p ^ kk U = p ^ (2 * U) * (p ^ (2 * U)) ^ (2 * U - 1) := by
      rw [← pow_succ', ← pow_mul]; congr 1; unfold kk; congr 1; omega
    have hp3 : 3 ≤ p := by have := B.lo p hp; omega
    have e7 : U * (g p * (2 * U)) < p ^ (2 * U) := by
      calc U * (g p * (2 * U)) ≤ U * (2 ^ U * (2 * U)) := by
            have := (hg p hp).le; gcongr
        _ < 3 ^ (2 * U) := small U
        _ ≤ _ := Nat.pow_le_pow_left hp3 _
    have hpos : 0 < (p ^ (2 * U)) ^ (2 * U - 1) * (M / p) ^ kk U := by
      have : 0 < M / p := Nat.div_pos
        (Nat.le_of_dvd (Nat.pos_of_ne_zero B.sq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)) (by omega)
      positivity
    calc U * er p = U * (g p * (2 * U)) * ((p ^ (2 * U)) ^ (2 * U - 1) * (M / p) ^ kk U) := by
          simp only [er]; ring
      _ < p ^ (2 * U) * ((p ^ (2 * U)) ^ (2 * U - 1) * (M / p) ^ kk U) :=
          Nat.mul_lt_mul_of_pos_right e7 hpos
      _ = _ := by rw [← e3, e6]; ring
  have h3 : ∑ p ∈ M.primeFactors, er p < M ^ kk U := by
    rcases M.primeFactors.eq_empty_or_nonempty with h | h
    · rw [h]; simpa using hM
    · have h4 : ∑ p ∈ M.primeFactors, U * er p < ∑ p ∈ M.primeFactors, M ^ kk U :=
        Finset.sum_lt_sum_of_nonempty h h2
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h4
      have h5 := Nat.mul_le_mul_right (M ^ kk U) B.card_le
      exact Nat.lt_of_mul_lt_mul_left (h4.trans_le h5)
  have h6 := Finset.sum_le_sum h1
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h6
  unfold Yv
  omega

theorem yv_lt (B : Basis U M P E (kk U + kk U) i) (g : ℕ → ℕ)
    (hg : ∀ p ∈ M.primeFactors, g p < 2 ^ U) : Yv U M g < M ^ kk U := by
  have hM : 0 < M ^ kk U := Nat.pow_pos (Nat.pos_of_ne_zero B.sq.ne_zero)
  have h1 := yv_le B g
  have h2 : ∑ p ∈ M.primeFactors, g p < 2 ^ (2 * U) := by
    have h3 : ∑ p ∈ M.primeFactors, g p ≤ M.primeFactors.card * 2 ^ U := by
      rw [← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun p hp => (hg p hp).le
    have h4 := Nat.mul_le_mul_right (2 ^ U) B.card_le
    have h5 : U * 2 ^ U < 2 ^ U * 2 ^ U :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    rw [show 2 * U = U + U by ring, pow_add]
    omega
  have h3 : 2 ^ (2 * U) * Yv U M g < 2 ^ (2 * U) * M ^ kk U :=
    h1.trans_lt (Nat.mul_lt_mul_of_pos_right h2 hM)
  exact Nat.lt_of_mul_lt_mul_left h3

theorem yv_mod (B : Basis U M P E (kk U + kk U) i) {H G : ℕ} (g : ℕ → ℕ)
    (hH : 2 * H + 1 ≡ P ^ (2 * U) [MOD M ^ kk U * M ^ kk U])
    (hG : ∀ p ∈ M.primeFactors, G ≡ g p [MOD p ^ (kk U + kk U)]) :
    Yv U M g * P ^ kk U ≡ G * (H ^ (2 * U) * M ^ kk U) [MOD M ^ kk U * M ^ kk U] := by
  rw [← pow_add] at hH ⊢
  apply crt_mod B.sq
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpM := Nat.dvd_of_mem_primeFactors hp
  have hHp : H ≡ hw U p [MOD p ^ (kk U + kk U)] := by
    have h1 : 2 * H + 1 ≡ 2 * hw U p + 1 [MOD p ^ (kk U + kk U)] := by
      rw [hw_eq (B.prime_odd hp)]
      exact (hH.of_dvd (pow_dvd_pow_of_dvd hpM _)).trans ((B.hP p hp).pow _)
    have h2 := Nat.ModEq.add_right_cancel' 1 h1
    refine Nat.ModEq.cancel_left_of_coprime ?_ h2
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by have := B.prime_odd hp; omega)
  have e3 : p ^ kk U * (M / p) ^ kk U = M ^ kk U := by
    rw [← mul_pow, Nat.mul_div_cancel' hpM]
  have hrest : p ^ kk U ∣ ∑ q ∈ M.primeFactors.erase p, g q * hw U q ^ (2 * U) * (M / q) ^ kk U := by
    apply Finset.dvd_sum
    intro q hq
    rw [Finset.mem_erase] at hq
    have hqM := Nat.dvd_of_mem_primeFactors hq.2
    apply Dvd.dvd.mul_left
    apply pow_dvd_pow_of_dvd
    have : p ∣ q * (M / q) := by rw [Nat.mul_div_cancel' hqM]; exact hpM
    refine Nat.Coprime.dvd_of_dvd_mul_left ?_ this
    exact (Nat.coprime_primes pp (Nat.prime_of_mem_primeFactors hq.2)).mpr (Ne.symm hq.1)
  obtain ⟨z, hz⟩ := hrest
  have hY : Yv U M g = g p * hw U p ^ (2 * U) * (M / p) ^ kk U + p ^ kk U * z := by
    unfold Yv
    rw [← Finset.add_sum_erase _ _ hp, hz]
  have s1 : Yv U M g * P ^ kk U ≡ Yv U M g * p ^ kk U [MOD p ^ (kk U + kk U)] :=
    ((B.hP p hp).pow _).mul_left _
  have s2 : Yv U M g * p ^ kk U = g p * (hw U p ^ (2 * U) * M ^ kk U) + p ^ (kk U + kk U) * z := by
    rw [hY, ← e3, pow_add]; ring
  have s3 : g p * (hw U p ^ (2 * U) * M ^ kk U) + p ^ (kk U + kk U) * z ≡
      g p * (hw U p ^ (2 * U) * M ^ kk U) [MOD p ^ (kk U + kk U)] := by
    simp [Nat.ModEq]
  have s4 : G * (H ^ (2 * U) * M ^ kk U) ≡ g p * (hw U p ^ (2 * U) * M ^ kk U)
      [MOD p ^ (kk U + kk U)] := (hG p hp).mul ((hHp.pow _).mul_right _)
  rw [s2] at s1
  exact (s1.trans s3).trans s4.symm

theorem sumC_sound (B : Basis U M P E (kk U + kk U) i) {H G τ Y : ℕ} (g : ℕ → ℕ)
    (hH : 2 * H + 1 ≡ P ^ (2 * U) [MOD M ^ kk U * M ^ kk U])
    (hG : ∀ p ∈ M.primeFactors, G ≡ g p [MOD p ^ (kk U + kk U)])
    (hg : ∀ p ∈ M.primeFactors, g p < 2 ^ U)
    (h : SumC (2 ^ (2 * U)) (M ^ kk U) (P ^ kk U) (H ^ (2 * U)) G τ Y) :
    τ = ∑ p ∈ M.primeFactors, g p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hY : Y = Yv U M g := by
    apply Nat.ModEq.eq_of_lt_of_lt _ h2 (yv_lt B g hg)
    apply crt_mod B.sq
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have h5 := h1.trans (yv_mod B g hH hG).symm
    rw [← pow_add] at h5
    have h6 := h5.of_dvd (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) _)
    have h7 : Y * p ^ kk U ≡ Yv U M g * p ^ kk U [MOD p ^ kk U * p ^ kk U] := by
      rw [← pow_add]
      exact (((B.hP p hp).pow _).mul_left _).symm.trans (h6.trans (((B.hP p hp).pow _).mul_left _))
    exact Nat.ModEq.mul_right_cancel' (pow_ne_zero _ pp.ne_zero) h7
  have u1 := yv_le B g
  have u2 := yv_gt B g hg
  rw [← hY] at u1 u2
  set s := ∑ p ∈ M.primeFactors, g p
  set MK := M ^ kk U
  rcases lt_trichotomy τ s with h | h | h
  · have := Nat.mul_le_mul_right MK (show τ + 1 ≤ s from h)
    have e : (τ + 1) * MK = τ * MK + MK := by ring
    omega
  · exact h
  · have := Nat.mul_le_mul_right MK (show s + 1 ≤ τ from h)
    have e : (s + 1) * MK = s * MK + MK := by ring
    omega

theorem sumC_complete (B : Basis U M P E (kk U + kk U) i) {H G : ℕ} (g : ℕ → ℕ)
    (hH : 2 * H + 1 ≡ P ^ (2 * U) [MOD M ^ kk U * M ^ kk U])
    (hG : ∀ p ∈ M.primeFactors, G ≡ g p [MOD p ^ (kk U + kk U)])
    (hg : ∀ p ∈ M.primeFactors, g p < 2 ^ U) :
    SumC (2 ^ (2 * U)) (M ^ kk U) (P ^ kk U) (H ^ (2 * U)) G (∑ p ∈ M.primeFactors, g p)
      (Yv U M g) :=
  ⟨yv_mod B g hH hG, yv_lt B g hg, yv_le B g, yv_gt B g hg⟩

end sums

end ShortNPD
