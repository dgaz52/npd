/-
Binomial coefficients `C(T, U)` with `T` huge: the arithmetic.
-/
module

public import ShortNPD.LogPure
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace ShortNPD

theorem fermat_lt {t g q : ℕ} (hg : 2 ∣ g) (hq : q.Prime) (h : q ∣ g ^ 2 ^ t + 1) : 2 * 2 ^ t < q := by
  have : Fact q.Prime := ⟨hq⟩
  have h2 : 2 ∣ g ^ 2 ^ t := hg.trans (dvd_pow_self g (by positivity))
  have hq2 : q ≠ 2 := by
    rintro rfl
    omega
  have hq3 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  have : Fact (2 < q) := ⟨hq3⟩
  have e1 : (g : ZMod q) ^ 2 ^ t = -1 := by
    have : ((g ^ 2 ^ t + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have e2 : orderOf (g : ZMod q) = 2 ^ (t + 1) := by
    apply orderOf_eq_prime_pow
    · rw [e1]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, e1]; norm_num
  have hg0 : (g : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at e1
    have : (1 : ZMod q) = 0 := by
      have := congrArg Neg.neg e1
      simpa using this.symm
    exact one_ne_zero this
  have e3 := ZMod.orderOf_dvd_card_sub_one hg0
  rw [e2] at e3
  have := Nat.le_of_dvd (by omega) e3
  rw [pow_succ] at this
  omega

/-- Truncated binomial sum. -/
def tb (T U B : ℕ) : ℕ := ∑ j ∈ Finset.range (U + 1), T.choose j * B ^ j

theorem sum_digits_lt (c : ℕ → ℕ) (B n : ℕ) (h : ∀ j < n, c j < B) :
    ∑ j ∈ Finset.range n, c j * B ^ j < B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih fun j hj => h j (by omega)
    have h2 : (c n + 1) * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right _ (h n (by omega))
    have h3 : (c n + 1) * B ^ n = c n * B ^ n + B ^ n := by ring
    have h4 : B ^ n * B = B * B ^ n := Nat.mul_comm _ _
    omega

theorem choose_lt {T U B j : ℕ} (hT : 0 < T) (hB : T ^ U < B) (hj : j ≤ U) : T.choose j < B :=
  ((Nat.choose_le_pow T j).trans (Nat.pow_le_pow_right hT hj)).trans_lt hB

theorem tb_lt {T U B : ℕ} (hT : 0 < T) (hB : T ^ U < B) : tb T U B < B ^ (U + 1) :=
  sum_digits_lt _ _ _ fun j hj => choose_lt hT hB (by omega)

theorem tb_low_lt {T U B : ℕ} (hT : 0 < T) (hB : T ^ U < B) :
    ∑ j ∈ Finset.range U, T.choose j * B ^ j < B ^ U :=
  sum_digits_lt _ _ _ fun j hj => choose_lt hT hB (by omega)

theorem pow_modEq_tb (T U B : ℕ) : (1 + B) ^ T ≡ tb T U B [MOD B ^ (U + 1)] := by
  have e1 : (1 + B) ^ T = ∑ j ∈ Finset.range (T + 1 + (U + 1)), T.choose j * B ^ j := by
    rw [add_comm 1 B, add_pow, Finset.sum_range_add _ (T + 1) (U + 1)]
    have : ∑ x ∈ Finset.range (U + 1), T.choose (T + 1 + x) * B ^ (T + 1 + x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [this, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  have e2 : ∑ j ∈ Finset.range (T + 1 + (U + 1)), T.choose j * B ^ j =
      tb T U B + B ^ (U + 1) * ∑ x ∈ Finset.range (T + 1), T.choose (U + 1 + x) * B ^ x := by
    rw [add_comm (T + 1) (U + 1), Finset.sum_range_add _ (U + 1) (T + 1), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]; ring
  rw [e1, e2]
  simp [Nat.ModEq]

theorem tb_digit {T U B x l : ℕ} (hT : 0 < T) (hB : T ^ U < B) (hl : l < B ^ U)
    (h : tb T U B = x * B ^ U + l) : x = T.choose U := by
  have h1 := tb_low_lt hT hB
  unfold tb at h
  rw [Finset.sum_range_succ] at h
  set s := ∑ j ∈ Finset.range U, T.choose j * B ^ j
  have hp : 0 < B ^ U := by omega
  have e1 : (x * B ^ U + l) / B ^ U = x := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hl, add_zero]
  have e2 : (s + T.choose U * B ^ U) / B ^ U = T.choose U := by
    rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h1, zero_add]
  rw [← e1, ← h, e2]

theorem tb_mod {T U B Q : ℕ} (hB : B ≡ 1 [MOD Q]) :
    tb T U B ≡ ∑ j ∈ Finset.range (U + 1), T.choose j [MOD Q] := by
  unfold tb
  induction U + 1 with
  | zero => simp; rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hk := (hB.pow k).mul_left (T.choose k)
    simp only [one_pow, mul_one] at hk
    exact Nat.ModEq.add ih hk

theorem cen_pos (a b n : ℕ) (hb : 0 < b) : 0 < cen a (a + b) n := by
  have h1 := ph_pos a b hb n
  rw [← cen_ph'] at h1
  rcases Nat.eq_zero_or_pos (cen a (a + b) n) with h | h
  · rw [h] at h1; simp at h1
  · exact h

theorem LD.bounds {n a b L l p p' q q' : ℕ} (h : LD n a b L l p p' q q') :
    q ≤ b * L * p ∧ q' ≤ p' * q := by
  have ha : 0 < a := (Nat.zero_le _).trans_lt h.big
  refine ⟨(Nat.le_mul_of_pos_left q ha).trans h.size, ?_⟩
  have hp : 0 < p := by rw [h.hp]; exact cen_pos _ _ _ h.pos
  have h1 : (n + 1) * (p * q') ≤ (n + 1) * (p' * q) := by rw [h.cas]; omega
  exact (Nat.le_mul_of_pos_left q' hp).trans (Nat.le_of_mul_le_mul_left h1 (by omega))

/-- The part of `LD` used as equations. -/
def LDc (n a b L p p' q q' : ℕ) : Prop :=
  p = cen a (a + b) (n + 1) ∧ p' = cen a (a + b) n ∧
    (n + 1) * (p' * q) = (n + 1) * (p * q') + 2 * L * b ^ (2 * n + 1) ∧ a * q ≤ b * L * p

section params
variable (n Q T U : ℕ)

def gP : ℕ := 2 * Q * (T + (n + 1))
def BP : ℕ := gP n Q T ^ (n + 1) + 1
def DP : ℕ := BP n Q T ^ U * BP n Q T
def lP : ℕ := (n + 1) ^ (n + 1)
def aP : ℕ := DP n Q T U ^ (2 * n + 6) + 1

variable {n Q T U}

theorem gP_ge (hQ : 0 < Q) : 2 * (T + (n + 1)) ≤ gP n Q T := by
  unfold gP
  exact Nat.mul_le_mul_right _ (by omega)

theorem DP_eq : DP n Q T U = BP n Q T ^ (U + 1) := (pow_succ _ _).symm

theorem BP_le_DP : BP n Q T ≤ DP n Q T U :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))

theorem lP_le (hQ : 0 < Q) : 2 * lP n ≤ BP n Q T := by
  have h1 : 2 * lP n ≤ (2 * (n + 1)) ^ (n + 1) := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (2 * (n + 1)) ^ (n + 1) ≤ gP n Q T ^ (n + 1) :=
    Nat.pow_le_pow_left (by have := gP_ge (n := n) (T := T) hQ; omega) _
  unfold BP
  omega

theorem big_ok (hQ : 0 < Q) {b : ℕ} (hb : b ≤ DP n Q T U) :
    2 * lP n ^ 3 * b ^ (2 * n + 2) < aP n Q T U := by
  have h1 : 2 * lP n ≤ DP n Q T U := (lP_le hQ).trans BP_le_DP
  have h0 : 1 ≤ DP n Q T U := Nat.one_le_iff_ne_zero.mpr (fun h => absurd (BP_le_DP.trans_eq h) (by simp [BP]))
  have h2 : lP n ≤ DP n Q T U := by omega
  unfold aP
  apply Nat.lt_succ_of_le
  calc 2 * lP n ^ 3 * b ^ (2 * n + 2) = (2 * lP n) * lP n ^ 2 * b ^ (2 * n + 2) := by ring
    _ ≤ DP n Q T U * DP n Q T U ^ 2 * DP n Q T U ^ (2 * n + 2) := by gcongr
    _ = DP n Q T U ^ (2 * n + 5) := by ring
    _ ≤ _ := Nat.pow_le_pow_right h0 (by omega)

theorem aP_mod : aP n Q T U ≡ 1 [MOD BP n Q T ^ (U + 1)] := by
  unfold aP
  rw [DP_eq]
  have : BP n Q T ^ (U + 1) ∣ (BP n Q T ^ (U + 1)) ^ (2 * n + 6) := dvd_pow_self _ (by omega)
  have h := (Nat.modEq_zero_iff_dvd.mpr this).add_right 1
  simpa using h

theorem BP_primes {t : ℕ} (hn : n + 1 = 2 ^ t) (q : ℕ) (hq : q.Prime) (h : q ∣ BP n Q T) :
    2 * (n + 1) < q := by
  unfold BP at h
  rw [hn] at h ⊢
  exact fermat_lt ⟨Q * (T + (n + 1)), by unfold gP; ring⟩ hq h

theorem BP_mod : BP n Q T ≡ 1 [MOD Q] := by
  have h1 : Q ∣ gP n Q T ^ (n + 1) :=
    (Dvd.intro (2 * (T + (n + 1))) (by unfold gP; ring)).trans (dvd_pow_self _ (by omega))
  have h := (Nat.modEq_zero_iff_dvd.mpr h1).add_right 1
  simpa [BP] using h

theorem T_lt (hQ : 0 < Q) (hU : U ≤ n + 1) : T ^ U < BP n Q T := by
  have h := gP_ge (n := n) (T := T) hQ
  unfold BP
  apply Nat.lt_succ_of_le
  calc T ^ U ≤ gP n Q T ^ U := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hU

theorem bin_sound {t L b p p' q q' P P' r r' : ℕ} (hn : n + 1 = 2 ^ t) (hQ : 0 < Q) (hT : 0 < T)
    (hU : U ≤ n + 1) (hL : L ≤ lP n) (hLB : Nat.Coprime L (BP n Q T)) (hb : b ≡ 0 [MOD BP n Q T])
    (hb0 : 0 < b) (hbD : 1 + b < DP n Q T U)
    (h1 : LDc n (aP n Q T U) (BP n Q T) L p p' q q') (h2 : LDc n (aP n Q T U) b L P P' r r')
    (hm : r * p ≡ T * (q * P) [MOD DP n Q T U]) : 1 + b = tb T U (BP n Q T) := by
  have hB := T_lt (n := n) (U := U) (T := T) hQ hU
  have l1 : LD n (aP n Q T U) (BP n Q T) L (lP n) p p' q q' :=
    ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, big_ok hQ BP_le_DP, Nat.succ_pos _⟩
  have l2 : LD n (aP n Q T U) b L (lP n) P P' r r' :=
    ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, big_ok hQ (by omega), hb0⟩
  rw [DP_eq] at hm hbD
  have := pow_log_sound (T := T) (k := U + 1) (BP_primes hn) (by omega) aP_mod
    (Nat.modEq_zero_iff_dvd.mp hb) hL (Nat.factorial_le_pow _) hLB l1 l2 hm
  exact Nat.ModEq.eq_of_lt_of_lt (this.trans (pow_modEq_tb T U _)) hbD (tb_lt hT hB)

theorem tb_pos (hT : 0 < T) (hU : 0 < U) (B : ℕ) : 1 + T * B ≤ tb T U B := by
  obtain ⟨U, rfl⟩ : ∃ k, U = k + 1 := ⟨U - 1, by omega⟩
  unfold tb
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp
  omega

theorem bin_complete {t : ℕ} (hn : n + 1 = 2 ^ t) (hQ : 0 < Q) (hT : 0 < T) (hU : U ≤ n + 1)
    (hU0 : 0 < U) : ∃ b p p' q q' P P' r r', b + 1 = tb T U (BP n Q T) ∧
      Nat.Coprime (n + 1).factorial (BP n Q T) ∧ b ≡ 0 [MOD BP n Q T] ∧ 0 < b ∧
      1 + b < DP n Q T U ∧ LDc n (aP n Q T U) (BP n Q T) (n + 1).factorial p p' q q' ∧
      LDc n (aP n Q T U) b (n + 1).factorial P P' r r' ∧
      r * p ≡ T * (q * P) [MOD DP n Q T U] ∧
      q ≤ BP n Q T * (n + 1).factorial * p ∧ q' ≤ p' * q ∧ r ≤ b * (n + 1).factorial * P ∧
      r' ≤ P' * r := by
  have hB := T_lt (n := n) (U := U) (T := T) hQ hU
  set B := BP n Q T with hBdef
  have hB0 : 0 < B := Nat.succ_pos _
  have h1 := tb_pos hT hU0 B
  have hTB : 0 < T * B := Nat.mul_pos hT hB0
  obtain ⟨b, hb⟩ : ∃ b, tb T U B = b + 1 := ⟨tb T U B - 1, by omega⟩
  have hbD : 1 + b < DP n Q T U := by
    rw [DP_eq, add_comm, ← hb]; exact tb_lt hT hB
  have hb0 : 0 < b := by omega
  have hcop : Nat.Coprime (n + 1).factorial B := by
    apply Nat.coprime_of_dvd
    intro k hk h2 h3
    have := BP_primes hn k hk h3
    have := (Nat.Prime.dvd_factorial hk).mp h2
    omega
  have hbB : b ≡ 0 [MOD B] := by
    have h3 : tb T U B = 1 + B * ∑ j ∈ Finset.range U, T.choose (j + 1) * B ^ j := by
      unfold tb
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.choose_zero_right, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]; ring
    rw [Nat.modEq_zero_iff_dvd]
    rw [hb] at h3
    exact ⟨∑ j ∈ Finset.range U, T.choose (j + 1) * B ^ j, by omega⟩
  obtain ⟨q, q', r, r', l1, l2, hm⟩ := pow_log_complete n B T (U + 1) (aP n Q T U) b (lP n) hB0 hcop
    (by omega) aP_mod hb0 (big_ok hQ BP_le_DP) (big_ok hQ (by omega)) (by
      rw [add_comm 1 b, ← hb]; exact (pow_modEq_tb T U B).symm)
  refine ⟨b, _, _, q, q', _, _, r, r', hb.symm, hcop, hbB, hb0, hbD,
    ⟨rfl, rfl, l1.cas, l1.size⟩, ⟨rfl, rfl, l2.cas, l2.size⟩, ?_, l1.bounds.1, l1.bounds.2,
    l2.bounds.1, l2.bounds.2⟩
  rw [DP_eq]; exact hm

end params

end ShortNPD
