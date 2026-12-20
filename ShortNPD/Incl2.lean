/-
Bitwise inclusion: soundness and completeness of the arithmetic, and the primes.
-/
module

public import ShortNPD.InclPure
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Size

@[expose] public section

namespace ShortNPD

theorem idem {p e S : ℕ} (hp : p.Prime) (h : S * S ≡ S [MOD p ^ e]) :
    S ≡ 0 [MOD p ^ e] ∨ S ≡ 1 [MOD p ^ e] := by
  rcases S with _ | d
  · exact Or.inl rfl
  have h1 : p ^ e ∣ (d + 1) * d := by
    have := (Nat.modEq_iff_dvd' (show d + 1 ≤ (d + 1) * (d + 1) by nlinarith)).mp h.symm
    have e1 : (d + 1) * (d + 1) - (d + 1) = (d + 1) * d := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rwa [e1] at this
  by_cases hd : p ∣ d + 1
  · left
    rw [Nat.modEq_zero_iff_dvd]
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    intro h2
    have := (Nat.dvd_add_right h2).mp hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  · right
    have h2 : p ^ e ∣ d := Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hd)) h1
    have := (Nat.modEq_zero_iff_dvd.mpr h2).add_right 1
    simpa using this

section
variable {U M P E H : ℕ} {i : ℕ → ℕ}

theorem incl_sound (B : Basis U M P E (kk U + kk U) i) {n t S S' a b Y1 Y2 Y3 Y4 : ℕ}
    (hH : 2 * H + 1 ≡ P ^ (2 * U) [MOD M ^ kk U * M ^ kk U])
    (s1 : SumC (2 ^ (2 * U)) (M ^ kk U) (P ^ kk U) (H ^ (2 * U)) 1 n Y1)
    (ht : t + 1 = 2 ^ n)
    (s2 : SumC (2 ^ (2 * U)) (M ^ kk U) (P ^ kk U) (H ^ (2 * U)) E t Y2)
    (hS : S * S ≡ S [MOD M ^ kk U * M ^ kk U]) (hS' : S' * S' ≡ S' [MOD M ^ kk U * M ^ kk U])
    (hSS : S * S' ≡ S [MOD M ^ kk U * M ^ kk U])
    (s3 : SumC (2 ^ (2 * U)) (M ^ kk U) (P ^ kk U) (H ^ (2 * U)) (S * E) a Y3)
    (s4 : SumC (2 ^ (2 * U)) (M ^ kk U) (P ^ kk U) (H ^ (2 * U)) (S' * E) b Y4) : Sub a b := by
  classical
  have hU := B.hU
  have hk : 0 < kk U := by unfold kk; positivity
  set s := M.primeFactors with hs
  have hd : ∀ p ∈ s, p ^ (kk U + kk U) ∣ M ^ kk U * M ^ kk U := fun p hp => by
    rw [← pow_add]; exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) _
  have hsmall : ∀ p ∈ s, 2 ^ i p < 2 ^ U := fun p hp =>
    Nat.pow_lt_pow_right (by omega) (B.hi' p hp)
  have r1 := sumC_sound B (fun _ => 1) hH (fun p _ => rfl)
    (fun p _ => Nat.one_lt_two_pow (by omega)) s1
  have r2 := sumC_sound B (fun p => 2 ^ i p) hH (fun p hp => B.hE p hp) hsmall s2
  have hcard : s.card = n := by rw [r1]; simp [hs]
  have hinj : Set.InjOn i s := inj_of_sum s i n hcard (by rw [← r2]; omega)
  -- the idempotents
  have chi : ∀ S : ℕ, S * S ≡ S [MOD M ^ kk U * M ^ kk U] → ∀ p ∈ s,
      S ≡ (if S ≡ 1 [MOD p ^ (kk U + kk U)] then 1 else 0) [MOD p ^ (kk U + kk U)] := by
    intro S hS p hp
    rcases idem (Nat.prime_of_mem_primeFactors hp) (hS.of_dvd (hd p hp)) with h | h
    · split
      · assumption
      · exact h
    · rw [if_pos h]; exact h
  have key : ∀ S a Y : ℕ, S * S ≡ S [MOD M ^ kk U * M ^ kk U] →
      SumC (2 ^ (2 * U)) (M ^ kk U) (P ^ kk U) (H ^ (2 * U)) (S * E) a Y →
      a = ∑ j ∈ (s.filter fun p => S ≡ 1 [MOD p ^ (kk U + kk U)]).image i, 2 ^ j := by
    intro S a Y hS h3
    have r3 := sumC_sound B
      (fun p => (if S ≡ 1 [MOD p ^ (kk U + kk U)] then 1 else 0) * 2 ^ i p) hH
      (fun p hp => (chi S hS p hp).mul (B.hE p hp)) (fun p hp => by
        show (if S ≡ 1 [MOD p ^ (kk U + kk U)] then 1 else 0) * 2 ^ i p < 2 ^ U
        have := hsmall p hp
        split <;> simp <;> omega) h3
    rw [r3, Finset.sum_image (fun p hp q hq h => hinj (Finset.mem_of_mem_filter p hp)
      (Finset.mem_of_mem_filter q hq) h), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp
  rw [key S a Y3 hS s3, key S' b Y4 hS' s4]
  intro j hj
  rw [testBit_sum_pow] at hj ⊢
  rw [Finset.mem_image] at hj ⊢
  obtain ⟨p, hp, hpj⟩ := hj
  rw [Finset.mem_filter] at hp
  refine ⟨p, Finset.mem_filter.mpr ⟨hp.1, ?_⟩, hpj⟩
  have h1 := hSS.of_dvd (hd p hp.1)
  have h2 : S * S' ≡ 1 * S' [MOD p ^ (kk U + kk U)] := hp.2.mul_right _
  rw [one_mul] at h2
  exact h2.symm.trans (h1.trans hp.2)

end

theorem crt_exists (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (e : ℕ) (c : ℕ → ℕ) :
    ∃ x, x < (∏ p ∈ s, p) ^ e ∧ ∀ p ∈ s, x ≡ c p [MOD p ^ e] := by
  have h0 : ∀ p ∈ s, p ^ e ≠ 0 := fun p hp => pow_ne_zero _ (hs p hp).ne_zero
  have hc : Set.Pairwise (↑s) (Function.onFun Nat.Coprime fun p : ℕ => p ^ e) := by
    intro p hp q hq hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne)
  refine ⟨Nat.chineseRemainderOfFinset c (fun p => p ^ e) s h0 hc, ?_,
    (Nat.chineseRemainderOfFinset c (fun p => p ^ e) s h0 hc).2⟩
  rw [← Finset.prod_pow]
  exact Nat.chineseRemainderOfFinset_lt_prod c (fun p => p ^ e) h0 hc

theorem idx_exists (s : Finset ℕ) (n : ℕ) (hn : s.card = n) :
    ∃ f : ℕ → ℕ, (∀ p ∈ s, f p < n) ∧
      ∀ φ : ℕ → ℕ, ∑ p ∈ s, φ (f p) = ∑ j ∈ Finset.range n, φ j := by
  classical
  let f : ℕ → ℕ := fun p => if h : p ∈ s then (s.equivFin ⟨p, h⟩ : ℕ) else 0
  have h1 : ∀ p ∈ s, f p < n := by
    intro p hp
    simp only [f, dif_pos hp]
    rw [← hn]; exact (s.equivFin ⟨p, hp⟩).2
  have h2 : Set.InjOn f s := by
    intro p hp q hq h
    have hp' : p ∈ s := hp
    have hq' : q ∈ s := hq
    simp only [f, dif_pos hp', dif_pos hq'] at h
    have := s.equivFin.injective (Fin.ext h)
    exact Subtype.ext_iff.mp this
  refine ⟨f, h1, fun φ => ?_⟩
  have h3 : s.image f = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (h1 p hp)
    · rw [Finset.card_image_of_injOn h2, Finset.card_range, hn]
  rw [← h3, Finset.sum_image h2]

theorem geom_two (n : ℕ) : ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem bits_sum (a n : ℕ) (h : a < 2 ^ n) :
    a = ∑ j ∈ Finset.range n, (if a.testBit j = true then 1 else 0) * 2 ^ j := by
  conv_lhs => rw [eq_sum_pow a n h]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem half_exists (X m : ℕ) (hm : m % 2 = 1) :
    ∃ H, 2 * H + 1 ≡ X [MOD m] ∧ 0 < H ∧ H ≤ X + 2 * m := by
  rcases Nat.mod_two_eq_zero_or_one X with h | h
  · refine ⟨(X + 3 * m) / 2, ?_, by omega, by omega⟩
    have : 2 * ((X + 3 * m) / 2) + 1 = X + 3 * m := by omega
    rw [this]; simp [Nat.ModEq]
  · refine ⟨X / 2 + m, ?_, by omega, by omega⟩
    have : 2 * (X / 2 + m) + 1 = X + 2 * m := by omega
    rw [this]; simp [Nat.ModEq]

theorem incl_complete {U n a b : ℕ} (hU : 2 ≤ U) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ U < p ∧ p < 2 * U) (hn : s.card = n) (hab : Sub a b) (ha : a < 2 ^ n)
    (hb : b < 2 ^ n) : ∃ M T T' H S S' Y1 Y2 Y3 Y4, 0 < M ∧ M ≤ (2 * U) ^ U ∧
      0 < T ∧ T ≤ 2 * (M ^ kk U * M ^ kk U) ∧ 0 < T' ∧ T' ≤ 2 * (M ^ kk U * M ^ kk U) ∧
      0 < H ∧ H ≤ (T' + U) ^ (2 * U) + 2 * (M ^ kk U * M ^ kk U) ∧ S ≤ M ^ kk U * M ^ kk U ∧
      S' ≤ M ^ kk U * M ^ kk U ∧ Nat.Coprime M U.factorial ∧
      T'.choose U ≡ 0 [MOD M ^ kk U * M ^ kk U] ∧ M ∣ T' + U ∧
      T.choose U ≡ 0 [MOD M ^ kk U * M ^ kk U] ∧
      2 * H + 1 ≡ (T' + U) ^ (2 * U) [MOD M ^ kk U * M ^ kk U] ∧
      S * S ≡ S [MOD M ^ kk U * M ^ kk U] ∧ S' * S' ≡ S' [MOD M ^ kk U * M ^ kk U] ∧
      S * S' ≡ S [MOD M ^ kk U * M ^ kk U] ∧
      SumC (2 ^ (2 * U)) (M ^ kk U) ((T' + U) ^ kk U) (H ^ (2 * U)) 1 n Y1 ∧
      SumC (2 ^ (2 * U)) (M ^ kk U) ((T' + U) ^ kk U) (H ^ (2 * U))
        (∑ j ∈ Finset.range (U + 1), T.choose j) (2 ^ n - 1) Y2 ∧
      SumC (2 ^ (2 * U)) (M ^ kk U) ((T' + U) ^ kk U) (H ^ (2 * U))
        (S * ∑ j ∈ Finset.range (U + 1), T.choose j) a Y3 ∧
      SumC (2 ^ (2 * U)) (M ^ kk U) ((T' + U) ^ kk U) (H ^ (2 * U))
        (S' * ∑ j ∈ Finset.range (U + 1), T.choose j) b Y4 := by
  classical
  set M := ∏ p ∈ s, p with hM
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => (hs p hp).1
  have hpf : M.primeFactors = s := Nat.primeFactors_prod hpr
  have hM0 : 0 < M := Finset.prod_pos fun p hp => (hpr p hp).pos
  have hnU : n ≤ U := by
    have h1 : s ⊆ Finset.Ioo U (2 * U) := fun p hp => Finset.mem_Ioo.mpr (hs p hp).2
    have := Finset.card_le_card h1
    rw [Nat.card_Ioo, hn] at this
    omega
  have hMle : M ≤ (2 * U) ^ U := by
    have h1 : M ≤ (2 * U) ^ s.card := Finset.prod_le_pow_card _ _ _ fun p hp => (hs p hp).2.2.le
    rw [hn] at h1
    exact h1.trans (Nat.pow_le_pow_right (by omega) hnU)
  have hsq : Squarefree M := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq1 : q ∈ s := by
      rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hq, (Dvd.intro _ rfl).trans hqq, hM0.ne'⟩
    rw [hM, ← Finset.mul_prod_erase s (fun p => p) hq1] at hqq
    have h2 : q ∣ ∏ p ∈ s.erase q, p := Nat.dvd_of_mul_dvd_mul_left hq.pos hqq
    obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp h2
    rw [Finset.mem_erase] at hr
    exact hr.1 ((Nat.prime_dvd_prime_iff_eq hq (hpr r hr.2)).mp hqr).symm
  have hodd : (M ^ kk U * M ^ kk U) % 2 = 1 := by
    have h1 : ¬ 2 ∣ M := by
      intro h2
      have h3 : 2 ∈ s := by rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hM0.ne'⟩
      have := (hs 2 h3).2.1
      omega
    rw [← pow_add, Nat.pow_mod]
    have : M % 2 = 1 := by omega
    rw [this]; simp
  obtain ⟨idx, hidx, hsum⟩ := idx_exists s n hn
  set e := kk U + kk U with he
  have hMe : M ^ kk U * M ^ kk U = M ^ e := (pow_add _ _ _).symm
  have hkU : 0 < kk U := by unfold kk; positivity
  obtain ⟨x', hx', hx'2⟩ := crt_exists s hpr e (fun p => p - U)
  obtain ⟨x, hx, hx2⟩ := crt_exists s hpr e idx
  obtain ⟨S, hS, hS2⟩ := crt_exists s hpr e (fun p => if a.testBit (idx p) = true then 1 else 0)
  obtain ⟨S', hS', hS'2⟩ := crt_exists s hpr e (fun p => if b.testBit (idx p) = true then 1 else 0)
  rw [← hM] at hx hx' hS hS'
  have hd : ∀ p ∈ s, p ^ e ∣ M ^ e := fun p hp => pow_dvd_pow_of_dvd
    (Nat.dvd_of_mem_primeFactors (by rw [hpf]; exact hp)) e
  have hMepos : 0 < M ^ e := Nat.pow_pos hM0
  set T' := x' + M ^ e with hT'
  set T := x + M ^ e with hT
  have hT'2 : ∀ p ∈ s, T' ≡ p - U [MOD p ^ e] := by
    intro p hp
    have := (hx'2 p hp).add (Nat.modEq_zero_iff_dvd.mpr (hd p hp))
    simpa using this
  have hT2 : ∀ p ∈ s, T ≡ idx p [MOD p ^ e] := by
    intro p hp
    have := (hx2 p hp).add (Nat.modEq_zero_iff_dvd.mpr (hd p hp))
    simpa using this
  set E := ∑ j ∈ Finset.range (U + 1), T.choose j with hE
  have B : Basis U M (T' + U) E e idx := by
    refine ⟨hU, hsq, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpf] <;> intro p hp
    · exact (hs p hp).2.1
    · exact (hs p hp).2.2
    · have h1 := (hT'2 p hp).add_right U
      have h2 : p - U + U = p := by have := (hs p hp).2.1; omega
      rwa [h2] at h1
    · exact sum_choose_mod (hpr p hp) (hs p hp).2.1 ((hidx p hp).trans_le hnU) (hT2 p hp)
    · exact (hidx p hp).trans_le hnU
  have hzero : ∀ z (c : ℕ → ℕ), (∀ p ∈ s, z ≡ c p [MOD p ^ e]) → (∀ p ∈ s, c p < U) →
      z.choose U ≡ 0 [MOD M ^ e] := by
    intro z c h1 h2
    apply crt_mod hsq
    rw [hpf]
    intro p hp
    have := choose_mod (hpr p hp) (hs p hp).2.1 (h1 p hp)
    rwa [Nat.choose_eq_zero_of_lt (h2 p hp)] at this
  obtain ⟨H, hH, hH0, hHle⟩ := half_exists ((T' + U) ^ (2 * U)) (M ^ kk U * M ^ kk U) hodd
  have hsmall : ∀ p ∈ M.primeFactors, 2 ^ idx p < 2 ^ U := by
    rw [hpf]
    intro p hp
    exact Nat.pow_lt_pow_right (by omega) ((hidx p hp).trans_le hnU)
  have r1 := sumC_complete B (G := 1) (fun _ => 1) hH (fun p _ => rfl)
    (fun p _ => Nat.one_lt_two_pow (by omega))
  have r2 := sumC_complete B (G := E) (fun p => 2 ^ idx p) hH (fun p hp => B.hE p hp) hsmall
  have key : ∀ (c S : ℕ), c < 2 ^ n →
      (∀ p ∈ s, S ≡ (if c.testBit (idx p) = true then 1 else 0) [MOD p ^ e]) →
      ∃ Y, SumC (2 ^ (2 * U)) (M ^ kk U) ((T' + U) ^ kk U) (H ^ (2 * U)) (S * E) c Y := by
    intro c S hc h1
    have r3 := sumC_complete B (G := S * E)
      (fun p => (if c.testBit (idx p) = true then 1 else 0) * 2 ^ idx p) hH
      (fun p hp => (h1 p (by rw [← hpf]; exact hp)).mul (B.hE p hp)) (fun p hp => by
        show (if c.testBit (idx p) = true then 1 else 0) * 2 ^ idx p < 2 ^ U
        have := hsmall p hp
        split <;> simp <;> omega)
    rw [hpf, hsum (fun j => (if c.testBit j = true then 1 else 0) * 2 ^ j), ← bits_sum c n hc] at r3
    exact ⟨_, r3⟩
  rw [hpf, hsum (fun j => 2 ^ j)] at r2
  have hg2 : ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by have := geom_two n; omega
  rw [hg2] at r2
  rw [hpf, Finset.sum_const, hn, smul_eq_mul, mul_one] at r1
  obtain ⟨Y3, hY3⟩ := key a S ha hS2
  obtain ⟨Y4, hY4⟩ := key b S' hb hS'2
  refine ⟨M, T, T', H, S, S', _, _, Y3, Y4, hM0, hMle, by omega, by rw [hMe]; omega, by omega,
    by rw [hMe]; omega, hH0, hHle, by rw [hMe]; exact hS.le, by rw [hMe]; exact hS'.le, ?_, ?_, ?_, ?_,
    hH, ?_, ?_, ?_, r1, r2, hY3, hY4⟩
  · apply Nat.Coprime.prod_left
    intro p hp
    rw [(hpr p hp).coprime_iff_not_dvd, (hpr p hp).dvd_factorial]
    have := (hs p hp).2.1
    omega
  · rw [hMe]
    exact hzero T' (fun p => p - U) hT'2 fun p hp => by have := (hs p hp).2; omega
  · have h1 : T' + U ≡ 0 [MOD M ^ 1] := by
      apply crt_mod hsq
      intro p hp
      have h2 := (B.hP p hp).of_dvd (pow_dvd_pow p (show 1 ≤ e by omega))
      refine h2.trans ?_
      rw [pow_one]; simp [Nat.ModEq]
    rw [pow_one] at h1
    exact Nat.modEq_zero_iff_dvd.mp h1
  · rw [hMe]
    exact hzero T idx hT2 fun p hp => (hidx p hp).trans_le hnU
  · rw [hMe]
    apply crt_mod hsq
    rw [hpf]
    intro p hp
    refine ((hS2 p hp).mul (hS2 p hp)).trans (Nat.ModEq.trans ?_ (hS2 p hp).symm)
    split <;> rfl
  · rw [hMe]
    apply crt_mod hsq
    rw [hpf]
    intro p hp
    refine ((hS'2 p hp).mul (hS'2 p hp)).trans (Nat.ModEq.trans ?_ (hS'2 p hp).symm)
    split <;> rfl
  · rw [hMe]
    apply crt_mod hsq
    rw [hpf]
    intro p hp
    refine ((hS2 p hp).mul (hS'2 p hp)).trans (Nat.ModEq.trans ?_ (hS2 p hp).symm)
    by_cases h1 : a.testBit (idx p) = true
    · simp [h1, hab _ h1]; rfl
    · simp [h1]; rfl

/-! ### Primes in dyadic intervals -/

theorem sq_le_pow (s : ℕ) : (2 * s + 10) ^ 2 ≤ 512 * 2 ^ s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [pow_succ 2 s]
    have e1 : (2 * (s + 1) + 10) ^ 2 = 4 * (s * s) + 48 * s + 144 := by ring
    have e2 : (2 * s + 10) ^ 2 = 4 * (s * s) + 40 * s + 100 := by ring
    omega

theorem many_primes (n : ℕ) : ∃ U s, 2 ≤ U ∧ U ≤ 256 * (2 * n + 1) ^ 2 ∧
    (∀ p ∈ s, Nat.Prime p ∧ U < p ∧ p < 2 * U) ∧ Finset.card s = n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨2, ∅, le_rfl, by norm_num, by simp, rfl⟩
  set σ := Nat.size n with hσ
  set J := 2 * σ + 8 with hJ
  have hns : n < 2 ^ σ := Nat.lt_size_self n
  have hns2 : 2 ^ σ ≤ 2 * n := by
    obtain ⟨k, hk⟩ : ∃ k, σ = k + 1 := ⟨σ - 1, by have := Nat.size_pos.mpr hn; omega⟩
    have : 2 ^ k ≤ n := Nat.lt_size.mp (by omega)
    rw [hk, pow_succ]; omega
  let I : ℕ → Finset ℕ := fun j => (Finset.Ioo (2 ^ j) (2 * 2 ^ j)).filter Nat.Prime
  by_cases hex : ∃ j, 1 ≤ j ∧ j ≤ J ∧ n ≤ (I j).card
  · obtain ⟨j, hj1, hj2, hj3⟩ := hex
    obtain ⟨s, hs, hsn⟩ := Finset.exists_subset_card_eq hj3
    refine ⟨2 ^ j, s, ?_, ?_, ?_, hsn⟩
    · calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
    · calc 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) hj2
        _ = 256 * (2 ^ σ) ^ 2 := by rw [hJ, pow_add, pow_mul' 2 2 σ]; ring
        _ ≤ 256 * (2 * n + 1) ^ 2 := by gcongr; omega
    · intro p hp
      have := hs hp
      simp only [I, Finset.mem_filter, Finset.mem_Ioo] at this
      exact ⟨this.2, this.1.1, this.1.2⟩
  · exfalso
    push Not at hex
    set m := 2 ^ J with hm
    let pr := (Finset.range (2 * m + 1)).filter Nat.Prime
    have hcard : pr.card ≤ J * n := by
      have hsub : pr ⊆ insert 2 ((Finset.Icc 1 J).biUnion I) := by
        intro p hp
        simp only [pr, Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_insert]
        by_cases h2 : p = 2
        · exact Or.inl h2
        right
        have hp2 := hp.2.two_le
        have h1 := Nat.pow_log_le_self 2 hp.2.ne_zero
        have h3 := Nat.lt_pow_succ_log_self (b := 2) (by omega) p
        have hlog : 1 ≤ Nat.log 2 p := Nat.log_pos (by omega) hp2
        have hnpow : ∀ k, 2 ≤ k → p ≠ 2 ^ k := by
          intro k hk h
          have := hp.2
          rw [h] at this
          exact Nat.Prime.not_prime_pow hk this
        have hne : 2 ^ Nat.log 2 p ≠ p := by
          intro h
          rcases Nat.lt_or_ge 1 (Nat.log 2 p) with h4 | h4
          · exact hnpow _ h4 h.symm
          · have : Nat.log 2 p = 1 := by omega
            rw [this] at h; omega
        have hlogJ : Nat.log 2 p ≤ J := by
          by_contra h4
          have h5 : 2 ^ (J + 1) ≤ 2 ^ Nat.log 2 p := Nat.pow_le_pow_right (by omega) (by omega)
          have h6 : 2 ^ (J + 1) = 2 * m := by rw [hm, pow_succ]; ring
          have h7 : p = 2 ^ (J + 1) := by omega
          exact hnpow _ (by omega) h7
        rw [Finset.mem_biUnion]
        refine ⟨Nat.log 2 p, Finset.mem_Icc.mpr ⟨hlog, hlogJ⟩, ?_⟩
        simp only [I, Finset.mem_filter, Finset.mem_Ioo]
        rw [Nat.succ_eq_add_one, pow_succ] at h3
        exact ⟨⟨by omega, by omega⟩, hp.2⟩
      have h1 : ((Finset.Icc 1 J).biUnion I).card ≤ J * (n - 1) := by
        have := Finset.card_biUnion_le_card_mul (Finset.Icc 1 J) I (n - 1) (by
          intro j hj
          rw [Finset.mem_Icc] at hj
          have := hex j hj.1 hj.2
          omega)
        simpa using this
      have h2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have h3 : J * n = J * (n - 1) + J := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel]; ring
      omega
    have hcb : Nat.centralBinom m ≤ (2 * m) ^ pr.card := by
      have hm0 : 0 < 2 * m := by positivity
      have h1 := Nat.prod_pow_factorization_centralBinom m
      rw [← h1]
      have h2 : ∏ p ∈ Finset.range (2 * m + 1), p ^ (Nat.centralBinom m).factorization p =
          ∏ p ∈ pr, p ^ (Nat.centralBinom m).factorization p := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p hp hp2
        have : ¬ p.Prime := by
          intro hpp; exact hp2 (Finset.mem_filter.mpr ⟨hp, hpp⟩)
        rw [Nat.factorization_eq_zero_of_not_prime _ this, pow_zero]
      rw [h2]
      apply Finset.prod_le_pow_card
      intro p _
      exact Nat.pow_factorization_choose_le hm0
    have h4 : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m (by
      rw [hm]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega))
    have h5 : 2 ^ (2 * m) < 2 ^ (J + (J + 1) * (J * n)) := by
      calc 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
        _ < m * Nat.centralBinom m := h4
        _ ≤ m * (2 * m) ^ (J * n) := by
          refine Nat.mul_le_mul_left _ (hcb.trans (Nat.pow_le_pow_right (by positivity) hcard))
        _ = _ := by
          rw [pow_add, pow_mul 2 (J + 1) (J * n), pow_succ 2 J, hm, Nat.mul_comm 2]
    have h6 : 2 * m < J + (J + 1) * (J * n) := (Nat.pow_lt_pow_iff_right (by omega)).mp h5
    have h7 : J + (J + 1) * (J * n) ≤ (2 * σ + 10) ^ 2 * n := by
      have : J ≤ J * n := Nat.le_mul_of_pos_right _ hn
      calc J + (J + 1) * (J * n) ≤ J * n + (J + 1) * (J * n) := by omega
        _ = (J * (J + 2)) * n := by ring
        _ ≤ (2 * σ + 10) ^ 2 * n := by
          refine Nat.mul_le_mul_right _ ?_
          rw [hJ]; nlinarith
    have h8 : (2 * σ + 10) ^ 2 * n ≤ 512 * 2 ^ σ * 2 ^ σ :=
      Nat.mul_le_mul (sq_le_pow σ) hns.le
    have h9 : 2 * m = 512 * 2 ^ σ * 2 ^ σ := by
      rw [hm, hJ, pow_add, two_mul σ, pow_add]; ring
    omega

end ShortNPD
