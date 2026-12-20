/-
Powers `(1 + B) ^ T` modulo `B ^ k`, for `T` huge, through approximate logarithms.
-/
module

public import ShortNPD.LogSeq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

namespace ShortNPD
open Polynomial

/-! ### Central coefficients -/

/-- The coefficient of `X ^ n` in `((X + a) (X + c)) ^ n`. -/
noncomputable def cen (a c n : ℕ) : ℕ := (((X + C a) * (X + C c)) ^ n : ℕ[X]).coeff n

theorem digit (R : ℕ) (k : ℕ) (f : ℕ[X]) (hf : ∀ j, f.coeff j < R) :
    f.eval R / R ^ k % R = f.coeff k := by
  have hR : 0 < R := (Nat.zero_le _).trans_lt (hf 0)
  induction k generalizing f with
  | zero =>
    have e := congrArg (eval R) (divX_mul_X_add f)
    simp only [eval_add, eval_mul, eval_X, eval_C] at e
    rw [pow_zero, Nat.div_one, ← e, Nat.mul_add_mod_of_lt (hf 0)]
  | succ k ih =>
    have e := congrArg (eval R) (divX_mul_X_add f)
    simp only [eval_add, eval_mul, eval_X, eval_C] at e
    have h1 : f.eval R / R = f.divX.eval R := by
      rw [← e, Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt (hf 0), add_zero]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, h1, ih f.divX (fun j => by rw [coeff_divX]; exact hf _),
      coeff_divX]

theorem coeff_le_eval_one (f : ℕ[X]) (j : ℕ) : f.coeff j ≤ f.eval 1 := by
  rw [eval_eq_sum]
  simp only [one_pow, mul_one]
  by_cases h : j ∈ f.support
  · exact Finset.single_le_sum (f := fun i => f.coeff i) (fun _ _ => Nat.zero_le _) h
  · rw [notMem_support_iff.mp h]; exact Nat.zero_le _

theorem cen_coeff_le (a c n j : ℕ) :
    (((X + C a) * (X + C c)) ^ n : ℕ[X]).coeff j ≤ ((1 + a) * (1 + c)) ^ n := by
  refine (coeff_le_eval_one _ j).trans_eq ?_
  simp

theorem cen_le (a c n : ℕ) : cen a c n ≤ ((1 + a) * (1 + c)) ^ n := cen_coeff_le a c n n

theorem cen_digit (a c n R : ℕ) (hR : ((1 + a) * (1 + c)) ^ n < R) :
    ((R + a) * (R + c)) ^ n / R ^ n % R = cen a c n := by
  have := digit R n (((X + C a) * (X + C c)) ^ n) (fun j => (cen_coeff_le a c n j).trans_lt hR)
  simpa [cen] using this

theorem cen_sound {a c n R h p l : ℕ} (hR : ((1 + a) * (1 + c)) ^ n < R) (hp : p < R)
    (hl : l < R ^ n) (e : ((R + a) * (R + c)) ^ n = (h * R + p) * R ^ n + l) : p = cen a c n := by
  have hR0 : 0 < R := by omega
  rw [← cen_digit a c n R hR, e, Nat.mul_comm, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hl, add_zero, Nat.mul_add_mod_of_lt hp]

theorem cen_complete (a c n R : ℕ) (hR : ((1 + a) * (1 + c)) ^ n < R) :
    ∃ h l, l < R ^ n ∧ ((R + a) * (R + c)) ^ n = (h * R + cen a c n) * R ^ n + l := by
  have hR0 : 0 < R := by omega
  refine ⟨((R + a) * (R + c)) ^ n / R ^ n / R, ((R + a) * (R + c)) ^ n % R ^ n,
    Nat.mod_lt _ (by positivity), ?_⟩
  rw [← cen_digit a c n R hR, Nat.div_add_mod', Nat.div_add_mod']

theorem cen_ph (a c n : ℕ) :
    (n.factorial : ℤ) * cen a c n = ph ((a : ℤ) + c) ((c : ℤ) - a) n := by
  set h : ℤ[X] := (X + C (a : ℤ)) * (X + C (c : ℤ)) with hh
  have hc : ∀ n, (cen a c n : ℤ) = (h ^ n).coeff n := by
    intro n
    have := coeff_map (p := (((X + C a) * (X + C c)) ^ n : ℕ[X])) (Nat.castRingHom ℤ) n
    simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add, map_X, map_C] at this
    simpa [cen, hh] using this.symm
  set e : ℤ := (a : ℤ) + c with he
  set m : ℤ := (a : ℤ) * c with hm
  have hq : h = X * X + C e * X + C m := by rw [hh, he, hm]; simp; ring
  have hU : ∀ (g : ℤ[X]) (n : ℕ), (h * g).coeff (n + 2) =
      m * g.coeff (n + 2) + e * g.coeff (n + 1) + g.coeff n := by
    intro g n
    have : h * g = X * (X * g) + C e * (X * g) + C m * g := by rw [hq]; ring
    rw [this, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_mul, coeff_X_mul]
    ring
  have hV : ∀ (g : ℤ[X]) (n : ℕ), (h * g).coeff (n + 1) =
      m * g.coeff (n + 1) + e * g.coeff n + (X * g).coeff n := by
    intro g n
    have : h * g = X * (X * g) + C e * (X * g) + C m * g := by rw [hq]; ring
    rw [this, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_mul]
    ring
  have hD : ∀ n : ℕ, derivative (h ^ (n + 1)) =
      C ((n : ℤ) + 1) * (C 2 * (X * h ^ n) + C e * h ^ n) := by
    intro n
    have : derivative h = C 2 * X + C e := by
      rw [hq]; simp [derivative_mul]; ring
    rw [derivative_pow_succ, this]; simp; ring
  have hne : ∀ n : ℕ, ((n : ℤ) + 1) ≠ 0 := fun n => by omega
  -- the two-term system
  have s1 : ∀ n : ℕ, (h ^ (n + 1)).coeff (n + 1) =
      e * (h ^ n).coeff n + 2 * m * (h ^ n).coeff (n + 1) := by
    intro n
    have h1 := hV (h ^ n) n
    have h2 := congrArg (fun f : ℤ[X] => f.coeff n) (hD n)
    simp only [coeff_derivative, coeff_C_mul, coeff_add] at h2
    have h3 : (h ^ (n + 1)).coeff (n + 1) = 2 * (X * h ^ n).coeff n + e * (h ^ n).coeff n := by
      apply mul_left_cancel₀ (hne n); linarith
    rw [← pow_succ'] at h1
    linarith
  have s2 : ∀ n : ℕ, ((n : ℤ) + 2) * (h ^ (n + 1)).coeff (n + 2) =
      ((n : ℤ) + 1) * (e * (h ^ n).coeff (n + 1) + 2 * (h ^ n).coeff n) := by
    intro n
    have h2 := congrArg (fun f : ℤ[X] => f.coeff (n + 1)) (hD n)
    simp only [coeff_derivative, coeff_C_mul, coeff_add, coeff_X_mul] at h2
    push_cast at h2
    have e3 : (n : ℤ) + 1 + 1 = n + 2 := by ring
    rw [e3] at h2
    have e4 : n + 1 + 1 = n + 2 := rfl
    rw [e4] at h2
    linarith
  rw [hc]
  induction n using Nat.twoStepInduction with
  | zero => simp [ph_zero]
  | one =>
    have := s1 0
    simp at this
    have h1 : (1 : ℤ[X]).coeff 1 = 0 := by rw [coeff_one]; simp
    rw [h1] at this
    simp [ph_one, this]
  | more n h1 h2 =>
    rw [ph_add_two, ← h1, ← h2]
    have t1 := s1 (n + 1)
    have t2 := s2 n
    have t3 := s1 n
    have e4 : n + 1 + 1 = n + 2 := rfl
    rw [e4] at t1
    have hb : ((c : ℤ) - a) ^ 2 = e ^ 2 - 4 * m := by rw [he, hm]; ring
    have t4 : ((n : ℤ) + 2) * (h ^ (n + 2)).coeff (n + 2) =
        (2 * (n : ℤ) + 3) * e * (h ^ (n + 1)).coeff (n + 1) -
          ((n : ℤ) + 1) * (e ^ 2 - 4 * m) * (h ^ n).coeff n := by
      linear_combination ((n : ℤ) + 2) * t1 + 2 * m * t2 - ((n : ℤ) + 1) * e * t3
    rw [hb, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination ((n : ℤ) + 1) * (n.factorial : ℤ) * t4

/-! ### Positivity -/

theorem rec3_pos (e b x0 x1 : ℤ) (hb : 0 ≤ b) (he : b ≤ e) (h0 : 0 ≤ x0) (h1 : b * x0 ≤ x1)
    (n : ℕ) : 0 ≤ rec3 e b x0 x1 n ∧
      ((n : ℤ) + 1) * b * rec3 e b x0 x1 n ≤ rec3 e b x0 x1 (n + 1) := by
  induction n with
  | zero => exact ⟨h0, by simpa [rec3] using h1⟩
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    have p : 0 ≤ rec3 e b x0 x1 (n + 1) := le_trans (by positivity) i2
    refine ⟨p, ?_⟩
    show _ ≤ (2 * (n : ℤ) + 3) * e * rec3 e b x0 x1 (n + 1) -
      ((n : ℤ) + 1) ^ 2 * b ^ 2 * rec3 e b x0 x1 n
    push_cast
    have a1 : ((n : ℤ) + 1) ^ 2 * b ^ 2 * rec3 e b x0 x1 n ≤
        ((n : ℤ) + 1) * b * rec3 e b x0 x1 (n + 1) := by
      have := mul_le_mul_of_nonneg_left i2 (show 0 ≤ ((n : ℤ) + 1) * b by positivity)
      calc _ = ((n : ℤ) + 1) * b * (((n : ℤ) + 1) * b * rec3 e b x0 x1 n) := by ring
        _ ≤ _ := this
    have a2 : (2 * (n : ℤ) + 3) * b * rec3 e b x0 x1 (n + 1) ≤
        (2 * (n : ℤ) + 3) * e * rec3 e b x0 x1 (n + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) p
    nlinarith [a1, a2]

theorem ph_pos (a b : ℕ) (hb : 0 < b) (n : ℕ) : 0 < ph (2 * (a : ℤ) + b) b n := by
  induction n with
  | zero => simp [ph_zero]
  | succ n ih =>
    have := (rec3_pos (2 * (a : ℤ) + b) b 1 (2 * (a : ℤ) + b) (by positivity) (by omega)
      (by norm_num) (by omega) n).2
    refine lt_of_lt_of_le ?_ this
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    exact mul_pos (mul_pos (by positivity) hb') ih

theorem sh_nonneg (a b : ℕ) (n : ℕ) : 0 ≤ sh (2 * (a : ℤ) + b) b n :=
  (rec3_pos (2 * (a : ℤ) + b) b 0 (2 * b) (by positivity) (by omega) (by norm_num) (by omega) n).1

theorem sh_le (a b : ℕ) (n : ℕ) : a * sh (2 * (a : ℤ) + b) b n ≤ b * ph (2 * (a : ℤ) + b) b n := by
  have h : ∀ n, b * ph (2 * (a : ℤ) + b) b n - a * sh (2 * (a : ℤ) + b) b n =
      rec3 (2 * (a : ℤ) + b) b b ((b : ℤ) * b) n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [ph_zero, sh_zero, rec3]
    | one => simp [ph_one, sh_one, rec3]; ring
    | more n h1 h2 =>
      rw [ph_add_two, sh_add_two]
      show _ = (2 * (n : ℤ) + 3) * _ * rec3 _ _ _ _ (n + 1) -
        ((n : ℤ) + 1) ^ 2 * _ ^ 2 * rec3 _ _ _ _ n
      rw [← h1, ← h2]; ring
  have := (rec3_pos (2 * (a : ℤ) + b) b b ((b : ℤ) * b) (by positivity) (by omega) (by positivity)
    le_rfl n).1
  rw [← h] at this
  linarith

/-! ### Uniqueness of the logarithm -/

/-- `q / (L p)` is the approximate logarithm of `1 + b / a`. -/
structure LD (n a b L l p p' q q' : ℕ) : Prop where
  hp : p = cen a (a + b) (n + 1)
  hp' : p' = cen a (a + b) n
  cas : (n + 1) * (p' * q) = (n + 1) * (p * q') + 2 * L * b ^ (2 * n + 1)
  size : a * q ≤ b * L * p
  big : 2 * l ^ 3 * b ^ (2 * n + 2) < a
  pos : 0 < b

theorem cen_ph' (a b n : ℕ) :
    (n.factorial : ℤ) * cen a (a + b) n = ph (2 * (a : ℤ) + b) b n := by
  rw [cen_ph]; push_cast; congr 1 <;> ring

theorem cas_true (a b n : ℕ) : (n + 1 : ℤ) * (cen a (a + b) n * sh (2 * (a : ℤ) + b) b (n + 1)) =
    (n + 1) * (cen a (a + b) (n + 1) * ((n + 1) * sh (2 * (a : ℤ) + b) b n)) +
      2 * ((n + 1).factorial : ℤ) * b ^ (2 * n + 1) := by
  have h := casorati (2 * (a : ℤ) + b) b n
  rw [← cen_ph', ← cen_ph', Nat.factorial_succ] at h
  rw [Nat.factorial_succ]
  have hf : (n.factorial : ℤ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply mul_left_cancel₀ hf
  push_cast at h ⊢
  linear_combination ((n : ℤ) + 1) * h

theorem LD.unique {n a b L l p p' q q' : ℕ} (h : LD n a b L l p p' q q') (hL : L ≤ l)
    (hl : (n + 1).factorial ≤ l) :
    ((n + 1).factorial : ℤ) * q = L * sh (2 * (a : ℤ) + b) b (n + 1) := by
  obtain ⟨hp, hp', cas, size, big, pos⟩ := h
  set F : ℤ := ((n + 1).factorial : ℤ) with hF
  set s : ℤ := sh (2 * (a : ℤ) + b) b (n + 1) with hs
  set s0 : ℤ := sh (2 * (a : ℤ) + b) b n with hs0
  have hFp : F * p = ph (2 * (a : ℤ) + b) b (n + 1) := by rw [hp]; exact cen_ph' a b (n + 1)
  have hF0 : 0 < F := by rw [hF]; exact_mod_cast Nat.factorial_pos _
  have hp0 : 0 < (p : ℤ) := by
    have := ph_pos a b pos (n + 1)
    rw [← hFp] at this
    exact pos_of_mul_pos_right this hF0.le
  have ht := cas_true a b n
  rw [← hp, ← hp', ← hs, ← hs0, ← hF] at ht
  have cas' : ((n : ℤ) + 1) * (p' * q) = (n + 1) * (p * q') + 2 * L * b ^ (2 * n + 1) := by
    exact_mod_cast cas
  have hn0 : ((n : ℤ) + 1) ≠ 0 := by omega
  set x : ℤ := F * q - L * s with hx
  have e1 : (p' : ℤ) * x = p * (F * q' - L * ((n + 1) * s0)) := by
    apply mul_left_cancel₀ hn0
    rw [hx]
    linear_combination F * cas' - L * ht
  have hdvd : (p : ℤ) ∣ 2 * F * b ^ (2 * n + 1) * x := by
    refine ⟨(n + 1) * (F * q' - L * ((n + 1) * s0)) * s - (n + 1) * ((n + 1) * s0) * x, ?_⟩
    linear_combination ((n : ℤ) + 1) * s * e1 - x * ht
  have hb0 : (0 : ℤ) < b := by exact_mod_cast pos
  have hLl : (L : ℤ) ≤ l := by exact_mod_cast hL
  have hFl : F ≤ l := by rw [hF]; exact_mod_cast hl
  have ha0 : (0 : ℤ) < a := by
    have : 0 < a := by omega
    exact_mod_cast this
  have u1 : (a : ℤ) * (F * q) ≤ F * L * b * p := by
    have : (a : ℤ) * q ≤ b * L * p := by exact_mod_cast size
    nlinarith
  have u2 : (a : ℤ) * (L * s) ≤ F * L * b * p := by
    have h1 := sh_le a b (n + 1)
    rw [← hs, ← hFp] at h1
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ L by positivity)
    nlinarith
  have u3 : 0 ≤ (L : ℤ) * s := mul_nonneg (by positivity) (sh_nonneg a b (n + 1))
  have u4 : 0 ≤ F * q := by positivity
  have hax : a * |x| ≤ F * L * b * p := by
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1, hx]
    · have : 0 ≤ (a : ℤ) * (L * s) := mul_nonneg ha0.le u3
      linarith
    · have : 0 ≤ (a : ℤ) * (F * q) := mul_nonneg ha0.le u4
      linarith
  have hbig : 2 * (l : ℤ) ^ 3 * b ^ (2 * n + 2) < a := by exact_mod_cast big
  have hlt : |2 * F * b ^ (2 * n + 1) * x| < p := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have k1 : (a : ℤ) * (2 * F * b ^ (2 * n + 1) * |x|) ≤
        (2 * (F * F * L) * b ^ (2 * n + 2)) * p := by
      have := mul_le_mul_of_nonneg_left hax (show 0 ≤ 2 * F * (b : ℤ) ^ (2 * n + 1) by positivity)
      calc _ = 2 * F * (b : ℤ) ^ (2 * n + 1) * (a * |x|) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have k2 : F * F * L ≤ (l : ℤ) ^ 3 := by
      calc F * F * L ≤ l * l * l := by gcongr
        _ = _ := by ring
    have k3 : (2 * (F * F * L) * (b : ℤ) ^ (2 * n + 2)) ≤ 2 * (l : ℤ) ^ 3 * b ^ (2 * n + 2) := by
      gcongr
    have k4 : (a : ℤ) * (2 * F * b ^ (2 * n + 1) * |x|) < a * p :=
      k1.trans_lt (mul_lt_mul_of_pos_right (k3.trans_lt hbig) hp0)
    exact lt_of_mul_lt_mul_left k4 ha0.le
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  have hx0 : x = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 (by positivity)
    · exact h1
  rw [hx] at hx0
  linarith

theorem sh_congr (D : ℕ) (a : ℕ) (ha : a ≡ 1 [MOD D]) (b : ℕ) (n : ℕ) :
    ((ph (2 * (a : ℤ) + b) b n : ℤ) : ZMod D) = ((ph (2 + (b : ℤ)) b n : ℤ) : ZMod D) ∧
    ((sh (2 * (a : ℤ) + b) b n : ℤ) : ZMod D) = ((sh (2 + (b : ℤ)) b n : ℤ) : ZMod D) := by
  have ha' : (a : ZMod D) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff a 1 D).mpr ha
    simpa using this
  constructor
  · have h1 := map_ph (Int.castRingHom (ZMod D)) (2 * (a : ℤ) + b) b n
    have h2 := map_ph (Int.castRingHom (ZMod D)) (2 + (b : ℤ)) b n
    simp [ha'] at h1 h2
    rw [h1, h2]
  · have h1 := map_sh (Int.castRingHom (ZMod D)) (2 * (a : ℤ) + b) b n
    have h2 := map_sh (Int.castRingHom (ZMod D)) (2 + (b : ℤ)) b n
    simp [ha'] at h1 h2
    rw [h1, h2]

theorem pow_log_sound {n B T k a b L l p p' q q' P P' r r' : ℕ}
    (hB : ∀ q : ℕ, q.Prime → q ∣ B → 2 * (n + 1) < q) (hk : k ≤ 2 * (n + 1) + 1)
    (ha : a ≡ 1 [MOD B ^ k]) (hb : B ∣ b) (hL : L ≤ l) (hl : (n + 1).factorial ≤ l)
    (hLB : Nat.Coprime L B)
    (h1 : LD n a B L l p p' q q') (h2 : LD n a b L l P P' r r')
    (hT : r * p ≡ T * (q * P) [MOD B ^ k]) : 1 + b ≡ (1 + B) ^ T [MOD B ^ k] := by
  have u1 := h1.unique hL hl
  have u2 := h2.unique hL hl
  have e1 : ((n + 1).factorial : ℤ) * p = ph (2 * (a : ℤ) + B) B (n + 1) := by
    rw [h1.hp]; exact cen_ph' a B (n + 1)
  have e2 : ((n + 1).factorial : ℤ) * P = ph (2 * (a : ℤ) + b) b (n + 1) := by
    rw [h2.hp]; exact cen_ph' a b (n + 1)
  set F : ℤ := ((n + 1).factorial : ℤ)
  have hT' : ((B ^ k : ℕ) : ℤ) ∣ (r : ℤ) * p - T * (q * P) := by
    have := (Nat.modEq_iff_dvd.mp hT.symm)
    exact_mod_cast this
  have h3 : ((B ^ k : ℕ) : ℤ) ∣ L * (sh (2 * (a : ℤ) + b) b (n + 1) * ph (2 * (a : ℤ) + B) B (n + 1) -
      T * sh (2 * (a : ℤ) + B) B (n + 1) * ph (2 * (a : ℤ) + b) b (n + 1)) := by
    have : L * (sh (2 * (a : ℤ) + b) b (n + 1) * ph (2 * (a : ℤ) + B) B (n + 1) -
      T * sh (2 * (a : ℤ) + B) B (n + 1) * ph (2 * (a : ℤ) + b) b (n + 1)) =
        F * F * ((r : ℤ) * p - T * (q * P)) := by
      rw [← e1, ← e2]
      linear_combination (-F * p) * u2 + (T * F * P : ℤ) * u1
    rw [this]
    exact hT'.mul_left _
  have hcop : IsCoprime ((B ^ k : ℕ) : ℤ) (L : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.Coprime.pow_right k hLB).symm
  have h4 := hcop.dvd_of_dvd_mul_left h3
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
  have c1 := sh_congr (B ^ k) a ha B (n + 1)
  have c2 := sh_congr (B ^ k) a ha b (n + 1)
  push_cast at h4
  rw [c1.1, c1.2, c2.1, c2.2] at h4
  have h5 : ((B ^ k : ℕ) : ℤ) ∣ sh (2 + (b : ℤ)) b (n + 1) * ph (2 + (B : ℤ)) B (n + 1) -
      T * sh (2 + (B : ℤ)) B (n + 1) * ph (2 + (b : ℤ)) b (n + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h4
  push_cast at h5
  have h6 := log_sound B T (n + 1) k b (by omega) hk hB (by exact_mod_cast hb) h5
  apply (Nat.modEq_iff_dvd.mpr _).symm
  push_cast
  have : (1 + (b : ℤ)) - (1 + (B : ℤ)) ^ T = b - ((1 + (B : ℤ)) ^ T - 1) := by ring
  rw [this]; exact h6

/-- Existence of the approximate logarithm. -/
theorem LD.exists (n a b l : ℕ) (hb : 0 < b) (big : 2 * l ^ 3 * b ^ (2 * n + 2) < a) :
    ∃ q q', LD n a b (n + 1).factorial l (cen a (a + b) (n + 1)) (cen a (a + b) n) q q' ∧
      (q : ℤ) = sh (2 * (a : ℤ) + b) b (n + 1) := by
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (sh_nonneg a b (n + 1))
  obtain ⟨q', hq'⟩ := Int.eq_ofNat_of_zero_le (sh_nonneg a b n)
  refine ⟨q, (n + 1) * q', ⟨rfl, rfl, ?_, ?_, big, hb⟩, hq.symm⟩
  · have := cas_true a b n
    rw [hq, hq'] at this
    exact_mod_cast this
  · have h1 := sh_le a b (n + 1)
    rw [← cen_ph', hq] at h1
    have : (a : ℤ) * q ≤ b * (n + 1).factorial * cen a (a + b) (n + 1) := by
      calc _ ≤ _ := h1
        _ = _ := by ring
    exact_mod_cast this

theorem pow_log_complete (n B T k a b l : ℕ) (hB0 : 0 < B) (hcop : Nat.Coprime (n + 1).factorial B)
    (hk : k ≤ 2 * (n + 1) + 1)
    (ha : a ≡ 1 [MOD B ^ k]) (hb0 : 0 < b)
    (big1 : 2 * l ^ 3 * B ^ (2 * n + 2) < a) (big2 : 2 * l ^ 3 * b ^ (2 * n + 2) < a)
    (h : 1 + b ≡ (1 + B) ^ T [MOD B ^ k]) :
    ∃ q q' r r', LD n a B (n + 1).factorial l (cen a (a + B) (n + 1)) (cen a (a + B) n) q q' ∧
      LD n a b (n + 1).factorial l (cen a (a + b) (n + 1)) (cen a (a + b) n) r r' ∧
      r * cen a (a + B) (n + 1) ≡ T * (q * cen a (a + b) (n + 1)) [MOD B ^ k] := by
  obtain ⟨q, q', hq, hq2⟩ := LD.exists n a B l hB0 big1
  obtain ⟨r, r', hr, hr2⟩ := LD.exists n a b l hb0 big2
  refine ⟨q, q', r, r', hq, hr, ?_⟩
  have h6 : (B : ℤ) ^ k ∣ b - ((1 + (B : ℤ)) ^ T - 1) := by
    have := Nat.modEq_iff_dvd.mp h.symm
    push_cast at this
    have e : (b : ℤ) - ((1 + (B : ℤ)) ^ T - 1) = (1 + (b : ℤ)) - (1 + (B : ℤ)) ^ T := by ring
    rw [e]; exact this
  have h5 := log_complete B T (n + 1) k b hk h6
  have h4 : (((sh (2 + (b : ℤ)) b (n + 1) * ph (2 + (B : ℤ)) B (n + 1) -
      T * sh (2 + (B : ℤ)) B (n + 1) * ph (2 + (b : ℤ)) b (n + 1) : ℤ)) : ZMod (B ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact h5
  have c1 := sh_congr (B ^ k) a ha B (n + 1)
  have c2 := sh_congr (B ^ k) a ha b (n + 1)
  push_cast at h4
  rw [← c1.1, ← c1.2, ← c2.1, ← c2.2] at h4
  have h3 : ((B ^ k : ℕ) : ℤ) ∣ sh (2 * (a : ℤ) + b) b (n + 1) * ph (2 * (a : ℤ) + B) B (n + 1) -
      T * sh (2 * (a : ℤ) + B) B (n + 1) * ph (2 * (a : ℤ) + b) b (n + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact h4
  rw [← cen_ph', ← cen_ph', ← hq2, ← hr2] at h3
  have hc2 : IsCoprime ((B ^ k : ℕ) : ℤ) ((n + 1).factorial : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.Coprime.pow_right k hcop).symm
  have h7 : ((B ^ k : ℕ) : ℤ) ∣ ((n + 1).factorial : ℤ) *
      ((r * cen a (a + B) (n + 1) : ℕ) - (T * (q * cen a (a + b) (n + 1)) : ℕ) : ℤ) := by
    convert h3 using 1
    push_cast; ring
  have h8 := hc2.dvd_of_dvd_mul_left h7
  exact (Nat.modEq_iff_dvd.mpr h8).symm

end ShortNPD
