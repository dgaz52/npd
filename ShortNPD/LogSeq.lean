/-
Legendre-type approximations to the logarithm, algebraically.

`ph e β n` and `sh e β n` solve the same three-term recurrence.  For `e = 2 + z`, `β = z` the
quotient `sh / ph` agrees with `log (1 + z)` up to order `z ^ (2 n)`.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic

@[expose] public section

namespace ShortNPD
open Polynomial

section seq
variable {R : Type*} [CommRing R]

/-- The three-term recurrence. -/
def rec3 (e β x0 x1 : R) : ℕ → R
  | 0 => x0
  | 1 => x1
  | n + 2 => (2 * (n : R) + 3) * e * rec3 e β x0 x1 (n + 1) -
      ((n : R) + 1) ^ 2 * β ^ 2 * rec3 e β x0 x1 n

def ph (e β : R) : ℕ → R := rec3 e β 1 e

def sh (e β : R) : ℕ → R := rec3 e β 0 (2 * β)

theorem ph_zero (e β : R) : ph e β 0 = 1 := rfl
theorem ph_one (e β : R) : ph e β 1 = e := rfl
theorem ph_add_two (e β : R) (n : ℕ) : ph e β (n + 2) =
    (2 * (n : R) + 3) * e * ph e β (n + 1) - ((n : R) + 1) ^ 2 * β ^ 2 * ph e β n := rfl
theorem sh_zero (e β : R) : sh e β 0 = 0 := rfl
theorem sh_one (e β : R) : sh e β 1 = 2 * β := rfl
theorem sh_add_two (e β : R) (n : ℕ) : sh e β (n + 2) =
    (2 * (n : R) + 3) * e * sh e β (n + 1) - ((n : R) + 1) ^ 2 * β ^ 2 * sh e β n := rfl

theorem casorati (e β : R) (n : ℕ) : ph e β n * sh e β (n + 1) - ph e β (n + 1) * sh e β n =
    2 * (n.factorial : R) ^ 2 * β ^ (2 * n + 1) := by
  induction n with
  | zero => simp [ph_zero, ph_one, sh_zero, sh_one]
  | succ n ih =>
    rw [ph_add_two, sh_add_two, Nat.factorial_succ]
    push_cast
    linear_combination ((n : R) + 1) ^ 2 * β ^ 2 * ih

theorem map_ph {S : Type*} [CommRing S] (f : R →+* S) (e β : R) (n : ℕ) :
    f (ph e β n) = ph (f e) (f β) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ph_zero]
  | one => simp [ph_one]
  | more n h1 h2 => rw [ph_add_two, ph_add_two]; simp [h1, h2, map_ofNat f]

theorem map_sh {S : Type*} [CommRing S] (f : R →+* S) (e β : R) (n : ℕ) :
    f (sh e β n) = sh (f e) (f β) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sh_zero]
  | one => simp [sh_one, map_ofNat f]
  | more n h1 h2 => rw [sh_add_two, sh_add_two]; simp [h1, h2, map_ofNat f]

end seq

/-! ### The differential identities -/

/-- The polynomials. -/
noncomputable def php (n : ℕ) : ℤ[X] := ph (2 + X) X n
noncomputable def shp (n : ℕ) : ℤ[X] := sh (2 + X) X n

theorem php_rec (n : ℕ) : php (n + 2) = (2 * (n : ℤ[X]) + 3) * (2 + X) * php (n + 1) -
    ((n : ℤ[X]) + 1) ^ 2 * X ^ 2 * php n := rfl
theorem shp_rec (n : ℕ) : shp (n + 2) = (2 * (n : ℤ[X]) + 3) * (2 + X) * shp (n + 1) -
    ((n : ℤ[X]) + 1) ^ 2 * X ^ 2 * shp n := rfl

theorem deriv_php (n : ℕ) :
    2 * (1 + X) * derivative (php (n + 1)) =
      ((n : ℤ[X]) + 1) * php (n + 1) + ((n : ℤ[X]) + 1) ^ 2 * X * php n ∧
    2 * (1 + X) * X * derivative (php n) =
      (n : ℤ[X]) * X * php n + (2 * (n : ℤ[X]) + 1) * (2 + X) * php n - php (n + 1) := by
  induction n with
  | zero =>
    have h0 : php 0 = 1 := rfl
    have h1 : php 1 = 2 + X := rfl
    have h2 : derivative (2 + X : ℤ[X]) = 1 := by
      rw [derivative_add, derivative_X, derivative_ofNat, zero_add]
    constructor
    · rw [zero_add, h0, h1, h2]; simp; ring
    · rw [zero_add, h0, h1]; simp
  | succ n ih =>
    obtain ⟨hA, hC⟩ := ih
    have h2 : derivative (2 + X : ℤ[X]) = 1 := by
      rw [derivative_add, derivative_X, derivative_ofNat, zero_add]
    have hD : derivative (php (n + 2)) = (2 * (n : ℤ[X]) + 3) * (php (n + 1) +
        (2 + X) * derivative (php (n + 1))) -
        ((n : ℤ[X]) + 1) ^ 2 * (2 * X * php n + X ^ 2 * derivative (php n)) := by
      have e1 : php (n + 2) = C (2 * (n : ℤ) + 3) * ((2 + X) * php (n + 1)) -
          C (((n : ℤ) + 1) ^ 2) * (X ^ 2 * php n) := by
        rw [php_rec]; simp; ring
      rw [e1, derivative_sub, derivative_C_mul, derivative_C_mul, derivative_mul, derivative_mul, h2,
        derivative_X_pow]
      simp
    constructor
    · show 2 * (1 + X) * derivative (php (n + 2)) = _
      rw [hD, php_rec]
      push_cast
      linear_combination (2 * (n : ℤ[X]) + 3) * (2 + X) * hA - ((n : ℤ[X]) + 1) ^ 2 * X * hC
    · show _ = _ - php (n + 2)
      rw [php_rec]
      push_cast
      linear_combination X * hA

theorem deriv_shp (n : ℕ) :
    2 * (1 + X) * derivative (shp (n + 1)) =
      ((n : ℤ[X]) + 1) * shp (n + 1) + ((n : ℤ[X]) + 1) ^ 2 * X * shp n + 2 * php (n + 1) ∧
    2 * (1 + X) * X * derivative (shp n) =
      (n : ℤ[X]) * X * shp n + (2 * (n : ℤ[X]) + 1) * (2 + X) * shp n - shp (n + 1) +
        2 * X * php n := by
  induction n with
  | zero =>
    have h0 : shp 0 = 0 := rfl
    have h1 : shp 1 = 2 * X := rfl
    have g0 : php 0 = 1 := rfl
    have g1 : php 1 = 2 + X := rfl
    have h2 : derivative (2 * X : ℤ[X]) = 2 := by
      rw [derivative_mul, derivative_X, derivative_ofNat]; ring
    constructor
    · rw [zero_add, h0, h1, h2, g1]; simp; ring
    · rw [zero_add, h0, h1, g0]; simp
  | succ n ih =>
    obtain ⟨hA, hC⟩ := ih
    have h2 : derivative (2 + X : ℤ[X]) = 1 := by
      rw [derivative_add, derivative_X, derivative_ofNat, zero_add]
    have hD : derivative (shp (n + 2)) = (2 * (n : ℤ[X]) + 3) * (shp (n + 1) +
        (2 + X) * derivative (shp (n + 1))) -
        ((n : ℤ[X]) + 1) ^ 2 * (2 * X * shp n + X ^ 2 * derivative (shp n)) := by
      have e1 : shp (n + 2) = C (2 * (n : ℤ) + 3) * ((2 + X) * shp (n + 1)) -
          C (((n : ℤ) + 1) ^ 2) * (X ^ 2 * shp n) := by
        rw [shp_rec]; simp; ring
      rw [e1, derivative_sub, derivative_C_mul, derivative_C_mul, derivative_mul, derivative_mul, h2,
        derivative_X_pow]
      simp
    constructor
    · show 2 * (1 + X) * derivative (shp (n + 2)) = _ + 2 * php (n + 2)
      rw [hD, php_rec, shp_rec]
      push_cast
      linear_combination (2 * (n : ℤ[X]) + 3) * (2 + X) * hA - ((n : ℤ[X]) + 1) ^ 2 * X * hC
    · show _ = _ - shp (n + 2) + _
      rw [shp_rec]
      push_cast
      linear_combination X * hA

theorem wronski (n : ℕ) : (1 + X) * (derivative (shp n) * php n - shp n * derivative (php n)) =
    php n ^ 2 - (n.factorial : ℤ[X]) ^ 2 * X ^ (2 * n) := by
  rcases n with _ | n
  · have h0 : shp 0 = 0 := rfl
    have g0 : php 0 = 1 := rfl
    simp [h0, g0]
  · have hA := (deriv_php n).1
    have hB := (deriv_shp n).1
    have hc : php n * shp (n + 1) - php (n + 1) * shp n =
        2 * (n.factorial : ℤ[X]) ^ 2 * X ^ (2 * n + 1) := casorati (2 + X) X n
    have h2 : (2 : ℤ[X]) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2
    rw [Nat.factorial_succ]
    push_cast
    linear_combination php (n + 1) * hB - shp (n + 1) * hA - ((n : ℤ[X]) + 1) ^ 2 * X * hc

/-! ### Powers -/

theorem dvd_of_wronski (F G : ℤ[X]) (m : ℕ) (h0 : F.coeff 0 = 0) (hG : G.coeff 0 ≠ 0)
    (h : X ^ m ∣ (1 + X) * (derivative F * G - F * derivative G)) : X ^ (m + 1) ∣ F := by
  have key : ∀ j ≤ m, X ^ (j + 1) ∣ F := by
    intro j
    induction j with
    | zero => intro _; rw [zero_add, pow_one]; exact X_dvd_iff.mpr h0
    | succ j ih =>
      intro hj
      obtain ⟨h', hh⟩ := ih (by omega)
      have h1 : X ^ (j + 1) ∣ (1 + X) * (derivative F * G - F * derivative G) :=
        (pow_dvd_pow X (by omega)).trans h
      have h2 : (1 + X) * (derivative F * G - F * derivative G) =
          X ^ j * ((1 + X) * (((j : ℤ[X]) + 1) * h' * G)) +
          X ^ (j + 1) * ((1 + X) * (derivative h' * G - h' * derivative G)) := by
        rw [hh, derivative_mul, derivative_X_pow]
        simp
        ring
      rw [h2] at h1
      have h3 := (dvd_add_left (Dvd.intro _ rfl)).mp h1
      rw [pow_succ] at h3
      have h4 : X ∣ (1 + X) * (((j : ℤ[X]) + 1) * h' * G) :=
        (mul_dvd_mul_iff_left (pow_ne_zero j X_ne_zero)).mp h3
      rw [X_dvd_iff] at h4
      simp only [mul_coeff_zero, coeff_add, Polynomial.coeff_one_zero, coeff_X_zero, coeff_natCast_ite,
        if_true] at h4
      have h5 : h'.coeff 0 = 0 := by
        have : ((j : ℤ) + 1) * h'.coeff 0 * G.coeff 0 = 0 := by simpa using h4
        rcases mul_eq_zero.mp this with h6 | h6
        · rcases mul_eq_zero.mp h6 with h7 | h7
          · omega
          · exact h7
        · exact absurd h6 hG
      obtain ⟨h'', hh'⟩ := X_dvd_iff.mpr h5
      exact ⟨h'', by rw [hh, hh']; ring⟩
  exact key m le_rfl

theorem shp_coeff_zero (n : ℕ) : (shp n).coeff 0 = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [show shp 0 = 0 from rfl]
  | one => simp [show shp 1 = 2 * X from rfl]
  | more n h1 h2 => rw [shp_rec]; simp [mul_coeff_zero, h1, h2]

/-- `2 * 6 * 10 * ...` -/
def oddProd : ℕ → ℤ
  | 0 => 1
  | n + 1 => 2 * (2 * n + 1) * oddProd n

theorem php_coeff_zero (n : ℕ) : (php n).coeff 0 = oddProd n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [show php 0 = 1 from rfl, oddProd]
  | one =>
    have : php 1 = C 2 + X := rfl
    rw [this]; simp [oddProd]
  | more n h1 h2 =>
    have : php (n + 2) = C ((2 * (n : ℤ) + 3) * 2) * php (n + 1) +
        X * ((2 * (n : ℤ[X]) + 3) * php (n + 1) - ((n : ℤ[X]) + 1) ^ 2 * X * php n) := by
      rw [php_rec]; simp; ring
    rw [this, coeff_add, coeff_C_mul, h2, coeff_X_mul_zero]
    simp only [oddProd]; push_cast; ring

theorem oddProd_ne (n : ℕ) : oddProd n ≠ 0 := by
  induction n with
  | zero => simp [oddProd]
  | succ n ih => simp only [oddProd]; exact mul_ne_zero (by omega) ih

theorem coprime_oddProd (B : ℕ) (m : ℕ) (hB : ∀ q : ℕ, q.Prime → q ∣ B → 2 * m < q) (hm : 0 < m)
    (n : ℕ) (hn : n ≤ m) : IsCoprime (oddProd n) (B : ℤ) := by
  have key : ∀ k : ℕ, 0 < k → k ≤ 2 * m → IsCoprime (k : ℤ) (B : ℤ) := by
    intro k hk hk2
    rw [Nat.isCoprime_iff_coprime]
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    have := hB q hq h2
    have := Nat.le_of_dvd hk h1
    omega
  induction n with
  | zero => exact isCoprime_one_left
  | succ n ih =>
    simp only [oddProd]
    refine IsCoprime.mul_left (IsCoprime.mul_left ?_ ?_) (ih (by omega))
    · exact_mod_cast key 2 (by omega) (by omega)
    · exact_mod_cast key (2 * n + 1) (by omega) (by omega)

theorem shp_coeff_one (n : ℕ) (hn : 0 < n) : (shp n).coeff 1 = oddProd n := by
  have h := congrArg (fun f : ℤ[X] => f.coeff 0) (wronski n)
  simp only [mul_coeff_zero, coeff_sub, coeff_add, Polynomial.coeff_one_zero, coeff_X_zero, coeff_derivative,
    shp_coeff_zero, php_coeff_zero, pow_two (php n)] at h
  have h1 : (X ^ (2 * n) : ℤ[X]).coeff 0 = 0 := by
    rw [coeff_X_pow, if_neg (by omega)]
  rw [h1] at h
  simp at h
  rcases h with h | h
  · exact h
  · exact absurd h (oddProd_ne n)

theorem log_pow (T n : ℕ) :
    X ^ (2 * n + 1) ∣ (shp n).comp ((1 + X) ^ T - 1) * php n -
      (T : ℤ[X]) * shp n * (php n).comp ((1 + X) ^ T - 1) := by
  set Z : ℤ[X] := (1 + X) ^ T - 1 with hZ
  have hXZ : (X : ℤ[X]) ∣ Z := by
    have := sub_dvd_pow_sub_pow (1 + X : ℤ[X]) 1 T
    simpa [hZ] using this
  have hZ0 : Z.eval 0 = 0 := by simp [hZ]
  have hc : ∀ f : ℤ[X], (f.comp Z).coeff 0 = f.coeff 0 := by
    intro f
    rw [coeff_zero_eq_eval_zero, eval_comp, hZ0, ← coeff_zero_eq_eval_zero]
  apply dvd_of_wronski _ (php n * (php n).comp Z)
  · simp [mul_coeff_zero, hc, shp_coeff_zero]
  · rw [mul_coeff_zero, hc, php_coeff_zero]
    exact mul_ne_zero (oddProd_ne n) (oddProd_ne n)
  · have hW := wronski n
    have hWZ : (1 + Z) * ((derivative (shp n)).comp Z * (php n).comp Z -
        (shp n).comp Z * (derivative (php n)).comp Z) =
        (php n).comp Z ^ 2 - (n.factorial : ℤ[X]) ^ 2 * Z ^ (2 * n) := by
      have := congrArg (fun f => f.comp Z) hW
      simpa using this
    have hdZ : (1 + X) * derivative Z = (T : ℤ[X]) * (1 + Z) := by
      rcases T with _ | T
      · simp [hZ]
      · rw [hZ, derivative_sub, derivative_one, derivative_pow_succ]
        simp
        ring
    have e : (1 + X) * (derivative ((shp n).comp Z * php n - (T : ℤ[X]) * shp n * (php n).comp Z) *
        (php n * (php n).comp Z) - ((shp n).comp Z * php n - (T : ℤ[X]) * shp n * (php n).comp Z) *
        derivative (php n * (php n).comp Z)) =
        (T : ℤ[X]) * (n.factorial : ℤ[X]) ^ 2 *
          (X ^ (2 * n) * (php n).comp Z ^ 2 - Z ^ (2 * n) * php n ^ 2) := by
      simp only [derivative_sub, derivative_mul, derivative_comp, derivative_natCast]
      linear_combination (php n) ^ 2 * ((derivative (shp n)).comp Z * (php n).comp Z -
        (shp n).comp Z * (derivative (php n)).comp Z) * hdZ + (T : ℤ[X]) * (php n) ^ 2 * hWZ -
        (T : ℤ[X]) * (php n).comp Z ^ 2 * hW
    rw [e]
    refine Dvd.dvd.mul_left (dvd_sub (Dvd.intro _ rfl) ?_) _
    exact (pow_dvd_pow_of_dvd hXZ _).mul_right _

theorem eval_php (x : ℤ) (n : ℕ) : (php n).eval x = ph (2 + x) x n := by
  have := map_ph (evalRingHom x) (2 + X) X n
  simpa [php] using this

theorem eval_shp (x : ℤ) (n : ℕ) : (shp n).eval x = sh (2 + x) x n := by
  have := map_sh (evalRingHom x) (2 + X) X n
  simpa [shp] using this

/-! ### Injectivity -/

theorem log_inj (s p : ℤ[X]) (B z z' : ℤ) (k : ℕ) (hz : B ∣ z) (hz' : B ∣ z') (hs : s.coeff 0 = 0)
    (h1 : IsCoprime (s.coeff 1) B) (h2 : IsCoprime (p.coeff 0) B)
    (h : B ^ k ∣ s.eval z * p.eval z' - s.eval z' * p.eval z) : B ^ k ∣ z - z' := by
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr hs
  have hr0 : r.coeff 0 = s.coeff 1 := by rw [hr, coeff_X_mul]
  have ev : ∀ (f : ℤ[X]) (x : ℤ), B ∣ x → B ∣ f.eval x - f.coeff 0 := by
    intro f x hx
    have := sub_dvd_eval_sub x 0 f
    rw [sub_zero, ← coeff_zero_eq_eval_zero] at this
    exact hx.trans this
  obtain ⟨A, hA⟩ := sub_dvd_eval_sub z z' r
  obtain ⟨A', hA'⟩ := sub_dvd_eval_sub z z' p
  have e : s.eval z * p.eval z' - s.eval z' * p.eval z =
      (z - z') * ((r.eval z + z' * A) * p.eval z' - z' * r.eval z' * A') := by
    rw [hr]; simp only [eval_mul, eval_X]
    linear_combination (z' * p.eval z') * hA - z' * r.eval z' * hA'
  rw [e] at h
  obtain ⟨c, hc⟩ := ev r z hz
  obtain ⟨d, hd⟩ := ev p z' hz'
  obtain ⟨y, hy⟩ := hz'
  have hN : (r.eval z + z' * A) * p.eval z' - z' * r.eval z' * A' =
      s.coeff 1 * p.coeff 0 + B * (c * p.eval z' + s.coeff 1 * d + y * A * p.eval z' -
        y * r.eval z' * A') := by
    have h3 : r.eval z = s.coeff 1 + B * c := by rw [← hr0]; linarith
    have h4 : p.eval z' = p.coeff 0 + B * d := by linarith
    rw [h3]
    generalize hq : p.eval z' = P at *
    rw [hy]
    subst h4
    ring
  rw [hN] at h
  have hcop : IsCoprime (B ^ k) (s.coeff 1 * p.coeff 0 + B * (c * p.eval z' + s.coeff 1 * d +
      y * A * p.eval z' - y * r.eval z' * A')) := by
    apply IsCoprime.pow_left
    exact ((h1.mul_left h2).symm).add_mul_left_right _
  exact hcop.dvd_of_dvd_mul_right h

/-- If `b` has the same logarithm as `(1 + B) ^ T - 1`, they agree. -/
theorem log_sound (B : ℕ) (T n k : ℕ) (b : ℤ) (hn : 0 < n) (hk : k ≤ 2 * n + 1)
    (hB : ∀ q : ℕ, q.Prime → q ∣ B → 2 * n < q) (hb : (B : ℤ) ∣ b)
    (h : (B : ℤ) ^ k ∣ sh (2 + b) b n * ph (2 + (B : ℤ)) B n -
      T * sh (2 + (B : ℤ)) B n * ph (2 + b) b n) :
    (B : ℤ) ^ k ∣ b - ((1 + (B : ℤ)) ^ T - 1) := by
  set Z : ℤ := (1 + (B : ℤ)) ^ T - 1 with hZ
  have hBZ : (B : ℤ) ∣ Z := by
    have := sub_dvd_pow_sub_pow (1 + (B : ℤ)) 1 T
    simpa [hZ] using this
  have hu := coprime_oddProd B n hB hn n le_rfl
  have h1 : (B : ℤ) ^ k ∣ (shp n).eval Z * (php n).eval (B : ℤ) -
      T * (shp n).eval (B : ℤ) * (php n).eval Z := by
    obtain ⟨g, hg⟩ := log_pow T n
    have := congrArg (eval (B : ℤ)) hg
    simp only [eval_sub, eval_mul, eval_comp, eval_pow, eval_add, eval_one, eval_X,
      eval_natCast] at this
    rw [← hZ] at this
    rw [this]
    exact (pow_dvd_pow _ hk).mul_right _
  rw [← eval_php, ← eval_shp, ← eval_php, ← eval_shp] at h
  apply log_inj (shp n) (php n) B b Z k hb hBZ (shp_coeff_zero n)
  · rw [shp_coeff_one n hn]; exact hu
  · rw [php_coeff_zero]; exact hu
  · have hP : IsCoprime ((B : ℤ) ^ k) ((php n).eval (B : ℤ)) := by
      apply IsCoprime.pow_left
      have := sub_dvd_eval_sub (B : ℤ) 0 (php n)
      rw [sub_zero, ← coeff_zero_eq_eval_zero, php_coeff_zero] at this
      obtain ⟨c, hc⟩ := this
      have e : (php n).eval (B : ℤ) = oddProd n + B * c := by linarith
      rw [e]
      exact hu.symm.add_mul_left_right _
    apply hP.dvd_of_dvd_mul_left
    have e : (php n).eval (B : ℤ) * ((shp n).eval b * (php n).eval Z -
        (shp n).eval Z * (php n).eval b) =
        (php n).eval Z * ((shp n).eval b * (php n).eval (B : ℤ) -
          T * (shp n).eval (B : ℤ) * (php n).eval b) -
        (php n).eval b * ((shp n).eval Z * (php n).eval (B : ℤ) -
          T * (shp n).eval (B : ℤ) * (php n).eval Z) := by ring
    rw [e]
    exact dvd_sub (h.mul_left _) (h1.mul_left _)

/-- And conversely. -/
theorem log_complete (B : ℕ) (T n k : ℕ) (b : ℤ) (hk : k ≤ 2 * n + 1)
    (h : (B : ℤ) ^ k ∣ b - ((1 + (B : ℤ)) ^ T - 1)) :
    (B : ℤ) ^ k ∣ sh (2 + b) b n * ph (2 + (B : ℤ)) B n -
      T * sh (2 + (B : ℤ)) B n * ph (2 + b) b n := by
  set Z : ℤ := (1 + (B : ℤ)) ^ T - 1 with hZ
  have h1 : (B : ℤ) ^ k ∣ (shp n).eval Z * (php n).eval (B : ℤ) -
      T * (shp n).eval (B : ℤ) * (php n).eval Z := by
    obtain ⟨g, hg⟩ := log_pow T n
    have := congrArg (eval (B : ℤ)) hg
    simp only [eval_sub, eval_mul, eval_comp, eval_pow, eval_add, eval_one, eval_X,
      eval_natCast] at this
    rw [← hZ] at this
    rw [this]
    exact (pow_dvd_pow _ hk).mul_right _
  rw [← eval_php, ← eval_shp, ← eval_php, ← eval_shp]
  obtain ⟨c, hc⟩ := h.trans (sub_dvd_eval_sub b Z (shp n))
  obtain ⟨d, hd⟩ := h.trans (sub_dvd_eval_sub b Z (php n))
  have e : (shp n).eval b * (php n).eval (B : ℤ) - T * (shp n).eval (B : ℤ) * (php n).eval b =
      ((shp n).eval Z * (php n).eval (B : ℤ) - T * (shp n).eval (B : ℤ) * (php n).eval Z) +
      (B : ℤ) ^ k * (c * (php n).eval (B : ℤ) - T * (shp n).eval (B : ℤ) * d) := by
    linear_combination (php n).eval (B : ℤ) * hc - T * (shp n).eval (B : ℤ) * hd
  rw [e]
  exact dvd_add h1 (Dvd.intro _ rfl)

end ShortNPD
