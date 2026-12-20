/- The graph of `y = g ^ e`, by Pell equations. -/
module

public import ShortNPD.Basic
public import Mathlib.NumberTheory.PellMatiyasevic

@[expose] public section

namespace ShortNPD

open Pell

/-- A Pell pair in subtraction-free form comes from the Pell sequence. -/
theorem pell_index {a x z : ℕ} (a1 : 1 < a) (h : x * x + z * z = a * a * (z * z) + 1) :
    ∃ n, x = xn a1 n ∧ z = yn a1 n := by
  apply eq_pell a1
  show x * x - (a * a - 1) * z * z = 1
  obtain ⟨d, hd⟩ : ∃ d, a * a = d + 1 := ⟨a * a - 1, by have := Nat.mul_le_mul a1.le a1.le; omega⟩
  rw [hd] at h ⊢
  have : (d + 1) * (z * z) = d * z * z + z * z := by ring
  simp only [Nat.add_sub_cancel]
  omega

theorem pell_pair {a : ℕ} (a1 : 1 < a) (n : ℕ) :
    xn a1 n * xn a1 n + yn a1 n * yn a1 n = a * a * (yn a1 n * yn a1 n) + 1 := by
  have h : xn a1 n * xn a1 n - (a * a - 1) * yn a1 n * yn a1 n = 1 := pell_eq a1 n
  obtain ⟨d, hd⟩ : ∃ d, a * a = d + 1 := ⟨a * a - 1, by have := Nat.mul_le_mul a1.le a1.le; omega⟩
  rw [hd] at h ⊢
  simp only [Nat.add_sub_cancel] at h
  have : (d + 1) * (yn a1 n * yn a1 n) = d * yn a1 n * yn a1 n + yn a1 n * yn a1 n := by ring
  omega

theorem xn_le {a : ℕ} (a1 : 1 < a) (n : ℕ) : xn a1 n ≤ (2 * a) ^ n := by
  have key : ∀ n, xn a1 (n + 1) ≤ 2 * a * xn a1 n := by
    intro n
    cases n with
    | zero => simp; omega
    | succ n => exact Nat.le.intro (xn_succ_succ a1 n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_comm]
    exact (key n).trans (Nat.mul_le_mul_left _ ih)

theorem yn_le_xn {a : ℕ} (a1 : 1 < a) (n : ℕ) : yn a1 n ≤ xn a1 n := by
  have h := pell_pair a1 n
  have h2 : 2 * (yn a1 n * yn a1 n) ≤ a * a * (yn a1 n * yn a1 n) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith

/-- Soundness of the power gadget. -/
theorem pow_sound {g e y x0 z0 A x z m : ℕ} (hg : 0 < g)
    (h1 : x0 * x0 + z0 * z0 = (g + e + 2) * (g + e + 2) * (z0 * z0) + 1)
    (h2 : z0 ≡ e [MOD g + e + 1])
    (hA : x0 + y + g * g + e ≤ A)
    (h3 : x * x + z * z = (A + 2) * (A + 2) * (z * z) + 1)
    (h4 : z ≡ e [MOD A + 1])
    (h5 : x < 2 ^ A)
    (hm : m + g * g + 1 = 2 * (A + 2) * g)
    (h6 : x + z * g ≡ z * (A + 2) + y [MOD m]) : y = g ^ e := by
  obtain ⟨n0, hx0, hz0⟩ := pell_index (by omega : 1 < g + e + 2) h1
  obtain ⟨n, hx, hz⟩ := pell_index (by omega : 1 < A + 2) h3
  -- the first index is at least `e`
  have hn0 : e ≤ n0 := by
    have := yn_modEq_a_sub_one (by omega : 1 < g + e + 2) n0
    rw [← hz0] at this
    have h7 : n0 ≡ e [MOD g + e + 1] := this.symm.trans h2
    have h8 : n0 % (g + e + 1) = e := by rw [h7, Nat.mod_eq_of_lt (by omega)]
    rw [← h8]; exact Nat.mod_le _ _
  have hge : g ^ e ≤ x0 := by
    calc g ^ e ≤ (g + e + 2) ^ e := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + e + 2) ^ n0 := Nat.pow_le_pow_right (by omega) hn0
      _ ≤ x0 := by rw [hx0]; exact xn_ge_a_pow _ _
  -- the second index equals `e`
  have hn : n = e := by
    have hnA : n < A := by
      have : 2 ^ n ≤ x := by
        rw [hx]
        exact (Nat.pow_le_pow_left (by omega) n).trans (xn_ge_a_pow (by omega : 1 < A + 2) n)
      exact (Nat.pow_lt_pow_iff_right (by omega)).mp (this.trans_lt h5)
    have := yn_modEq_a_sub_one (by omega : 1 < A + 2) n
    rw [← hz] at this
    have h7 : n ≡ e [MOD A + 1] := this.symm.trans h4
    exact Nat.ModEq.eq_of_lt_of_lt h7 (by omega) (by omega)
  subst hn
  have hd := x_sub_y_dvd_pow (by omega : 1 < A + 2) g n
  have hxz : xz (by omega : 1 < A + 2) n = (x : ℤ) := by rw [hx]; rfl
  have hyz : yz (by omega : 1 < A + 2) n = (z : ℤ) := by rw [hz]; rfl
  rw [hxz, hyz] at hd
  have hmz : (m : ℤ) = 2 * ((A + 2 : ℕ) : ℤ) * g - g * g - 1 := by
    have : ((m + g * g + 1 : ℕ) : ℤ) = ((2 * (A + 2) * g : ℕ) : ℤ) := by rw [hm]
    push_cast at this ⊢; linarith
  rw [← hmz] at hd
  have h6' : (m : ℤ) ∣ ((z * (A + 2) + y : ℕ) : ℤ) - ((x + z * g : ℕ) : ℤ) :=
    (Nat.modEq_iff_dvd).mp h6
  have hdiff : (m : ℤ) ∣ (y : ℤ) - (g ^ n : ℕ) := by
    have := dvd_sub h6' hd
    have e1 : ((z * (A + 2) + y : ℕ) : ℤ) - ((x + z * g : ℕ) : ℤ) -
        ((z : ℤ) * (((A + 2 : ℕ) : ℤ) - g) + ((g ^ n : ℕ) : ℤ) - x) = (y : ℤ) - (g ^ n : ℕ) := by
      push_cast; ring
    rwa [e1] at this
  have hmA : A < m := by nlinarith [Nat.mul_le_mul_left A hg, Nat.mul_le_mul hg hg]
  have : g ^ n ≡ y [MOD m] := (Nat.modEq_iff_dvd).mpr hdiff
  exact (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)).symm

/-- Completeness of the power gadget. -/
theorem pow_complete (g e u : ℕ) (hg : 0 < g) : ∃ x0 z0 x z m : ℕ,
    let y := g ^ e
    let A := x0 + y + g * g + e + u
    x0 * x0 + z0 * z0 = (g + e + 2) * (g + e + 2) * (z0 * z0) + 1 ∧
    z0 ≡ e [MOD g + e + 1] ∧
    x * x + z * z = (A + 2) * (A + 2) * (z * z) + 1 ∧
    z ≡ e [MOD A + 1] ∧
    m + g * g + 1 = 2 * (A + 2) * g ∧
    x + z * g ≡ z * (A + 2) + y [MOD m] ∧
    x0 ≤ (2 * (g + e + 2)) ^ e ∧ z0 ≤ x0 ∧ x ≤ (2 * (A + 2)) ^ e ∧ z ≤ x := by
  have c1 : 1 < g + e + 2 := by omega
  refine ⟨xn c1 e, yn c1 e, ?_⟩
  set x0 := xn c1 e
  set A := x0 + g ^ e + g * g + e + u with hA
  have a1 : 1 < A + 2 := by omega
  have hle : g * g + 1 ≤ 2 * (A + 2) * g := by
    have h1 := Nat.le_mul_of_pos_right (A + 2) hg
    have h2 : 2 * (A + 2) * g = (A + 2) * g + (A + 2) * g := by ring
    omega
  refine ⟨xn a1 e, yn a1 e, 2 * (A + 2) * g - (g * g + 1), pell_pair c1 e,
    yn_modEq_a_sub_one c1 e, pell_pair a1 e, yn_modEq_a_sub_one a1 e,
    by rw [add_assoc]; exact Nat.sub_add_cancel hle, ?_, xn_le c1 e,
    yn_le_xn c1 e, xn_le a1 e, yn_le_xn a1 e⟩
  rw [Nat.modEq_iff_dvd]
  have hd := x_sub_y_dvd_pow a1 g e
  have hxz : xz a1 e = (xn a1 e : ℤ) := rfl
  have hyz : yz a1 e = (yn a1 e : ℤ) := rfl
  rw [hxz, hyz] at hd
  have hmz : ((2 * (A + 2) * g - (g * g + 1) : ℕ) : ℤ) = 2 * ((A + 2 : ℕ) : ℤ) * g - g * g - 1 := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hmz]
  have e1 : ((yn a1 e * (A + 2) + g ^ e : ℕ) : ℤ) - ((xn a1 e + yn a1 e * g : ℕ) : ℤ) =
      (yn a1 e : ℤ) * (((A + 2 : ℕ) : ℤ) - g) + ((g ^ e : ℕ) : ℤ) - (xn a1 e : ℤ) := by
    push_cast; ring
  rw [e1]; exact hd

/-- Names of the unknowns of the power gadget. -/
inductive PwU | x0 | z0 | u | x | z | m
  deriving DecidableEq

instance : Fintype PwU := ⟨{.x0, .z0, .u, .x, .z, .m}, fun x => by cases x <;> simp⟩

/-- Scale of the power gadget. -/
def pwP (N : ℕ) : ℕ := ((N + 3) ^ 2 + 4) * (N + 2) + 5

theorem pwP_pb : PB pwP :=
  (((((PB.id.add (PB.const 3)).pow 2).add (PB.const 4)).mul (PB.id.add (PB.const 2))).add
    (PB.const 5))

theorem le_pwP (N : ℕ) : N ≤ pwP N := by
  unfold pwP; nlinarith

theorem two_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h

set_option maxHeartbeats 1600000 in
theorem Short.powVar : Short (ι := Fin 3) (fun v => 0 < v 0 ∧ v 2 = v 0 ^ v 1)
    (fun N v => (0 < v 0 ∧ v 2 = v 0 ^ v 1) ∧ v 1 ≤ N ∧ v 0 < 2 ^ N) := by
  let g : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inl 0)
  let e : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inl 1)
  let y : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inl 2)
  let x0 : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inr PwU.x0)
  let z0 : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inr PwU.z0)
  let u : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inr PwU.u)
  let x : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inr PwU.x)
  let z : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inr PwU.z)
  let m : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => w (Sum.inr PwU.m)
  let A : (Fin 3 ⊕ PwU → ℕ) → ℕ := fun w => x0 w + y w + g w * g w + e w + u w
  have ig : IsN g := IsN.var _
  have ie : IsN e := IsN.var _
  have iy : IsN y := IsN.var _
  have ix0 : IsN x0 := IsN.var _
  have iz0 : IsN z0 := IsN.var _
  have iu : IsN u := IsN.var _
  have ix : IsN x := IsN.var _
  have iz : IsN z := IsN.var _
  have im : IsN m := IsN.var _
  have iA : IsN A := (((ix0.add iy).add (ig.mul ig)).add ie).add iu
  have ic2 := fun k => IsN.const (ι := Fin 3 ⊕ PwU) k
  have c0 := (Short.lt (ic2 0) ig).scale pwP pwP_pb le_pwP
  have c1 := Short.eq ((ix0.mul ix0).add (iz0.mul iz0))
    ((((((ig.add ie).add (ic2 2)).mul ((ig.add ie).add (ic2 2))).mul (iz0.mul iz0))).add (ic2 1))
  have c2 := (Short.modEq iz0 ie ((ig.add ie).add (ic2 1))).scale pwP pwP_pb le_pwP
  have c3 := Short.eq ((ix.mul ix).add (iz.mul iz))
    (((((iA.add (ic2 2)).mul (iA.add (ic2 2))).mul (iz.mul iz))).add (ic2 1))
  have c4 := (Short.modEq iz ie (iA.add (ic2 1))).scale pwP pwP_pb le_pwP
  have c5 := Short.guard ix iA pwP pwP_pb
  have c6 := Short.eq ((im.add (ig.mul ig)).add (ic2 1)) (((ic2 2).mul (iA.add (ic2 2))).mul ig)
  have c7 := (Short.modEq (ix.add (iz.mul ig)) ((iz.mul (iA.add (ic2 2))).add iy) im).scale
    pwP pwP_pb le_pwP
  refine ((c0.and (c1.and (c2.and (c3.and (c4.and (c5.and (c6.and c7))))))).exP pwP pwP_pb).mono'
    ?_ ?_
  · rintro v ⟨w, h0, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h0, pow_sound h0 h1 h2 (Nat.le_add_right _ _) h3 h4 h5 h6 h7⟩
  · rintro N v ⟨⟨hg, hy⟩, he, hg2⟩
    obtain ⟨X0, Z0, X, Z, M, h1, h2, h3, h4, h6, h7, b1, b2, b3, b4⟩ :=
      pow_complete (v 0) (v 1) (2 ^ N) hg
    rw [← hy] at h3 h4 h6 h7 b3
    set AA := X0 + v 2 + v 0 * v 0 + v 1 + 2 ^ N with hAA
    -- sizes
    have hN : N < 2 ^ N := Nat.lt_two_pow_self
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have s1 : 2 * (v 0 + v 1 + 2) ≤ 2 ^ (N + 3) := by
      rw [pow_add]; omega
    have s2 : X0 ≤ 2 ^ ((N + 3) ^ 2) := by
      refine b1.trans ((Nat.pow_le_pow_left s1 _).trans ?_)
      rw [← pow_mul]
      exact two_pow_le (by nlinarith)
    have s3 : v 2 ≤ 2 ^ ((N + 3) ^ 2) := by
      rw [hy]
      refine (Nat.pow_le_pow_left hg2.le _).trans ?_
      rw [← pow_mul]
      exact two_pow_le (by nlinarith)
    have s4 : v 0 * v 0 ≤ 2 ^ ((N + 3) ^ 2) := by
      refine (Nat.mul_le_mul hg2.le hg2.le).trans ?_
      rw [← pow_add]
      exact two_pow_le (by nlinarith)
    have s5 : 2 ^ N ≤ 2 ^ ((N + 3) ^ 2) := two_pow_le (by nlinarith)
    have s6 : AA + 2 ≤ 2 ^ ((N + 3) ^ 2 + 3) := by
      have : 4 ≤ 2 ^ ((N + 3) ^ 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ _ := two_pow_le (by nlinarith)
      rw [pow_add]; omega
    have s7 : X ≤ 2 ^ (((N + 3) ^ 2 + 4) * N) := by
      refine b3.trans ((Nat.pow_le_pow_left (?_ : _ ≤ 2 ^ ((N + 3) ^ 2 + 4)) _).trans ?_)
      · rw [pow_succ]; omega
      · rw [← pow_mul]
        exact two_pow_le (Nat.mul_le_mul_left _ he)
    have s8 : X < 2 ^ (pwP N - 2) := by
      refine s7.trans_lt (Nat.pow_lt_pow_right (by omega) ?_)
      unfold pwP
      have : ((N + 3) ^ 2 + 4) * (N + 2) = ((N + 3) ^ 2 + 4) * N + ((N + 3) ^ 2 + 4) * 2 := by ring
      omega
    have hP : 2 ^ (pwP N - 2) * 4 = 2 ^ pwP N := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1
    have big : ∀ a, a ≤ 2 ^ ((N + 3) ^ 2 + 3) → a < 2 ^ (pwP N - 2) := by
      intro a ha
      refine ha.trans_lt (Nat.pow_lt_pow_right (by omega) ?_)
      unfold pwP
      have : ((N + 3) ^ 2 + 4) * (N + 2) = ((N + 3) ^ 2 + 4) * N + ((N + 3) ^ 2 + 4) * 2 := by ring
      omega
    have prod : ∀ a b, a ≤ X → b ≤ 2 ^ ((N + 3) ^ 2 + 3) → a * b < 2 ^ (pwP N - 2) := by
      intro a b ha hb
      refine (Nat.mul_le_mul (ha.trans s7) hb).trans_lt ?_
      rw [← pow_add]
      refine Nat.pow_lt_pow_right (by omega) ?_
      unfold pwP
      have : ((N + 3) ^ 2 + 4) * (N + 2) = ((N + 3) ^ 2 + 4) * N + ((N + 3) ^ 2 + 4) * 2 := by ring
      omega
    have t1 := big (AA + 2) s6
    have hz := prod Z (AA + 2) b4 s6
    have hzg := prod Z (v 0) b4 (by omega)
    have hM : M < 2 ^ pwP N := by
      have : (AA + 2) * v 0 ≤ 2 ^ ((N + 3) ^ 2 + 3) * 2 ^ N := Nat.mul_le_mul s6 hg2.le
      rw [← pow_add] at this
      have h8 : (AA + 2) * v 0 < 2 ^ (pwP N - 2) := by
        refine this.trans_lt (Nat.pow_lt_pow_right (by omega) ?_)
        unfold pwP
        have e1 : ((N + 3) ^ 2 + 4) * (N + 2) = ((N + 3) ^ 2 + 4) * N + ((N + 3) ^ 2 + 4) * 2 := by
          ring
        have e2 : 1 * N ≤ ((N + 3) ^ 2 + 4) * N := Nat.mul_le_mul_right _ (by omega)
        omega
      have h9 : 2 * (AA + 2) * v 0 = 2 * ((AA + 2) * v 0) := by ring
      omega
    refine ⟨fun k => match k with
      | .x0 => X0 | .z0 => Z0 | .u => 2 ^ N | .x => X | .z => Z | .m => M, ⟨?_, ?_⟩, ?_⟩
    · exact ⟨hg, show v 0 < 2 ^ pwP N by omega⟩
    · refine ⟨h1, ⟨h2, ?_, ?_⟩, h3, ⟨h4, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, h6, h7, ?_, ?_⟩
      · show Z0 < 2 ^ pwP N; omega
      · show v 1 < 2 ^ pwP N; omega
      · show Z < 2 ^ pwP N; omega
      · show v 1 < 2 ^ pwP N; omega
      · show X < 2 ^ pwP N; omega
      · show 2 ^ N ≤ AA; omega
      · show AA < 2 ^ pwP N; omega
      · show X + Z * v 0 < 2 ^ pwP N; omega
      · show Z * (AA + 2) + v 2 < 2 ^ pwP N; omega
    · rintro (_ | _ | _ | _ | _ | _)
      · show X0 < 2 ^ pwP N; omega
      · show Z0 < 2 ^ pwP N; omega
      · show 2 ^ N < 2 ^ pwP N; omega
      · show X < 2 ^ pwP N; omega
      · show Z < 2 ^ pwP N; omega
      · exact hM

/-- The graph of the power function. -/
theorem Short.pow {ι : Type} {g e y : (ι → ℕ) → ℕ} (hg : IsN g) (he : IsN e) (hy : IsN y) :
    Short (fun v => 0 < g v ∧ y v = g v ^ e v)
      (fun N v => (0 < g v ∧ y v = g v ^ e v) ∧ e v ≤ N ∧ g v < 2 ^ N) := by
  have h := Short.powVar.subst (ι := ι) (![g, e, y]) (by
    intro k; fin_cases k <;> simpa)
  exact h.mono' (fun v h => h) (fun N v h => h)

end ShortNPD
