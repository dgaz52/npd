/-
D ⊆ NP, and NP = D.
-/
module

public import ShortNPD.Main
public import ShortNPD.Monom
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section

namespace ShortNPD
open Finset

/-- The unknowns: the input `x`, the solution `w`, `n = size x`, `N = p n`, `Y = 2 ^ n - 1`,
`Z = 2 ^ N - 1`, and the rest to express inequalities. -/
inductive Vr (k : ℕ)
  | x | s | s' | n | N | Y | Z | w (i : Fin k) | t (i : Fin k)
  deriving DecidableEq, Fintype

namespace Vr
variable {k : ℕ}

def cc (κ : Vr k → Bool) : Vr k → ℕ
  | .n => 1
  | .N => 1
  | .Y => if κ .n then 2 else 1
  | .Z => if κ .N then 2 else 1
  | _ => 2

def aa (κ : Vr k → Bool) : Vr k → ℕ
  | .Y => (κ .n).toNat
  | .Z => (κ .N).toNat
  | v => (κ v).toNat

abbrev Jt (k : ℕ) := Option (Option (Option (Option (Fin k))))

noncomputable def HH (F : MvPolynomial (Option (Fin k)) ℤ) (p : Polynomial ℕ) :
    Jt k → MvPolynomial (Vr k) ℤ
  | none => MvPolynomial.X .Y - MvPolynomial.X .x - MvPolynomial.X .s
  | some none => MvPolynomial.X .Y + MvPolynomial.X .s' - MvPolynomial.X .x - MvPolynomial.X .x
  | some (some none) => MvPolynomial.X .N -
      ∑ i ∈ range (p.natDegree + 1), MvPolynomial.C (p.coeff i : ℤ) * MvPolynomial.X .n ^ i
  | some (some (some none)) => MvPolynomial.rename (fun o => o.elim .x .w) F
  | some (some (some (some i))) => MvPolynomial.X .Z - MvPolynomial.X (.w i) - MvPolynomial.X (.t i)

theorem HH_iff (F : MvPolynomial (Option (Fin k)) ℤ) (p : Polynomial ℕ) (u : Vr k → ℕ) :
    (∀ j, MvPolynomial.eval (fun i => (u i : ℤ)) (HH F p j) = 0) ↔
      u .Y = u .x + u .s ∧ u .Y + u .s' = u .x + u .x ∧ u .N = p.eval (u .n) ∧
      MvPolynomial.eval (fun o => ((o.elim (u .x) (fun i => u (.w i)) : ℕ) : ℤ)) F = 0 ∧
      ∀ i, u .Z = u (.w i) + u (.t i) := by
  have h3 : MvPolynomial.eval (fun i => (u i : ℤ)) (HH F p (some (some none))) =
      (u .N : ℤ) - (p.eval (u .n) : ℕ) := by
    rw [Polynomial.eval_eq_sum_range]
    simp [HH]
  have h4 : MvPolynomial.eval (fun i => (u i : ℤ)) (HH F p (some (some (some none)))) =
      MvPolynomial.eval (fun o => ((o.elim (u .x) (fun i => u (.w i)) : ℕ) : ℤ)) F := by
    simp only [HH, MvPolynomial.eval_rename]
    congr 2
    funext o
    rcases o with _ | i <;> rfl
  constructor
  · intro h
    have a1 := h none
    have a2 := h (some none)
    have a3 := h (some (some none))
    have a4 := h (some (some (some none)))
    rw [h3] at a3
    rw [h4] at a4
    simp only [HH, map_sub, map_add, MvPolynomial.eval_X] at a1 a2
    refine ⟨by omega, by omega, by omega, a4, fun i => ?_⟩
    have a5 := h (some (some (some (some i))))
    simp only [HH, map_sub, MvPolynomial.eval_X] at a5
    omega
  · rintro ⟨a1, a2, a3, a4, a5⟩ (_ | _ | _ | _ | i)
    · simp only [HH, map_sub, MvPolynomial.eval_X]
      omega
    · simp only [HH, map_sub, map_add, MvPolynomial.eval_X]
      omega
    · rw [h3]
      omega
    · rw [h4, a4]
    · have := a5 i
      simp only [HH, map_sub, MvPolynomial.eval_X]
      omega

theorem pow_inv {u : Vr k → ℕ}
    (h : Relation.ReflTransGen (fun u u' => ∃ κ, u' = aff cc aa κ u) 0 u) :
    u .Y + 1 = 2 ^ u .n ∧ u .Z + 1 = 2 ^ u .N := by
  induction h with
  | refl => simp
  | tail _ hst ih =>
    obtain ⟨κ, rfl⟩ := hst
    simp only [aff, cc, aa]
    constructor
    · cases κ .n
      · simpa using ih.1
      · simp only [if_true, Bool.toNat_true, one_mul, pow_succ, ← ih.1]
        ring
    · cases κ .N
      · simpa using ih.2
      · simp only [if_true, Bool.toNat_true, one_mul, pow_succ, ← ih.2]
        ring

/-- The solution. -/
def sol (x : ℕ) (w : Fin k → ℕ) (N : ℕ) : Vr k → ℕ
  | .x => x
  | .n => Nat.size x
  | .N => N
  | .Y => 2 ^ Nat.size x - 1
  | .Z => 2 ^ N - 1
  | .s => 2 ^ Nat.size x - 1 - x
  | .s' => x + x - (2 ^ Nat.size x - 1)
  | .w i => w i
  | .t i => 2 ^ N - 1 - w i

/-- The solution after `t` steps out of `T`. -/
def tr (a : Vr k → ℕ) (T t : ℕ) : Vr k → ℕ
  | .n => min t (a .n)
  | .N => min t (a .N)
  | .Y => 2 ^ min t (a .n) - 1
  | .Z => 2 ^ min t (a .N) - 1
  | v => a v / 2 ^ (T - t)

def ch (a : Vr k → ℕ) (T t : ℕ) : Vr k → Bool
  | .n => decide (t < a .n)
  | .N => decide (t < a .N)
  | v => (a v).testBit (T - (t + 1))

theorem div_step (a s : ℕ) : a / 2 ^ s = 2 * (a / 2 ^ (s + 1)) + (a.testBit s).toNat := by
  rw [Nat.toNat_testBit, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem min_step (t n : ℕ) : min (t + 1) n = 1 * min t n + (decide (t < n)).toNat := by
  by_cases h : t < n
  · simp [h]; omega
  · simp [h]; omega

theorem pow_step (t n : ℕ) : 2 ^ min (t + 1) n - 1 =
    (if decide (t < n) = true then 2 else 1) * (2 ^ min t n - 1) + (decide (t < n)).toNat := by
  by_cases h : t < n
  · have h1 : min (t + 1) n = min t n + 1 := by omega
    have h2 : 0 < 2 ^ min t n := by positivity
    rw [h1, pow_succ]
    simp only [h, decide_true, if_true, Bool.toNat_true]
    omega
  · have h1 : min (t + 1) n = min t n := by omega
    simp [h, h1]

theorem tr_step (a : Vr k → ℕ) (T t : ℕ) (ht : t < T) :
    tr a T (t + 1) = aff cc aa (ch a T t) (tr a T t) := by
  have e : T - t = T - (t + 1) + 1 := by omega
  funext v
  cases v <;> simp only [tr, aff, cc, aa, ch, e] <;>
    first | exact div_step _ _ | exact min_step _ _ | exact pow_step _ _

end Vr

theorem d_subset_np (L : Set ℕ) (hL : InD L) : InNP L := by
  obtain ⟨k, F, p, hF⟩ := hL
  refine affine_inNP (C := Vr k → Bool) Vr.cc Vr.aa Vr.x (Vr.HH F p) L (Polynomial.X + p + 2)
    (fun x u hu hx hH => ?_) (fun x hx => ?_)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := (Vr.HH_iff F p u).mp hH
    obtain ⟨h6, h7⟩ := Vr.pow_inv hu
    have hn : Nat.size x = u .n := by
      apply size_eq (nx := u .s)
      · omega
      · omega
    refine (hF x).mpr ⟨fun i => u (.w i), fun i => ?_, ?_⟩
    · have := h5 i
      show u (.w i) < _
      rw [hn, ← h3]
      omega
    · rw [← hx]
      exact h4
  · obtain ⟨w, hw, h0⟩ := (hF x).mp hx
    have hev : (Polynomial.X + p + 2 : Polynomial ℕ).eval (Nat.size x) =
        Nat.size x + p.eval (Nat.size x) + 2 := by simp
    rw [hev]
    set n := Nat.size x with hn
    set N := p.eval n with hN
    set T := n + N + 2 with hT
    let a : Vr k → ℕ := Vr.sol x w N
    have hx1 : x < 2 ^ n := Nat.lt_size_self x
    have hx2 : 2 ^ n ≤ x + x + 1 := by
      rcases hm : n with _ | m
      · simp
      · have : 2 ^ m ≤ x := Nat.lt_size.mp (by omega)
        rw [pow_succ]
        omega
    have b1 : 2 ^ (n + 1) ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) (by omega)
    have b2 : 2 ^ N ≤ 2 ^ T := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at b1
    have b3 : n < 2 ^ n := Nat.lt_two_pow_self
    have b4 : N < 2 ^ N := Nat.lt_two_pow_self
    have ha : ∀ v, a v < 2 ^ T := by
      intro v
      cases v with
      | w i => have := hw i; show w i < _; omega
      | t i => show 2 ^ N - 1 - w i < _; omega
      | x => show x < _; omega
      | n => show n < _; omega
      | N => show N < _; omega
      | Y => show 2 ^ n - 1 < _; omega
      | Z => show 2 ^ N - 1 < _; omega
      | s => show 2 ^ n - 1 - x < _; omega
      | s' => show x + x - (2 ^ n - 1) < _; omega
    have hend : Vr.tr a T T = a := by
      have m1 : min T (a .n) = n := by show min T n = n; omega
      have m2 : min T (a .N) = N := by show min T N = N; omega
      funext v
      cases v <;> simp only [Vr.tr, m1, m2, Nat.sub_self, pow_zero, Nat.div_one] <;> rfl
    have hz : ∀ v, a v / 2 ^ T = 0 := fun v => Nat.div_eq_of_lt (ha v)
    refine ⟨T, le_rfl, Vr.tr a T, ?_, fun t ht v => ?_, fun t ht => ⟨_, Vr.tr_step a T t ht⟩, ?_, ?_⟩
    · funext v
      cases v <;> simp [Vr.tr, hz]
    · have hd : ∀ v, a v / 2 ^ (T - t) < 2 ^ T := fun v => (Nat.div_le_self _ _).trans_lt (ha v)
      have hp : ∀ m, 2 ^ min t m ≤ 2 ^ m := fun m => Nat.pow_le_pow_right (by omega) (by omega)
      cases v with
      | n => exact (min_le_right _ _).trans_lt (ha .n)
      | N => exact (min_le_right _ _).trans_lt (ha .N)
      | Y => have := hp n; show 2 ^ min t n - 1 < _; omega
      | Z => have := hp N; show 2 ^ min t N - 1 < _; omega
      | x => exact hd _
      | s => exact hd _
      | s' => exact hd _
      | w i => exact hd _
      | t i => exact hd _
    · rw [hend]
      rfl
    · rw [hend, Vr.HH_iff]
      refine ⟨?_, ?_, rfl, h0, fun i => ?_⟩
      · show 2 ^ n - 1 = x + (2 ^ n - 1 - x)
        omega
      · show 2 ^ n - 1 + (x + x - (2 ^ n - 1)) = x + x
        omega
      · have := hw i
        show 2 ^ N - 1 = w i + (2 ^ N - 1 - w i)
        omega

/-- NP = D. -/
theorem np_eq_d_proved (L : Set ℕ) : InNP L ↔ InD L := ⟨np_subset_d L, d_subset_np L⟩

end ShortNPD
