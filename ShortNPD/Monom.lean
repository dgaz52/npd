/-
Polynomial conditions on a vector `u` that is built up by affine steps.

The linear transition system keeps all monomials of `u` of bounded degree. An affine step of `u` acts
linearly on them, and a polynomial condition on `u` is a linear condition on them.
-/
module

public import ShortNPD.Sweep
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace ShortNPD
open Finset

set_option linter.unusedSectionVars false

theorem LinSys.ini_inp (S : LinSys) (x : ℕ) : S.ini x S.inp = x := if_pos rfl

theorem LinSys.ini_ne (S : LinSys) (x : ℕ) {k : S.K} (h : k ≠ S.inp) : S.ini x k = 0 := if_neg h

theorem LinSys.ini_le (S : LinSys) (x : ℕ) (k : S.K) : S.ini x k ≤ x := by
  unfold LinSys.ini
  split <;> omega

/-! ### Affine functions -/

def IsAff {κ : Type} [Fintype κ] (f : (κ → ℕ) → ℤ) : Prop :=
  ∃ (A : κ → ℤ) (B : ℤ), ∀ v, f v = B + ∑ k, A k * (v k : ℤ)

namespace IsAff
variable {κ : Type} [Fintype κ] {f g : (κ → ℕ) → ℤ}

theorem const (z : ℤ) : IsAff (fun _ : κ → ℕ => z) := ⟨0, z, fun v => by simp⟩

theorem var (k : κ) : IsAff (fun v : κ → ℕ => (v k : ℤ)) := by
  classical
  exact ⟨fun j => if j = k then 1 else 0, 0, fun v => by simp⟩

theorem add (hf : IsAff f) (hg : IsAff g) : IsAff (fun v => f v + g v) := by
  obtain ⟨A, B, h⟩ := hf
  obtain ⟨A', B', h'⟩ := hg
  refine ⟨fun k => A k + A' k, B + B', fun v => ?_⟩
  simp only [h, h', add_mul, sum_add_distrib]
  ring

theorem smul (z : ℤ) (hf : IsAff f) : IsAff (fun v => z * f v) := by
  obtain ⟨A, B, h⟩ := hf
  refine ⟨fun k => z * A k, z * B, fun v => ?_⟩
  simp only [h, mul_add, mul_sum, mul_assoc]

theorem sub (hf : IsAff f) (hg : IsAff g) : IsAff (fun v => f v - g v) := by
  have := hf.add (hg.smul (-1))
  simpa [sub_eq_add_neg] using this

theorem sum {α : Type*} (s : Finset α) {F : α → (κ → ℕ) → ℤ} (h : ∀ a ∈ s, IsAff (F a)) :
    IsAff (fun v => ∑ a ∈ s, F a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

end IsAff

/-! ### Monomials -/

section
variable {U : Type} [Fintype U] [DecidableEq U] {D : ℕ}

def mo (u : U → ℕ) (m : U → Fin (D + 1)) : ℕ := ∏ i, u i ^ (m i : ℕ)

def coef (c a : U → ℕ) (m m' : U → Fin (D + 1)) : ℕ :=
  ∏ i, ((m i : ℕ).choose (m' i) * c i ^ (m' i : ℕ) * a i ^ ((m i : ℕ) - m' i))

theorem mo_step (c a u : U → ℕ) (m : U → Fin (D + 1)) :
    mo (fun i => c i * u i + a i) m = ∑ m', coef c a m m' * mo u m' := by
  classical
  have h1 : ∀ i, (c i * u i + a i) ^ (m i : ℕ) = ∑ j : Fin (D + 1),
      ((m i : ℕ).choose j * c i ^ (j : ℕ) * a i ^ ((m i : ℕ) - j)) * u i ^ (j : ℕ) := by
    intro i
    rw [add_pow, ← Finset.sum_range (fun j => ((m i : ℕ).choose j * c i ^ j *
      a i ^ ((m i : ℕ) - j)) * u i ^ j)]
    have hs : range ((m i : ℕ) + 1) ⊆ range (D + 1) := range_subset_range.mpr (by omega)
    rw [← sum_subset hs]
    · exact sum_congr rfl fun j _ => by rw [mul_pow, Nat.cast_id]; ring
    · intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]
      simp
  unfold mo
  simp only [h1]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, prod_mul_distrib, coef]

theorem mo_zero_right (u : U → ℕ) : mo u (0 : U → Fin (D + 1)) = 1 := by simp [mo]

theorem mo_zero_left {m : U → Fin (D + 1)} (hm : m ≠ 0) : mo 0 m = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  apply prod_eq_zero (mem_univ i)
  have : (m i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
  simp [this]

theorem mo_le {u : U → ℕ} {P : ℕ} (h : ∀ i, u i < 2 ^ P) (m : U → Fin (D + 1)) :
    mo u m ≤ 2 ^ (P * D * Fintype.card U) := by
  have : ∀ i, u i ^ (m i : ℕ) ≤ 2 ^ (P * D) := by
    intro i
    calc u i ^ (m i : ℕ) ≤ (2 ^ P) ^ (m i : ℕ) := Nat.pow_le_pow_left (h i).le _
      _ ≤ (2 ^ P) ^ D := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = _ := by rw [← pow_mul]
  calc mo u m ≤ ∏ _i : U, 2 ^ (P * D) := prod_le_prod' fun i _ => this i
    _ = _ := by rw [prod_const, ← pow_mul, card_univ]

abbrev Reg (U : Type) (D : ℕ) := Bool ⊕ (U → Fin (D + 1))

open Classical in
noncomputable def vr (r : Reg U D → ℕ) (m : U → Fin (D + 1)) : ℕ := if m = 0 then 1 else r (.inr m)

noncomputable def lp (p : MvPolynomial U ℤ) (r : Reg U D → ℕ) : ℤ :=
  ∑ a ∈ p.support, p.coeff a * (vr r (fun i => Fin.ofNat (D + 1) (a i)) : ℤ)

theorem lp_eval {p : MvPolynomial U ℤ} (hp : p.totalDegree ≤ D) {r : Reg U D → ℕ} {u : U → ℕ}
    (h : ∀ m, vr r m = mo u m) : lp p r = MvPolynomial.eval (fun i => (u i : ℤ)) p := by
  rw [MvPolynomial.eval_eq']
  refine sum_congr rfl fun a ha => ?_
  rw [h]
  congr 1
  unfold mo
  push_cast
  refine prod_congr rfl fun i _ => ?_
  have h1 : a i ≤ D := ((MvPolynomial.monomial_le_degreeOf i ha).trans
    (MvPolynomial.degreeOf_le_totalDegree p i)).trans hp
  congr 1
  simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h1)]

theorem vr_aff (m : U → Fin (D + 1)) :
    IsAff (fun v : Reg U D ⊕ Reg U D → ℕ => (vr (v ∘ Sum.inl) m : ℤ)) := by
  unfold vr
  by_cases h : m = 0
  · simp only [if_pos h]
    exact IsAff.const 1
  · simp only [if_neg h]
    exact IsAff.var (Sum.inl (Sum.inr m))

theorem lp_aff (p : MvPolynomial U ℤ) :
    IsAff (fun v : Reg U D ⊕ Reg U D → ℕ => lp p (v ∘ Sum.inl)) :=
  IsAff.sum _ fun _ _ => (vr_aff _).smul _

/-! ### The system -/

variable {C J : Type} [Finite C] [Finite J] (c a : C → U → ℕ) (x0 : U) (H : J → MvPolynomial U ℤ)

/-- One affine step. -/
def aff (κ : C) (u : U → ℕ) : U → ℕ := fun i => c κ i * u i + a κ i

noncomputable def eqn : Option C → (Bool ⊕ ((U → Fin (D + 1)) ⊕ J)) → (Reg U D ⊕ Reg U D → ℕ) → ℤ
  | some _, .inl false, v => (v (.inr (.inl false)) : ℤ)
  | some _, .inl true, v => (v (.inr (.inl true)) : ℤ) - (v (.inl (.inl true)) : ℤ)
  | some κ, .inr (.inl m), v => (v (.inr (.inr m)) : ℤ) -
      ∑ m', (coef (c κ) (a κ) m m' : ℤ) * (vr (v ∘ Sum.inl) m' : ℤ)
  | some _, .inr (.inr _), _ => 0
  | none, .inl false, v => (v (.inr (.inl false)) : ℤ) - 1
  | none, .inl true, v => lp (MvPolynomial.X x0) (v ∘ Sum.inl) - (v (.inl (.inl true)) : ℤ)
  | none, .inr (.inl _), _ => 0
  | none, .inr (.inr j), v => lp (H j) (v ∘ Sum.inl)

theorem eqn_aff (o : Option C) (e : Bool ⊕ ((U → Fin (D + 1)) ⊕ J)) :
    IsAff (eqn c a x0 H o e) := by
  rcases o with _ | κ <;> rcases e with (_ | _) | (m | j)
  · exact (IsAff.var _).sub (IsAff.const 1)
  · exact (lp_aff _).sub (IsAff.var _)
  · exact IsAff.const 0
  · exact lp_aff _
  · exact IsAff.var _
  · exact (IsAff.var _).sub (IsAff.var _)
  · exact (IsAff.var _).sub (IsAff.sum _ fun m' _ => (vr_aff m').smul _)
  · exact IsAff.const 0

/-- A set is in NP if it is described by polynomial equations on a vector built from `0` by
polynomially many affine steps. -/
theorem affine_inNP (L : Set ℕ) (P : Polynomial ℕ)
    (hs : ∀ x u, Relation.ReflTransGen (fun u u' => ∃ κ, u' = aff c a κ u) 0 u → u x0 = x →
      (∀ j, MvPolynomial.eval (fun i => (u i : ℤ)) (H j) = 0) → x ∈ L)
    (hc : ∀ x ∈ L, ∃ T ≤ P.eval (Nat.size x), ∃ u : ℕ → U → ℕ, u 0 = 0 ∧
      (∀ t ≤ T, ∀ i, u t i < 2 ^ P.eval (Nat.size x)) ∧
      (∀ t < T, ∃ κ, u (t + 1) = aff c a κ (u t)) ∧ u T x0 = x ∧
      ∀ j, MvPolynomial.eval (fun i => (u T i : ℤ)) (H j) = 0) : InNP L := by
  classical
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ j, (H j).totalDegree ≤ D := by
    obtain ⟨D, hD⟩ := (Set.finite_range fun j => (H j).totalDegree).bddAbove
    exact ⟨D + 1, by omega, fun j => (hD ⟨j, rfl⟩).trans (by omega)⟩
  have hX : (MvPolynomial.X x0 : MvPolynomial U ℤ).totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree_X]; exact hD1
  choose A B hAB using eqn_aff (D := D) c a x0 H
  let S : LinSys :=
    { K := Reg U D
      I := Option C
      E := Bool ⊕ ((U → Fin (D + 1)) ⊕ J)
      A := A
      B := B
      inp := .inl true
      fl := .inl false }
  have hS : ∀ r r', S.Stp r r' ↔ ∃ o, ∀ e, eqn c a x0 H o e (Sum.elim r r') = 0 := by
    intro r r'
    simp only [hAB]
    rfl
  have hstep : ∀ (κ : C) (r r' : Reg U D → ℕ) (u : U → ℕ), (∀ m, vr r m = mo u m) →
      ((∀ e, eqn c a x0 H (some κ) e (Sum.elim r r') = 0) ↔ r' (.inl false) = 0 ∧
        r' (.inl true) = r (.inl true) ∧ ∀ m, r' (.inr m) = mo (aff c a κ u) m) := by
    intro κ r r' u hu
    have e3 : ∀ m, eqn c a x0 H (some κ) (.inr (.inl m)) (Sum.elim r r') =
        (r' (.inr m) : ℤ) - (mo (aff c a κ u) m : ℤ) := by
      intro m
      unfold aff
      rw [mo_step]
      simp only [eqn, Sum.elim_inr, Sum.elim_comp_inl, hu]
      push_cast
      rfl
    constructor
    · intro h
      have h1 := h (.inl false)
      have h2 := h (.inl true)
      simp only [eqn, Sum.elim_inr, Sum.elim_inl] at h1 h2
      refine ⟨by omega, by omega, fun m => ?_⟩
      have h3 := h (.inr (.inl m))
      rw [e3] at h3
      omega
    · rintro ⟨h1, h2, h3⟩ ((_ | _) | (m | j))
      · simp [eqn, h1]
      · simp [eqn, h2]
      · rw [e3, h3, sub_self]
      · rfl
  have hfin : ∀ (r r' : Reg U D → ℕ) (u : U → ℕ), (∀ m, vr r m = mo u m) →
      ((∀ e, eqn c a x0 H none e (Sum.elim r r') = 0) ↔ r' (.inl false) = 1 ∧
        u x0 = r (.inl true) ∧ ∀ j, MvPolynomial.eval (fun i => (u i : ℤ)) (H j) = 0) := by
    intro r r' u hu
    constructor
    · intro h
      have h1 := h (.inl false)
      have h2 := h (.inl true)
      simp only [eqn, Sum.elim_inr, Sum.elim_inl, Sum.elim_comp_inl, lp_eval hX hu,
        MvPolynomial.eval_X] at h1 h2
      refine ⟨by omega, by omega, fun j => ?_⟩
      have h3 := h (.inr (.inr j))
      simpa only [eqn, Sum.elim_comp_inl, lp_eval (hD j) hu] using h3
    · rintro ⟨h1, h2, h3⟩ ((_ | _) | (m | j))
      · simp [eqn, h1]
      · simp only [eqn, Sum.elim_inl, Sum.elim_comp_inl, lp_eval hX hu, MvPolynomial.eval_X, h2,
          sub_self]
      · rfl
      · simp only [eqn, Sum.elim_comp_inl, lp_eval (hD j) hu, h3]
  have hini : ∀ x m, vr (S.ini x) m = mo 0 m := by
    intro x m
    unfold vr
    by_cases hm : m = 0
    · rw [if_pos hm, hm, mo_zero_right]
    · rw [if_neg hm, mo_zero_left hm]
      exact S.ini_ne x (k := (Sum.inr m : Reg U D)) Sum.inr_ne_inl
  have hvr : ∀ (r : Reg U D → ℕ) (u : U → ℕ), (∀ m, r (.inr m) = mo u m) → ∀ m, vr r m = mo u m := by
    intro r u h m
    unfold vr
    by_cases hm : m = 0
    · rw [if_pos hm, hm, mo_zero_right]
    · rw [if_neg hm, h]
  refine S.inNP L (P * (Polynomial.C (D * Fintype.card U) + 1) + 2) (fun x r hr hfl => ?_)
    (fun x hx => ?_)
  · have key : x ∈ L ∨ (r (.inl false) = 0 ∧ r (.inl true) = x ∧ ∃ u,
        Relation.ReflTransGen (fun u u' => ∃ κ, u' = aff c a κ u) 0 u ∧ ∀ m, vr r m = mo u m) := by
      clear hfl
      induction hr with
      | refl =>
        refine Or.inr ⟨?_, ?_, 0, .refl, hini x⟩
        · exact S.ini_ne x (k := (Sum.inl false : Reg U D)) (by
            show (Sum.inl false : Reg U D) ≠ Sum.inl true
            simp)
        · exact S.ini_inp x
      | tail _ hst ih =>
        rcases ih with h | ⟨h1, h2, u, hu, hm⟩
        · exact Or.inl h
        obtain ⟨o, ho⟩ := (hS _ _).mp hst
        rcases o with _ | κ
        · obtain ⟨_, h4, h5⟩ := (hfin _ _ u hm).mp ho
          exact Or.inl (hs x u hu (h4.trans h2) h5)
        · obtain ⟨h3, h4, h5⟩ := (hstep κ _ _ u hm).mp ho
          exact Or.inr ⟨h3, h4.trans h2, aff c a κ u, hu.tail ⟨κ, rfl⟩, hvr _ _ h5⟩
    rcases key with h | h
    · exact h
    · exact absurd h.1 hfl
  · obtain ⟨T, hT, u, h0, hb, hst, hx0, hH⟩ := hc x hx
    set p := P.eval (Nat.size x) with hp
    have hev : (P * (Polynomial.C (D * Fintype.card U) + 1) + 2).eval (Nat.size x) =
        p * (D * Fintype.card U + 1) + 2 := by simp [hp]
    have hTb : T + 1 ≤ p * (D * Fintype.card U + 1) + 2 := by nlinarith [Nat.zero_le (p * (D * Fintype.card U))]
    rw [hev]
    let r : ℕ → Reg U D → ℕ := fun t => if t = 0 then S.ini x else if t ≤ T then
      Sum.elim (fun β => if β = true then x else 0) (mo (u t)) else
      Sum.elim (fun β => if β = true then 0 else 1) (fun _ => 0)
    have r0 : r 0 = S.ini x := if_pos rfl
    have r1 : ∀ t, t + 1 ≤ T → r (t + 1) =
        Sum.elim (fun β => if β = true then x else 0) (mo (u (t + 1))) := fun t ht => by
      simp only [r]
      rw [if_neg (by omega), if_pos ht]
    have r2 : r (T + 1) = Sum.elim (fun β => if β = true then 0 else 1) (fun _ => 0) := by
      simp only [r]
      rw [if_neg (by omega), if_neg (by omega)]
    have rv : ∀ t ≤ T, r t (.inl true) = x ∧ ∀ m, vr (r t) m = mo (u t) m := by
      intro t ht
      rcases t with _ | t
      · rw [r0, h0]
        exact ⟨S.ini_inp x, hini x⟩
      · rw [r1 t ht]
        exact ⟨by simp, hvr _ _ fun m => rfl⟩
    have hxb : x < 2 ^ (p * (D * Fintype.card U + 1) + 2) := by
      have := hb T le_rfl x0
      rw [hx0] at this
      refine this.trans_le (Nat.pow_le_pow_right (by omega) ?_)
      nlinarith [Nat.zero_le (p * (D * Fintype.card U))]
    have h1b : 1 < 2 ^ (p * (D * Fintype.card U + 1) + 2) := Nat.one_lt_two_pow (by omega)
    refine ⟨T + 1, hTb, r, r0, fun t ht k => ?_, fun t ht => ?_, ?_⟩
    · rcases t with _ | t
      · rw [r0]
        exact (S.ini_le x k).trans_lt hxb
      · by_cases h : t + 1 ≤ T
        · rw [r1 t h]
          rcases k with β | m
          · show (if β = true then x else 0) < _
            split <;> omega
          · show mo (u (t + 1)) m < _
            refine (mo_le (hb _ h) m).trans_lt (Nat.pow_lt_pow_right (by omega) ?_)
            nlinarith [Nat.zero_le p]
        · have : t + 1 = T + 1 := by omega
          rw [this, r2]
          rcases k with β | m
          · show (if β = true then 0 else 1) < _
            split <;> omega
          · show 0 < _
            omega
    · rw [hS]
      obtain ⟨hx1, hm⟩ := rv t (by omega)
      by_cases h : t = T
      · subst h
        refine ⟨none, (hfin _ _ (u t) hm).mpr ⟨?_, ?_, hH⟩⟩
        · rw [r2]; rfl
        · rw [hx0, hx1]
      · obtain ⟨κ, hκ⟩ := hst t (by omega)
        refine ⟨some κ, (hstep κ _ _ (u t) hm).mpr ?_⟩
        rw [r1 t (by omega), hκ, hx1]
        exact ⟨rfl, rfl, fun m => rfl⟩
    · rw [r2]
      show (1 : ℕ) ≠ 0
      omega

end
end ShortNPD
