/-
NP ⊆ D.
-/
module

public import ShortNPD.InclGadget
public import ShortNPD.Tableau
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace ShortNPD
open Finset

/-! ### The first row -/

theorem size_eq {x nx n : ℕ} (h1 : x + nx + 1 = 2 ^ n) (h2 : nx ≤ x) : Nat.size x = n := by
  apply le_antisymm
  · exact Nat.size_le.mpr (by omega)
  · by_contra h
    have h3 : x < 2 ^ Nat.size x := Nat.lt_size_self x
    have h4 : 2 ^ (Nat.size x + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ] at h4
    omega

theorem size_bound (x : ℕ) : ∃ nx, x + nx + 1 = 2 ^ Nat.size x ∧ nx ≤ x := by
  have h1 := Nat.lt_size_self x
  refine ⟨2 ^ Nat.size x - 1 - x, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  obtain ⟨k, hk⟩ : ∃ k, Nat.size x = k + 1 :=
    ⟨Nat.size x - 1, by have := Nat.size_pos.mpr hx; omega⟩
  have : 2 ^ k ≤ x := Nat.lt_size.mp (by omega)
  rw [hk, pow_succ]; omega

theorem inp_sum {x n i p : ℕ} (hn : Nat.size x = n) (hi : 1 ≤ i) (hp : i + n ≤ p) (b : Bool) :
    ∑ j ∈ Ico 1 p, (if inp x ((j : ℤ) - i) = some b then 2 ^ j else 0) =
      ∑ k ∈ range n, if x.testBit k = b then 2 ^ (i + k) else 0 := by
  have h1 : ∑ j ∈ Ico i (i + n), (if inp x ((j : ℤ) - i) = some b then 2 ^ j else 0) =
      ∑ j ∈ Ico 1 p, (if inp x ((j : ℤ) - i) = some b then 2 ^ j else 0) := by
    apply sum_subset
    · intro j hj; rw [mem_Ico] at *; omega
    · intro j _ hj
      rw [mem_Ico] at hj
      have : inp x ((j : ℤ) - i) = none := by
        unfold inp; rw [if_neg (by omega)]
      rw [this]; simp
  rw [← h1, sum_Ico_eq_sum_range]
  have e : i + n - i = n := by omega
  rw [e]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have h2 : inp x (((i + k : ℕ) : ℤ) - i) = some (x.testBit k) := by
    have e1 : ((i + k : ℕ) : ℤ) - i = k := by push_cast; ring
    unfold inp
    rw [e1, if_pos ⟨by omega, by omega⟩, Int.toNat_natCast]
  rw [h2]
  simp

theorem init_word {Γ : Type} [DecidableEq Γ] (enc : Option Bool → Γ) {x n nx i p bl : ℕ}
    (hn : Nat.size x = n) (h1 : x + nx + 1 = 2 ^ n) (hi : 1 ≤ i) (hp : i + n ≤ p)
    (hbl : bl + (x + nx) * 2 ^ i + 2 = 2 ^ p) (γ : Γ) :
    word p (fun j : ℕ => enc (inp x ((j : ℤ) - i))) γ =
      (if enc (some true) = γ then x * 2 ^ i else 0) +
      (if enc (some false) = γ then nx * 2 ^ i else 0) + (if enc none = γ then bl else 0) := by
  set At := ∑ j ∈ Ico 1 p, (if inp x ((j : ℤ) - i) = some true then 2 ^ j else 0) with hAt
  set Af := ∑ j ∈ Ico 1 p, (if inp x ((j : ℤ) - i) = some false then 2 ^ j else 0) with hAf
  set An := ∑ j ∈ Ico 1 p, (if inp x ((j : ℤ) - i) = none then 2 ^ j else 0) with hAn
  have e0 : word p (fun j : ℕ => enc (inp x ((j : ℤ) - i))) γ =
      (if enc (some true) = γ then At else 0) + (if enc (some false) = γ then Af else 0) +
        (if enc none = γ then An else 0) := by
    have pull : ∀ (c : Prop) [Decidable c] (f : ℕ → ℕ),
        (if c then ∑ j ∈ Ico 1 p, f j else 0) = ∑ j ∈ Ico 1 p, if c then f j else 0 := by
      intro c _ f; split <;> simp
    rw [hAt, hAf, hAn, pull, pull, pull, ← sum_add_distrib, ← sum_add_distrib]
    unfold word
    apply sum_congr rfl
    intro j _
    show (if enc (inp x ((j : ℤ) - i)) = γ then 2 ^ j else 0) = _
    generalize inp x ((j : ℤ) - i) = o
    rcases o with _ | (_ | _) <;> simp
  have t1 : At = x * 2 ^ i := by
    rw [hAt, inp_sum hn hi hp]
    have hx : x < 2 ^ n := by omega
    conv_rhs => rw [bits_sum x n hx]
    rw [sum_mul]
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    split <;> ring
  have t2 : At + Af + 2 ^ i = 2 ^ n * 2 ^ i := by
    rw [hAt, hAf, inp_sum hn hi hp, inp_sum hn hi hp, ← sum_add_distrib, ← geom_two n, add_mul,
      sum_mul, one_mul]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    cases x.testBit k <;> simp [mul_comm]
  have t3 : At + Af + An + 2 = 2 ^ p := by
    have : At + Af + An = ∑ j ∈ Ico 1 p, 2 ^ j := by
      rw [hAt, hAf, hAn, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      generalize inp x ((j : ℤ) - i) = o
      rcases o with _ | (_ | _) <;> simp
    rw [this, ← geom_two p, range_eq_Ico, sum_eq_sum_Ico_succ_bot (show 0 < p by omega)]
    simp only [pow_zero, zero_add]
    omega
  have t4 : Af = nx * 2 ^ i := by
    rw [← h1, add_mul, add_mul, one_mul] at t2
    omega
  have t5 : An = bl := by
    rw [add_mul] at hbl
    omega
  rw [e0, t1, t4, t5]

theorem Sub.le {a b : ℕ} (h : Sub a b) : a ≤ b := by
  set n := a + b
  have ha : a < 2 ^ n := (Nat.le_add_right a b).trans_lt Nat.lt_two_pow_self
  have hb : b < 2 ^ n := (Nat.le_add_left b a).trans_lt Nat.lt_two_pow_self
  rw [eq_sum_pow a n ha, eq_sum_pow b n hb]
  apply sum_le_sum_of_subset
  intro j hj
  rw [mem_filter] at *
  exact ⟨hj.1, h j hj.2⟩

/-! ### Polynomials -/

theorem IsN.eval {ι : Type} (q : Polynomial ℕ) {f : (ι → ℕ) → ℕ} (hf : IsN f) :
    IsN (fun v => q.eval (f v)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simpa using ha.add hb
  | monomial n c => simpa using (IsN.const c).mul (hf.pow n)

theorem Po.eval {𝔽 : Fam} (q : Polynomial ℕ) {f : 𝔽.A → ℕ} (hf : Po 𝔽 f) :
    Po 𝔽 (fun a => q.eval (f a)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simpa using ha.add hb
  | monomial n c => simpa using (Po.const c).mul (hf.pow n)

/-! ### The equation of a machine -/

open Classical in
theorem machine (M : NTM) (pol : Polynomial ℕ) (𝔽 : Fam) (X : 𝔽.A → ℕ)
    (hX : ∀ a, ∃ t ≤ pol.eval (Nat.size (X a)), M.Accepts (X a) t)
    (bsz : Po 𝔽 (fun a => Nat.size (X a))) :
    Sh 𝔽 (fun v : Unit → ℕ => ∃ t ≤ pol.eval (Nat.size (v ())), M.Accepts (v ()) t)
      (fun a _ => X a) := by
  have := Fintype.ofFinite M.Δ
  have := Fintype.ofFinite M.Γ
  choose R hR hacc using hX
  have hnx := fun a => size_bound (X a)
  choose nx hnx1 hnx2 using hnx
  let n : 𝔽.A → ℕ := fun a => Nat.size (X a)
  let p : 𝔽.A → ℕ := fun a => R a + 1 + n a + (R a + 1)
  have hsys : ∀ a, ∃ (T : M.Δ → ℕ) (Y Z : M.Γ → ℕ) (f : ℕ),
      Sys M (p a) (R a) (fun q => if M.start = q then 2 ^ (R a + 1) else 0)
        (word (p a) (col M ((R a + 1 : ℕ) : ℤ) (M.init (X a)))) T Y Z f ∧
      (∀ γ, Z γ < 2 ^ (p a + 1)) ∧ f < 2 ^ (p a + 1) := by
    intro a
    obtain ⟨c, hc, hc2⟩ := hacc a
    exact sys_complete (p a) _ (R a) (M.init (X a)) c (R a + 1) hc hc2
      (by unfold NTM.init; simp only; omega) le_rfl (by show _ ≤ R a + 1 + n a + (R a + 1); omega)
  choose T Y Z f S hZ hf using hsys
  -- sizes
  have bn : Po 𝔽 n := bsz
  have bR : Po 𝔽 R := (Po.eval pol bsz).mono hR
  have bp : Po 𝔽 p := by
    show Po 𝔽 (fun a => R a + 1 + n a + (R a + 1)); szb
  have bR1 : Po 𝔽 (fun a => R a + 1) := by szb
  have bI : Ex 𝔽 (fun a => 2 ^ (R a + 1)) := Ex.two_pow bR1
  have bb : Ex 𝔽 (fun a => 2 ^ p a) := Ex.two_pow bp
  have bB : Ex 𝔽 (fun a => 2 * 2 ^ p a) := by szb
  have bB' : Ex 𝔽 (fun a => 2 ^ (p a + 1)) := by
    refine bB.mono fun a => ?_
    rw [pow_succ]; omega
  have bρ : Ex 𝔽 (fun a => (2 * 2 ^ p a) ^ R a) := Ex.pow bB bR
  have b2n : Ex 𝔽 (fun a => 2 ^ n a) := Ex.two_pow bn
  have bX : Ex 𝔽 X := b2n.mono fun a => by
    have := hnx1 a
    show X a ≤ 2 ^ Nat.size (X a)
    omega
  have bnx : Ex 𝔽 nx := bX.mono hnx2
  have hρ : ∀ a, (2 * 2 ^ p a) ^ R a = (2 ^ (p a + 1)) ^ R a := fun a => by
    rw [pow_succ 2 (p a), mul_comm 2]
  have bY : ∀ γ, Ex 𝔽 (fun a => Y a γ) := fun γ => bρ.mono fun a => by
    show Y a γ ≤ (2 * 2 ^ p a) ^ R a
    rw [hρ]; exact ((S a).lt γ).le
  have bT : ∀ δ, Ex 𝔽 (fun a => T a δ) := fun δ => (bY (M.rd δ)).mono fun a => ((S a).sub δ).le
  -- the blank part
  have hblank : ∀ a, (X a + nx a) * 2 ^ (R a + 1) + 2 ≤ 2 ^ p a := by
    intro a
    have h1 := hnx1 a
    have h2 : 2 ^ p a = 2 ^ n a * 2 ^ (R a + 1) * 2 ^ (R a + 1) := by
      rw [← pow_add, ← pow_add]; congr 1
      show R a + 1 + n a + (R a + 1) = _
      ring
    have h3 : 2 ^ n a = X a + nx a + 1 := h1.symm
    have h4 : 2 ≤ 2 ^ (R a + 1) := by
      rw [pow_succ]; have : 0 < 2 ^ R a := by positivity
      omega
    rw [h2, h3]
    set J := 2 ^ (R a + 1)
    nlinarith [Nat.zero_le ((X a + nx a) * J)]
  let bl : 𝔽.A → ℕ := fun a => 2 ^ p a - ((X a + nx a) * 2 ^ (R a + 1) + 2)
  have hbl : ∀ a, bl a + (X a + nx a) * 2 ^ (R a + 1) + 2 = 2 ^ p a := by
    intro a
    have := hblank a
    show 2 ^ p a - ((X a + nx a) * 2 ^ (R a + 1) + 2) + (X a + nx a) * 2 ^ (R a + 1) + 2 = 2 ^ p a
    omega
  have bbl : Ex 𝔽 bl := bb.mono fun a => Nat.sub_le _ _
  -- unknowns
  let F0 : Fin 9 → 𝔽.A → ℕ := ![R, n, nx, fun a => R a + 1, fun a => 2 ^ (R a + 1),
    fun a => 2 ^ p a, fun a => (2 * 2 ^ p a) ^ R a, bl, f]
  let W : Fin 9 ⊕ (M.Δ ⊕ (M.Γ ⊕ M.Γ)) → 𝔽.A → ℕ :=
    Sum.elim F0 (Sum.elim (fun δ a => T a δ) (Sum.elim (fun γ a => Y a γ) (fun γ a => Z a γ)))
  have hW : ∀ k, Ex 𝔽 (W k) := by
    rintro (k | δ | γ | γ)
    · fin_cases k
      · exact Ex.of_po bR
      · exact Ex.of_po bn
      · exact bnx
      · exact Ex.of_po bR1
      · exact bI
      · exact bb
      · exact bρ
      · exact bbl
      · exact bB'.mono fun a => (hf a).le
    · exact bT δ
    · exact bY γ
    · exact bB'.mono fun a => (hZ a γ).le
  let VAL : 𝔽.A → Unit ⊕ (Fin 9 ⊕ (M.Δ ⊕ (M.Γ ⊕ M.Γ))) → ℕ :=
    fun a => Sum.elim (fun _ => X a) (fun k => W k a)
  let x : (Unit ⊕ (Fin 9 ⊕ (M.Δ ⊕ (M.Γ ⊕ M.Γ))) → ℕ) → ℕ := fun v => v (Sum.inl ())
  let u : Fin 9 → (Unit ⊕ (Fin 9 ⊕ (M.Δ ⊕ (M.Γ ⊕ M.Γ))) → ℕ) → ℕ := fun k v =>
    v (Sum.inr (Sum.inl k))
  let t : M.Δ → (Unit ⊕ (Fin 9 ⊕ (M.Δ ⊕ (M.Γ ⊕ M.Γ))) → ℕ) → ℕ := fun δ v =>
    v (Sum.inr (Sum.inr (Sum.inl δ)))
  let y : M.Γ → (Unit ⊕ (Fin 9 ⊕ (M.Δ ⊕ (M.Γ ⊕ M.Γ))) → ℕ) → ℕ := fun γ v =>
    v (Sum.inr (Sum.inr (Sum.inr (Sum.inl γ))))
  let z : M.Γ → (Unit ⊕ (Fin 9 ⊕ (M.Δ ⊕ (M.Γ ⊕ M.Γ))) → ℕ) → ℕ := fun γ v =>
    v (Sum.inr (Sum.inr (Sum.inr (Sum.inr γ))))
  have ix : IsN x := IsN.var _
  have iu : ∀ k, IsN (u k) := fun k => IsN.var _
  have it : ∀ k, IsN (t k) := fun k => IsN.var _
  have iy : ∀ k, IsN (y k) := fun k => IsN.var _
  have iz : ∀ k, IsN (z k) := fun k => IsN.var _
  have ic : ∀ c, IsN (fun _ : Unit ⊕ (Fin 9 ⊕ (M.Δ ⊕ (M.Γ ⊕ M.Γ))) → ℕ => c) := fun c => IsN.const c
  have E1 : Sh 𝔽 (fun v => x v + u 2 v + 1 = 2 ^ u 1 v) VAL :=
    Sh.pow (ic 2) (iu 1) ((ix.add (iu 2)).add (ic 1)) (fun a => by norm_num) hnx1 (Ex.const 2) bn
  have E2 : Sh 𝔽 (fun v => u 2 v ≤ x v) VAL := Sh.le (iu 2) ix hnx2 bX
  have E3 : Sh 𝔽 (fun v => u 4 v = 2 ^ (u 0 v + 1)) VAL :=
    Sh.pow (ic 2) ((iu 0).add (ic 1)) (iu 4) (fun a => by norm_num) (fun a => rfl) (Ex.const 2) bR1
  have E4 : Sh 𝔽 (fun v => u 5 v = 2 ^ (u 0 v + 1 + u 1 v + u 3 v)) VAL :=
    Sh.pow (ic 2) ((((iu 0).add (ic 1)).add (iu 1)).add (iu 3)) (iu 5) (fun a => by norm_num)
      (fun a => rfl) (Ex.const 2) bp
  have E5 : Sh 𝔽 (fun v => u 6 v = (2 * u 5 v) ^ u 0 v) VAL :=
    Sh.pow ((ic 2).mul (iu 5)) (iu 0) (iu 6) (fun a => by
      show 0 < 2 * 2 ^ p a; positivity) (fun a => rfl) bB bR
  have E6 : Sh 𝔽 (fun v => u 7 v + (x v + u 2 v) * u 4 v + 2 = u 5 v) VAL :=
    Sh.eq (((iu 7).add ((ix.add (iu 2)).mul (iu 4))).add (ic 2)) (iu 5) hbl
  have E7 : Sh 𝔽 (fun v => u 0 v ≤ pol.eval (u 1 v)) VAL :=
    Sh.le (iu 0) (IsN.eval pol (iu 1)) hR (Ex.of_po (Po.eval pol bn))
  have E8 : ∀ q : M.Q, Sh 𝔽 (fun v => (∑ δ, if M.src δ = q then t δ v else 0) +
      (if M.acc = q then u 6 v * u 8 v else 0) = (if M.start = q then u 4 v else 0) +
      ∑ δ, if M.dst δ = q then u 5 v * 2 ^ (M.mv δ : ℕ) * t δ v else 0) VAL := by
    intro q
    refine Sh.eq ?_ ?_ ?_
    · exact (IsN.sum _ fun δ => IsN.ite (it δ) (ic 0)).add (IsN.ite ((iu 6).mul (iu 8)) (ic 0))
    · exact (IsN.ite (iu 4) (ic 0)).add
        (IsN.sum _ fun δ => IsN.ite (((iu 5).mul (ic _)).mul (it δ)) (ic 0))
    · intro a
      have := (S a).head q
      rw [← hρ] at this
      exact this
  have E9 : ∀ γ : M.Γ, Sh 𝔽 (fun v => y γ v + u 6 v * z γ v +
      2 * u 5 v * (∑ δ, if M.rd δ = γ then t δ v else 0) =
      ((if M.enc (some true) = γ then x v * u 4 v else 0) +
        (if M.enc (some false) = γ then u 2 v * u 4 v else 0) +
        (if M.enc none = γ then u 7 v else 0)) +
      2 * u 5 v * (y γ v + ∑ δ, if M.wr δ = γ then t δ v else 0)) VAL := by
    intro γ
    refine Sh.eq ?_ ?_ ?_
    · exact ((iy γ).add ((iu 6).mul (iz γ))).add
        (((ic 2).mul (iu 5)).mul (IsN.sum _ fun δ => IsN.ite (it δ) (ic 0)))
    · exact (((IsN.ite (ix.mul (iu 4)) (ic 0)).add (IsN.ite ((iu 2).mul (iu 4)) (ic 0))).add
        (IsN.ite (iu 7) (ic 0))).add
        (((ic 2).mul (iu 5)).mul ((iy γ).add (IsN.sum _ fun δ => IsN.ite (it δ) (ic 0))))
    · intro a
      have h1 := (S a).tape γ
      have h2 := init_word M.enc (p := p a) (bl := bl a) rfl (hnx1 a)
        (show 1 ≤ R a + 1 by omega) (Nat.le_add_right (R a + 1 + n a) (R a + 1)) (hbl a) γ
      have h3 : word (p a) (col M ((R a + 1 : ℕ) : ℤ) (M.init (X a))) γ =
          word (p a) (fun j : ℕ => M.enc (inp (X a) ((j : ℤ) - (R a + 1 : ℕ)))) γ := rfl
      rw [h3, h2, ← hρ] at h1
      have h4 : 2 ^ (p a + 1) = 2 * 2 ^ p a := by rw [pow_succ, mul_comm]
      rw [h4] at h1
      exact h1
  have E10 : ∀ γ : M.Γ, Sh 𝔽 (fun v => y γ v < u 6 v) VAL := by
    intro γ
    refine Sh.lt (iy γ) (iu 6) (fun a => ?_) bρ
    have := (S a).lt γ
    rw [← hρ] at this
    exact this
  have E11 : ∀ δ : M.Δ, Sh 𝔽 (fun v => Sub (t δ v) (y (M.rd δ) v)) VAL := fun δ =>
    Sh.sub (it δ) (iy _) (fun a => (S a).sub δ) (bT δ) (bY _)
  have E12 : ∀ d : {d : M.Δ × M.Δ // d.1 ≠ d.2},
      Sh 𝔽 (fun v => Sub (t d.1.1 v) (t d.1.1 v + t d.1.2 v)) VAL := fun d =>
    Sh.sub (it _) ((it _).add (it _)) (fun a => sub_of_disj ((S a).disj _ _ d.2)) (bT _)
      ((bT _).add (bT _))
  refine (Sh.ex W hW (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and ((Sh.all E8).and
    ((Sh.all E9).and ((Sh.all E10).and ((Sh.all E11).and (Sh.all E12))))))))))))).mono ?_
  rintro v ⟨w, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩
  simp only [Sum.elim_inl, Sum.elim_inr, x, u, t, y, z] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  have hn := size_eq e1 e2
  set R' := w (Sum.inl 0) with hR'
  set n' := w (Sum.inl 1) with hn'
  set p' := R' + 1 + n' + w (Sum.inl 3) with hp'
  have hρ' : w (Sum.inl 6) = (2 ^ (p' + 1)) ^ R' := by
    rw [e5, e4, pow_succ 2 p', mul_comm 2]
  have hB : 2 * w (Sum.inl 5) = 2 ^ (p' + 1) := by rw [e4, pow_succ, mul_comm]
  refine ⟨R', by rw [hn]; exact e7, ?_⟩
  rw [e3, e4] at e6
  refine sys_sound (M := M) p' ((R' + 1 : ℕ) : ℤ) R' (M.init (v ())) (R' + 1)
    (fun δ => w (Sum.inr (Sum.inl δ))) (fun γ => w (Sum.inr (Sum.inr (Sum.inl γ))))
    (fun γ => w (Sum.inr (Sum.inr (Sum.inr γ)))) (w (Sum.inl 8)) (by omega)
    (by unfold NTM.init; simp only; omega) ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q
    have := e8 q
    rw [hρ', e3, e4] at this
    exact this
  · intro γ
    have h1 := e9 γ
    have h2 := init_word M.enc (p := p') hn e1 (show 1 ≤ R' + 1 by omega) (by omega) e6 γ
    have h3 : word p' (col M ((R' + 1 : ℕ) : ℤ) (M.init (v ()))) γ =
        word p' (fun j : ℕ => M.enc (inp (v ()) ((j : ℤ) - (R' + 1 : ℕ)))) γ := rfl
    rw [hB, hρ', e3] at h1
    rw [h3, h2]
    exact h1
  · intro γ; have := e10 γ; rw [hρ'] at this; exact this
  · exact e11
  · intro δ δ' hne
    exact disj_of_sub (e12 ⟨(δ, δ'), hne⟩)

/-! ### The theorem -/

theorem growth (C : ℕ) : ∃ κ : ℕ, ∀ x : ℕ, (Nat.size x + Nat.size κ + 3) ^ C ≤ x + κ := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  have h2 : ∀ᶠ s : ℕ in Filter.atTop, (s : ℝ) ^ C / 2 ^ s < 1 / (2 * 5 ^ C) :=
    h1.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp h2
  refine ⟨2 ^ (s0 + 1), fun x => ?_⟩
  set κ := 2 ^ (s0 + 1) with hκ
  set N := x + κ with hN
  set s := Nat.size N with hs
  have g1 : Nat.size x ≤ s := Nat.size_le_size (Nat.le_add_right _ _)
  have g2 : Nat.size κ ≤ s := Nat.size_le_size (Nat.le_add_left _ _)
  have g3 : s0 + 1 < s := Nat.lt_size.mpr (Nat.le_add_left _ _)
  have g4 : 2 ^ (s - 1) ≤ N := Nat.lt_size.mp (by omega)
  have g5 := hs0 s (by omega)
  have g6 : (5 * s) ^ C * 2 ≤ 2 ^ s := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at g5
    have : ((5 * s) ^ C * 2 : ℝ) < 2 ^ s := by
      rw [mul_pow]; linarith
    exact_mod_cast this.le
  have g7 : 2 ^ s = 2 ^ (s - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  calc (Nat.size x + Nat.size κ + 3) ^ C ≤ (5 * s) ^ C := Nat.pow_le_pow_left (by omega) C
    _ ≤ 2 ^ (s - 1) := by omega
    _ ≤ N := g4

/-- The hard half of NP = D: every language in NP is given by a polynomial equation whose solutions
have polynomially many bits. -/
theorem np_subset_d (L : Set ℕ) (hL : InNP L) : InD L := by
  obtain ⟨M, pol, hM⟩ := hL
  let 𝔽 : Fam := {
    A := {x : ℕ // x ∈ L} × ℕ
    sz := fun a => Nat.size a.1.1 + Nat.size a.2 + 1
    V := fun a => a.1.1 + a.2
    hV := fun a => by
      have h1 := Nat.lt_size_self a.1.1
      have h2 := Nat.lt_size_self a.2
      have h3 : 2 ^ Nat.size a.1.1 ≤ 2 ^ (Nat.size a.1.1 + Nat.size a.2) := two_pow_le (by omega)
      have h4 : 2 ^ Nat.size a.2 ≤ 2 ^ (Nat.size a.1.1 + Nat.size a.2) := two_pow_le (by omega)
      rw [pow_succ]
      omega }
  have hsh := machine M pol 𝔽 (fun a => a.1.1) (fun a => (hM a.1.1).mp a.1.2)
    ((Po.size (𝔽 := 𝔽)).mono fun a => by
      show Nat.size a.1.1 ≤ Nat.size a.1.1 + Nat.size a.2 + 1
      omega)
  obtain ⟨κ, hκ, F, hF, hs, C, hc⟩ := hsh
  obtain ⟨k0, hk0⟩ := growth C
  let e := Fintype.equivFin κ
  let G : Option (Unit ⊕ κ) → (Option (Fin (Fintype.card κ)) → ℕ) → ℕ := fun o v => match o with
    | none => v none + k0
    | some (Sum.inl _) => v none
    | some (Sum.inr j) => v (some (e j))
  have hG : IsP (fun v => F (fun o => G o v)) := hF.subst G (by
    rintro (_ | (_ | j))
    · exact (IsN.var none).add (IsN.const k0)
    · exact IsP.var none
    · exact IsP.var _)
  obtain ⟨q, hq⟩ := hG
  refine ⟨Fintype.card κ, q, (Polynomial.X + Polynomial.C (Nat.size k0 + 3)) ^ C, fun x => ?_⟩
  have hp : ((Polynomial.X + Polynomial.C (Nat.size k0 + 3) : Polynomial ℕ) ^ C).eval (Nat.size x) =
      (Nat.size x + Nat.size k0 + 3) ^ C := by simp [add_assoc]
  rw [hp]
  have key : ∀ w : Fin (Fintype.card κ) → ℕ,
      MvPolynomial.eval (fun o => ((o.elim x w : ℕ) : ℤ)) q =
        F (env (x + k0) (fun _ => x) (fun j => w (e j))) := by
    intro w
    rw [← hq]
    show F (fun o => G o (fun o => o.elim x w)) = _
    congr 1
    funext o
    rcases o with _ | (_ | j) <;> rfl
  constructor
  · intro hx
    obtain ⟨w, hw0, hw⟩ := hc (⟨x, hx⟩, k0)
    refine ⟨fun i => w (e.symm i), fun i => ?_, ?_⟩
    · refine (hw _).trans_le (two_pow_le ?_)
      exact Nat.pow_le_pow_left (by
        show Nat.size x + Nat.size k0 + 1 + 2 ≤ _
        omega) C
    · rw [key]
      simp only [Equiv.symm_apply_apply]
      exact hw0
  · rintro ⟨w, hw, h0⟩
    rw [key] at h0
    exact (hM x).mpr (hs (x + k0) (fun _ => x) (fun j => w (e j))
      (fun j => (hw _).trans_le (two_pow_le (hk0 x))) h0)

end ShortNPD
