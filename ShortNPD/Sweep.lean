/-
A nondeterministic Turing machine for linear transition systems.

The state of the system is a vector of natural numbers.  A step is a finite system of linear
equations between the old and the new vector, chosen from finitely many.  The machine stores the
vector in binary on the tracks of its tape, and makes one step by one sweep, with the carries in its
state.
-/
module

public import ShortNPD.Machine
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Logic.Relation
public import Mathlib.Tactic

@[expose] public section

namespace ShortNPD
open Finset

/-- The rule `i` relates `r` to `r'` when the linear equations `i, e` hold for all `e`. -/
structure LinSys where
  K : Type
  I : Type
  E : Type
  [fK : Fintype K]
  [fI : Finite I]
  [fE : Finite E]
  A : I → E → K ⊕ K → ℤ
  B : I → E → ℤ
  inp : K
  fl : K

attribute [instance] LinSys.fK LinSys.fI LinSys.fE

theorem NTM.reach_trans {M : NTM} : ∀ {a b : ℕ} {c d e : M.Cfg}, NTM.Reach a c d →
    NTM.Reach b d e → NTM.Reach (a + b) c e
  | 0, b, c, d, e, h, h' => by
    rw [Nat.zero_add]
    have h : c = d := h
    rw [h]
    exact h'
  | a + 1, b, c, d, e, ⟨f, hs, h⟩, h' => by
    rw [Nat.add_right_comm]
    exact ⟨f, hs, NTM.reach_trans h h'⟩

theorem NTM.reach_succ {M : NTM} {a : ℕ} {c d e : M.Cfg} (h : NTM.Reach a c d) (h' : NTM.Step d e) :
    NTM.Reach (a + 1) c e := NTM.reach_trans h ⟨e, h', rfl⟩

namespace LinSys
variable (S : LinSys)

def Stp (r r' : S.K → ℕ) : Prop :=
  ∃ i, ∀ e, S.B i e + ∑ k, S.A i e k * ((Sum.elim r r' k : ℕ) : ℤ) = 0

open Classical in
noncomputable def ini (x : ℕ) : S.K → ℕ := fun k => if k = S.inp then x else 0

inductive Q (b : ℤ)
  | init | back | acc
  | swp (i : S.I) (c : S.E → Set.Icc (-b) b)

instance (b : ℤ) : Finite (S.Q b) := by
  apply Finite.of_surjective (fun o : Option (Option (Option (S.I × (S.E → Set.Icc (-b) b)))) =>
    match o with
    | none => Q.init
    | some none => Q.back
    | some (some none) => Q.acc
    | some (some (some p)) => Q.swp p.1 p.2)
  rintro (_ | _ | _ | ⟨i, c⟩)
  · exact ⟨none, rfl⟩
  · exact ⟨some none, rfl⟩
  · exact ⟨some (some none), rfl⟩
  · exact ⟨some (some (some (i, c))), rfl⟩

abbrev Gam := Option Bool ⊕ (S.K → Bool)

variable {b : ℤ}

open Classical in
inductive Tr : S.Q b → S.Gam → S.Q b → S.Gam → Fin 3 → Prop
  | rd (β : Bool) : Tr .init (.inl (some β)) .init (.inr fun k => decide (k = S.inp) && β) 2
  | ext : Tr .init (.inl none) .init (.inr fun _ => false) 2
  | stop : Tr .init (.inl none) .back (.inl none) 0
  | bk (d : S.K → Bool) : Tr .back (.inr d) .back (.inr d) 0
  | ac (d : S.K → Bool) : d S.fl = true → Tr .back (.inr d) .acc (.inr d) 1
  | go (i : S.I) (c : S.E → Set.Icc (-b) b) : (∀ e, (c e : ℤ) = S.B i e) →
      Tr .back (.inl none) (.swp i c) (.inl none) 2
  | sw (i : S.I) (c c' : S.E → Set.Icc (-b) b) (d d' : S.K → Bool) :
      (∀ e, 2 * (c' e : ℤ) = c e + ∑ k, S.A i e k * ((Sum.elim d d' k).toNat : ℤ)) →
      Tr (.swp i c) (.inr d) (.swp i c') (.inr d') 2
  | fin (i : S.I) (c : S.E → Set.Icc (-b) b) : (∀ e, (c e : ℤ) = 0) →
      Tr (.swp i c) (.inl none) .back (.inl none) 0

variable (b)

def mach : NTM where
  Q := S.Q b
  Γ := S.Gam
  Δ := {τ : S.Q b × S.Gam × S.Q b × S.Gam × Fin 3 // S.Tr τ.1 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2}
  src τ := τ.1.1
  rd τ := τ.1.2.1
  dst τ := τ.1.2.2.1
  wr τ := τ.1.2.2.2.1
  mv τ := τ.1.2.2.2.2
  start := .init
  acc := .acc
  enc := .inl

def cf (q : S.Q b) (h : ℤ) (t : ℤ → S.Gam) : (S.mach b).Cfg := ⟨q, h, t⟩

variable {b}

theorem step_mk {q q' : S.Q b} {h h' : ℤ} {t t' : ℤ → S.Gam} {γ γ' : S.Gam} {m : Fin 3}
    (T : S.Tr q γ q' γ' m) (hg : t h = γ) (hh : h' = h + ((m : ℕ) : ℤ) - 1)
    (ht : t' = fun z => if z = h then γ' else t z) :
    NTM.Step (S.cf b q h t) (S.cf b q' h' t') := by
  refine ⟨⟨(q, γ, q', γ', m), T⟩, rfl, hg, ?_⟩
  subst hh ht
  unfold cf NTM.Cfg.app
  congr

theorem step_cases {c c' : (S.mach b).Cfg} (h : NTM.Step c c') :
    ∃ γ q' γ' m, S.Tr (b := b) c.q γ q' γ' m ∧ c.tape c.head = γ ∧
      c' = S.cf b q' (c.head + ((m : ℕ) : ℤ) - 1) (fun z => if z = c.head then γ' else c.tape z) := by
  obtain ⟨⟨⟨q, γ, q', γ', m⟩, T⟩, h1, h2, h3⟩ := h
  have h1 : q = c.q := h1
  subst h1
  refine ⟨γ, q', γ', m, T, h2, ?_⟩
  rw [h3]
  unfold cf NTM.Cfg.app
  congr

/-! ### Words -/

variable {S}

/-- The tape with the word `u` of length `W`. -/
def tp (W : ℕ) (u : ℕ → S.K → Bool) : ℤ → S.Gam :=
  fun z => if 0 ≤ z ∧ z < W then .inr (u z.toNat) else .inl none

/-- The numbers on the tracks. -/
def vl (u : ℕ → S.K → Bool) (W : ℕ) (k : S.K) : ℕ := ∑ j ∈ range W, 2 ^ j * (u j k).toNat

def bits (r : S.K → ℕ) (j : ℕ) (k : S.K) : Bool := (r k).testBit j

theorem vl_bits (r : S.K → ℕ) (W : ℕ) (k : S.K) : vl (bits r) W k = r k % 2 ^ W := by
  induction W with
  | zero => simp [vl, Nat.mod_one]
  | succ W ih =>
    rw [Nat.mod_pow_succ, ← ih]
    simp [vl, sum_range_succ, bits, Nat.toNat_testBit]

theorem vl_congr {u v : ℕ → S.K → Bool} {W : ℕ} (h : ∀ j < W, u j = v j) : vl u W = vl v W := by
  funext k
  exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

theorem vl_succ (u v : ℕ → S.K → Bool) (W : ℕ) (k : S.K ⊕ S.K) :
    Sum.elim (vl u (W + 1)) (vl v (W + 1)) k =
      Sum.elim (vl u W) (vl v W) k + 2 ^ W * (Sum.elim (u W) (v W) k).toNat := by
  rcases k with k | k <;> simp [vl, sum_range_succ]

theorem tp_in {W : ℕ} {u : ℕ → S.K → Bool} {h : ℕ} (hh : h < W) : tp W u (h : ℤ) = .inr (u h) := by
  unfold tp
  rw [if_pos (by omega), Int.toNat_natCast]

theorem tp_out {W : ℕ} {u : ℕ → S.K → Bool} {h : ℤ} (hh : h < 0 ∨ W ≤ h) :
    tp W u h = .inl none := if_neg (by omega)

theorem tp_upd {W : ℕ} {u : ℕ → S.K → Bool} {h : ℕ} (hh : h < W) (d : S.K → Bool) :
    (fun z : ℤ => if z = h then Sum.inr d else tp W u z) = tp W (Function.update u h d) := by
  funext z
  unfold tp
  by_cases hz : z = h
  · subst hz
    rw [if_pos rfl, if_pos (by omega), Int.toNat_natCast, Function.update_self]
  · rw [if_neg hz]
    by_cases h2 : 0 ≤ z ∧ z < W
    · rw [if_pos h2, if_pos h2, Function.update_of_ne (by omega)]
    · rw [if_neg h2, if_neg h2]

theorem upd_same {α : Type} (t : ℤ → α) (h : ℤ) {γ : α} (hg : t h = γ) :
    (fun z => if z = h then γ else t z) = t := by
  funext z
  by_cases hz : z = h
  · rw [if_pos hz, hz, hg]
  · rw [if_neg hz]

/-- The tape while the word is being written. -/
noncomputable def t0 (S : LinSys) (x h : ℕ) : ℤ → S.Gam :=
  fun z => if 0 ≤ z ∧ z < h then .inr (bits (S.ini x) z.toNat) else .inl (ShortNPD.inp x z)

open Classical in
theorem t0_upd (x h : ℕ) (o : Option Bool) (ho : t0 S x h h = .inl o) :
    (fun z : ℤ => if z = h then
      Sum.inr (fun k => decide (k = S.inp) && o.getD false) else t0 S x h z) = t0 S x (h + 1) := by
  have hx : o.getD false = x.testBit h := by
    unfold t0 at ho
    rw [if_neg (by omega)] at ho
    have ho := Sum.inl.inj ho
    rw [← ho]
    unfold ShortNPD.inp
    by_cases h1 : h < Nat.size x
    · rw [if_pos (by omega)]; simp
    · rw [if_neg (by omega)]
      symm
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by omega) (by omega))
  funext z
  by_cases hz : z = h
  · subst hz
    rw [if_pos rfl]
    unfold t0
    rw [if_pos (by omega), Int.toNat_natCast, hx]
    congr 1
    funext k
    unfold bits ini
    by_cases hk : k = S.inp <;> simp [hk]
  · rw [if_neg hz]
    unfold t0
    by_cases h2 : 0 ≤ z ∧ z < h
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem t0_eq (x W : ℕ) (h : Nat.size x ≤ W) : t0 S x W = tp W (bits (S.ini x)) := by
  funext z
  unfold t0 tp
  by_cases h2 : 0 ≤ z ∧ z < W
  · rw [if_pos h2, if_pos h2]
  · rw [if_neg h2, if_neg h2]
    unfold ShortNPD.inp
    rw [if_neg (by omega)]

/-! ### Soundness -/

def Inv (x : ℕ) : S.Q b → ℤ → (ℤ → S.Gam) → Prop
  | .init, h, t => ∃ n : ℕ, h = n ∧ t = t0 S x n
  | .back, h, t => ∃ W u, t = tp W u ∧ (-1 ≤ h ∧ h < W) ∧ Relation.ReflTransGen S.Stp (S.ini x) (vl u W)
  | .acc, _, _ => ∃ r, Relation.ReflTransGen S.Stp (S.ini x) r ∧ r S.fl ≠ 0
  | .swp i c, h, t => ∃ (W : ℕ) (u v : ℕ → S.K → Bool) (n : ℕ), h = n ∧ n ≤ W ∧ t = tp W v ∧
      (∀ j, n ≤ j → u j = v j) ∧ Relation.ReflTransGen S.Stp (S.ini x) (vl u W) ∧
      ∀ e, 2 ^ n * (c e : ℤ) = S.B i e + ∑ k, S.A i e k * ((Sum.elim (vl u n) (vl v n) k : ℕ) : ℤ)

theorem inv_step {x : ℕ} {q q' : S.Q b} {h : ℤ} {t : ℤ → S.Gam} {γ γ' : S.Gam} {m : Fin 3}
    (T : S.Tr q γ q' γ' m) (hg : t h = γ) (H : Inv x q h t) :
    Inv x q' (h + ((m : ℕ) : ℤ) - 1) (fun z => if z = h then γ' else t z) := by
  cases T with
  | rd β =>
    obtain ⟨n, rfl, rfl⟩ := H
    exact ⟨n + 1, by show (n : ℤ) + 2 - 1 = _; push_cast; ring, t0_upd x n (some β) hg⟩
  | ext =>
    obtain ⟨n, rfl, rfl⟩ := H
    refine ⟨n + 1, by show (n : ℤ) + 2 - 1 = _; push_cast; ring, ?_⟩
    rw [← t0_upd x n none hg]
    simp
  | stop =>
    obtain ⟨n, rfl, rfl⟩ := H
    rw [upd_same _ _ hg]
    have hn : Nat.size x ≤ n := by
      unfold t0 at hg
      rw [if_neg (by omega)] at hg
      have hg := Sum.inl.inj hg
      unfold ShortNPD.inp at hg
      by_contra hc
      rw [if_pos (by omega)] at hg
      simp at hg
    refine ⟨n, bits (S.ini x), t0_eq x n hn, by show -1 ≤ (n : ℤ) + 0 - 1 ∧ (n : ℤ) + 0 - 1 < _; omega, ?_⟩
    have : vl (bits (S.ini x)) n = S.ini x := by
      funext k
      rw [vl_bits]
      apply Nat.mod_eq_of_lt
      unfold ini
      split
      · exact lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by omega) hn)
      · positivity
    rw [this]
  | bk d =>
    obtain ⟨W, u, rfl, hW, hr⟩ := H
    rw [upd_same _ _ hg]
    have h0 : 0 ≤ h := by
      by_contra hc
      rw [tp_out (by omega)] at hg
      simp at hg
    exact ⟨W, u, rfl, by show -1 ≤ h + 0 - 1 ∧ h + 0 - 1 < _; omega, hr⟩
  | ac d hd =>
    obtain ⟨W, u, rfl, hW, hr⟩ := H
    refine ⟨vl u W, hr, ?_⟩
    have h0 : 0 ≤ h := by
      by_contra hc
      rw [tp_out (by omega)] at hg
      simp at hg
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [tp_in (by omega)] at hg
    have hg := Sum.inr.inj hg
    unfold vl
    have h1 : 2 ^ n * (u n S.fl).toNat ≤ ∑ j ∈ range W, 2 ^ j * (u j S.fl).toNat :=
      single_le_sum (f := fun j => 2 ^ j * (u j S.fl).toNat) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))
    rw [hg, hd] at h1
    have : 0 < 2 ^ n := by positivity
    simp only [Bool.toNat_true, mul_one] at h1
    omega
  | go i c hc =>
    obtain ⟨W, u, rfl, hW, hr⟩ := H
    rw [upd_same _ _ hg]
    have h0 : h < 0 := by
      by_contra hc
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hc)
      rw [tp_in (by omega)] at hg
      simp at hg
    refine ⟨W, u, u, 0, ?_, Nat.zero_le _, rfl, fun _ _ => rfl, hr, fun e => ?_⟩
    · show h + 2 - 1 = _
      push_cast
      omega
    · rw [hc e, pow_zero, one_mul]
      have : ∀ k, Sum.elim (vl u 0) (vl u 0) k = 0 := by rintro (k | k) <;> simp [vl]
      simp [this]
  | sw i c c' d d' hc =>
    obtain ⟨W, u, v, n, rfl, hW, rfl, huv, hr, he⟩ := H
    have hn : n < W := by
      by_contra hc
      rw [tp_out (by omega)] at hg
      simp at hg
    rw [tp_in hn] at hg
    have hg := Sum.inr.inj hg
    refine ⟨W, u, Function.update v n d', n + 1, by show (n : ℤ) + 2 - 1 = _; push_cast; ring, hn,
      tp_upd hn d', fun j hj => ?_, hr, fun e => ?_⟩
    · rw [Function.update_of_ne (by omega)]
      exact huv j (by omega)
    · have h1 : vl (Function.update v n d') n = vl v n :=
        vl_congr fun j hj => Function.update_of_ne (by omega) _ _
      have h2 : (2 : ℤ) ^ (n + 1) * (c' e : ℤ) = 2 ^ n * (2 * (c' e : ℤ)) := by ring
      rw [h2, hc e, mul_add, he e, mul_sum, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [vl_succ, h1, Function.update_self, huv n le_rfl, hg]
      push_cast
      ring
  | fin i c hc =>
    obtain ⟨W, u, v, n, rfl, hW, rfl, huv, hr, he⟩ := H
    have hn : n = W := by
      by_contra hc
      rw [tp_in (by omega)] at hg
      simp at hg
    subst hn
    rw [upd_same _ _ hg]
    refine ⟨n, v, rfl, by show -1 ≤ (n : ℤ) + 0 - 1 ∧ (n : ℤ) + 0 - 1 < _; omega, hr.tail ⟨i, fun e => ?_⟩⟩
    rw [← he e, hc e, mul_zero]

theorem inv_reach {x : ℕ} : ∀ {n : ℕ} {c c' : (S.mach b).Cfg}, NTM.Reach n c c' →
    Inv (b := b) x c.q c.head c.tape → Inv (b := b) x c'.q c'.head c'.tape
  | 0, c, c', h, H => by
    have h : c = c' := h
    rwa [← h]
  | n + 1, c, c', ⟨d, hs, h⟩, H => by
    obtain ⟨γ, q', γ', m, T, hg, rfl⟩ := S.step_cases hs
    exact inv_reach h (inv_step T hg H)

theorem sound {x n : ℕ} (h : (S.mach b).Accepts x n) :
    ∃ r, Relation.ReflTransGen S.Stp (S.ini x) r ∧ r S.fl ≠ 0 := by
  obtain ⟨c, hc, hq⟩ := h
  have H : Inv (S := S) (b := b) x .init 0 ((S.mach b).init x).tape := by
    refine ⟨0, rfl, ?_⟩
    funext z
    unfold t0
    rw [if_neg (by omega)]
    rfl
  have := inv_reach hc H
  rw [hq] at this
  exact this

/-! ### Completeness -/

theorem run_init (x : ℕ) : ∀ n : ℕ, NTM.Reach n ((S.mach b).init x) (S.cf b .init n (t0 S x n))
  | 0 => by
    show (S.mach b).init x = _
    unfold NTM.init cf
    congr 1
    funext z
    unfold t0
    rw [if_neg (by omega)]
    rfl
  | n + 1 => by
    refine NTM.reach_succ (run_init x n) ?_
    have hn : t0 S x n n = .inl (ShortNPD.inp x n) := if_neg (by omega)
    have hu := t0_upd x n _ hn
    rcases ho : ShortNPD.inp x n with _ | β
    · rw [ho] at hn hu
      refine S.step_mk .ext hn (by show _ = (n : ℤ) + 2 - 1; push_cast; ring) ?_
      rw [← hu]
      simp
    · rw [ho] at hn hu
      refine S.step_mk (.rd β) hn (by show _ = (n : ℤ) + 2 - 1; push_cast; ring) hu.symm

theorem run_start (x W : ℕ) (h : Nat.size x ≤ W) : NTM.Reach (W + 1) ((S.mach b).init x)
    (S.cf b .back ((W : ℤ) - 1) (tp W (bits (S.ini x)))) := by
  refine NTM.reach_succ (run_init x W) ?_
  rw [t0_eq x W h]
  have h1 := tp_out (S := S) (W := W) (u := bits (S.ini x)) (h := (W : ℤ)) (by omega)
  exact S.step_mk .stop h1 (by show _ = (W : ℤ) + 0 - 1; ring) (upd_same _ _ h1).symm

theorem run_back (W : ℕ) (u : ℕ → S.K → Bool) : ∀ n : ℕ, n ≤ W →
    NTM.Reach n (S.cf b .back ((W : ℤ) - 1) (tp W u)) (S.cf b .back ((W : ℤ) - 1 - n) (tp W u))
  | 0, _ => by
    show _ = _
    simp
  | n + 1, hn => by
    refine NTM.reach_succ (run_back W u n (by omega)) ?_
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (W : ℤ) - 1 - n = j := ⟨W - 1 - n, by omega⟩
    have h1 : tp W u ((W : ℤ) - 1 - n) = .inr (u j) := by
      rw [hj, tp_in (by omega)]
    refine S.step_mk (.bk (u j)) h1 ?_ (upd_same _ _ h1).symm
    show _ = (W : ℤ) - 1 - n + 0 - 1
    push_cast
    ring

theorem run_acc (W : ℕ) (r : S.K → ℕ) (hr : r S.fl < 2 ^ W) (h0 : r S.fl ≠ 0) : ∃ n ≤ W, ∃ c,
    NTM.Reach n (S.cf b .back ((W : ℤ) - 1) (tp W (bits r))) c ∧ c.q = (S.mach b).acc := by
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h0
  have hjW : j < W := by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at hj
    simp at hj
  refine ⟨W - 1 - j + 1, by omega, S.cf b .acc j (tp W (bits r)),
    NTM.reach_succ (run_back W _ (W - 1 - j) (by omega)) ?_, rfl⟩
  have e : (W : ℤ) - 1 - ((W - 1 - j : ℕ) : ℤ) = j := by omega
  rw [e]
  have h1 := tp_in (S := S) (u := bits r) hjW
  exact S.step_mk (.ac _ hj) h1 (by show _ = (j : ℤ) + 1 - 1; ring) (upd_same _ _ h1).symm

section sweep
variable {i : S.I} {v : S.K ⊕ S.K → ℕ}

/-- The carries. -/
def car (i : S.I) (v : S.K ⊕ S.K → ℕ) (h : ℕ) (e : S.E) : ℤ :=
  -∑ k, S.A i e k * ((v k / 2 ^ h : ℕ) : ℤ)

theorem car_succ (h : ℕ) (e : S.E) : 2 * car i v (h + 1) e =
    car i v h e + ∑ k, S.A i e k * (((v k).testBit h).toNat : ℤ) := by
  have : ∀ k, ((v k / 2 ^ h : ℕ) : ℤ) =
      2 * ((v k / 2 ^ (h + 1) : ℕ) : ℤ) + (((v k).testBit h).toNat : ℤ) := by
    intro k
    rw [Nat.toNat_testBit, pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  unfold car
  simp only [this, mul_add, sum_add_distrib]
  have h2 : ∑ k, S.A i e k * (2 * ((v k / 2 ^ (h + 1) : ℕ) : ℤ)) =
      2 * ∑ k, S.A i e k * ((v k / 2 ^ (h + 1) : ℕ) : ℤ) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [h2]
  ring

theorem car_zero (he : ∀ e, S.B i e + ∑ k, S.A i e k * (v k : ℤ) = 0) (e : S.E) :
    car i v 0 e = S.B i e := by
  unfold car
  simp only [pow_zero, Nat.div_one]
  linarith [he e]

theorem car_bound (he : ∀ e, S.B i e + ∑ k, S.A i e k * (v k : ℤ) = 0)
    (hb : ∀ e, |S.B i e| ≤ b ∧ ∑ k, |S.A i e k| ≤ b) (e : S.E) : ∀ h, car i v h e ∈ Set.Icc (-b) b
  | 0 => by
    rw [car_zero he]
    exact abs_le.mp (hb e).1
  | h + 1 => by
    have h1 := car_bound he hb e h
    have h2 := car_succ (i := i) (v := v) h e
    have h3 : |∑ k, S.A i e k * (((v k).testBit h).toNat : ℤ)| ≤ b := by
      refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun k _ => ?_) (hb e).2)
      rw [abs_mul]
      cases (v k).testBit h <;> simp
    rw [abs_le] at h3
    rw [Set.mem_Icc] at *
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

theorem run_sweep {W : ℕ} {r r' : S.K → ℕ} (hr : ∀ k, r k < 2 ^ W) (hr' : ∀ k, r' k < 2 ^ W)
    (hb : ∀ i e, |S.B i e| ≤ b ∧ ∑ k, |S.A i e k| ≤ b) (h : S.Stp r r') :
    NTM.Reach (2 * W + 2) (S.cf b .back ((W : ℤ) - 1) (tp W (bits r)))
      (S.cf b .back ((W : ℤ) - 1) (tp W (bits r'))) := by
  obtain ⟨i, he⟩ := h
  have hB := fun e h => car_bound he (hb i) e h
  let c : ℕ → S.E → Set.Icc (-b) b := fun h e => ⟨car i (Sum.elim r r') h e, hB e h⟩
  let mx : ℕ → ℕ → S.K → Bool := fun h j => if j < h then bits r' j else bits r j
  have mx0 : mx 0 = bits r := by funext j; simp [mx]
  have key : ∀ n ≤ W, NTM.Reach n (S.cf b (.swp i (c 0)) 0 (tp W (bits r)))
      (S.cf b (.swp i (c n)) n (tp W (mx n))) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [mx0]
      rfl
    | succ n ih =>
      intro hn
      refine NTM.reach_succ (ih (by omega)) ?_
      have h1 : tp W (mx n) (n : ℤ) = .inr (bits r n) := by
        rw [tp_in (by omega)]
        simp [mx]
      refine S.step_mk (.sw i (c n) (c (n + 1)) (bits r n) (bits r' n) fun e => ?_) h1
        (by show _ = (n : ℤ) + 2 - 1; push_cast; ring) ?_
      · show 2 * car i (Sum.elim r r') (n + 1) e = car i (Sum.elim r r') n e + _
        rw [car_succ]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rcases k with k | k <;> rfl
      · rw [tp_upd (by omega)]
        congr 1
        funext j
        by_cases hj : j = n
        · subst hj
          simp [mx]
        · rw [Function.update_of_ne hj]
          simp only [mx]
          by_cases h2 : j < n
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
  have e1 : 2 * W + 2 = W + 1 + W + 1 := by ring
  rw [e1]
  have h1 := tp_out (S := S) (W := W) (u := bits r) (h := (W : ℤ) - 1 - W) (by omega)
  have s1 := NTM.reach_succ (run_back (b := b) W (bits r) W le_rfl)
    (S.step_mk (h' := 0) (.go i (c 0) fun e => car_zero he e) h1
      (by show _ = (W : ℤ) - 1 - W + 2 - 1; ring) (upd_same _ _ h1).symm)
  have h2 := tp_out (S := S) (W := W) (u := mx W) (h := (W : ℤ)) (by omega)
  refine NTM.reach_succ (NTM.reach_trans s1 (key W le_rfl)) ?_
  have h3 : tp W (mx W) = tp W (bits r') := by
    funext z
    unfold tp
    by_cases hz : 0 ≤ z ∧ z < W
    · rw [if_pos hz, if_pos hz]
      simp only [mx]
      rw [if_pos (by omega)]
    · rw [if_neg hz, if_neg hz]
  refine S.step_mk (.fin i (c W) fun e => ?_) h2 (by show _ = (W : ℤ) + 0 - 1; ring) ?_
  · show car i (Sum.elim r r') W e = 0
    unfold car
    rw [neg_eq_zero]
    refine sum_eq_zero fun k _ => ?_
    have : Sum.elim r r' k / 2 ^ W = 0 := by
      apply Nat.div_eq_of_lt
      rcases k with k | k
      · exact hr k
      · exact hr' k
    rw [this]
    simp
  · rw [upd_same _ _ h2, h3]

end sweep

theorem run_all {W : ℕ} (hb : ∀ i e, |S.B i e| ≤ b ∧ ∑ k, |S.A i e k| ≤ b) (r : ℕ → S.K → ℕ) :
    ∀ T : ℕ, (∀ t ≤ T, ∀ k, r t k < 2 ^ W) → (∀ t < T, S.Stp (r t) (r (t + 1))) →
    NTM.Reach (T * (2 * W + 2)) (S.cf b .back ((W : ℤ) - 1) (tp W (bits (r 0))))
      (S.cf b .back ((W : ℤ) - 1) (tp W (bits (r T))))
  | 0, _, _ => by
    rw [Nat.zero_mul]
    rfl
  | T + 1, h1, h2 => by
    rw [Nat.succ_mul]
    exact NTM.reach_trans (run_all hb r T (fun t ht => h1 t (by omega)) fun t ht => h2 t (by omega))
      (run_sweep (h1 T (by omega)) (h1 (T + 1) le_rfl) hb (h2 T (by omega)))

/-- A set accepted by a linear transition system in polynomially many steps, with numbers of
polynomially many bits, is in NP. -/
theorem inNP (S : LinSys) (L : Set ℕ) (P : Polynomial ℕ)
    (hs : ∀ x r, Relation.ReflTransGen S.Stp (S.ini x) r → r S.fl ≠ 0 → x ∈ L)
    (hc : ∀ x ∈ L, ∃ T ≤ P.eval (Nat.size x), ∃ r : ℕ → S.K → ℕ, r 0 = S.ini x ∧
      (∀ t ≤ T, ∀ k, r t k < 2 ^ P.eval (Nat.size x)) ∧ (∀ t < T, S.Stp (r t) (r (t + 1))) ∧
      r T S.fl ≠ 0) : InNP L := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ i e, |S.B i e| ≤ b ∧ ∑ k, |S.A i e k| ≤ b := by
    obtain ⟨b, hb⟩ := (Set.finite_range
      (fun p : S.I × S.E => |S.B p.1 p.2| + ∑ k, |S.A p.1 p.2 k|)).bddAbove
    refine ⟨b, fun i e => ?_⟩
    have h1 := hb ⟨(i, e), rfl⟩
    simp only at h1
    have h2 : 0 ≤ ∑ k, |S.A i e k| := sum_nonneg fun _ _ => abs_nonneg _
    have h3 := abs_nonneg (S.B i e)
    constructor <;> linarith
  refine ⟨S.mach b, P + 1 + P * (2 * P + 2) + P, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨T, hT, r, h0, hW, hst, hfl⟩ := hc x hx
    set W := P.eval (Nat.size x) with hWd
    have hx : Nat.size x ≤ W := by
      apply Nat.size_le.mpr
      have := hW 0 (Nat.zero_le _) S.inp
      rw [h0] at this
      simpa [ini] using this
    obtain ⟨n, hn, c, hcr, hcq⟩ := run_acc (b := b) W (r T) (hW T le_rfl _) hfl
    have h1 := run_all hb r T hW hst
    rw [h0] at h1
    refine ⟨W + 1 + T * (2 * W + 2) + n, ?_, c,
      NTM.reach_trans (NTM.reach_trans (run_start x W hx) h1) hcr, hcq⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat, ← hWd]
    have := Nat.mul_le_mul_right (2 * W + 2) hT
    omega
  · rintro ⟨t, -, ht⟩
    obtain ⟨r, h1, h2⟩ := sound ht
    exact hs x r h1 h2

end LinSys
end ShortNPD
