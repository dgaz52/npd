/-
Polynomial equations with a size budget.

`Short S H` says: there is one polynomial equation in the variables `v`, in finitely many unknowns
`w` and in a guard `V`, such that
* (soundness) a zero whose unknowns are all below `2 ^ V` forces `S v`;
* (completeness) if `H N v` and `V < 2 ^ N`, there is a zero whose unknowns are below
  `2 ^ ((N + 2) ^ C)`, with `C` fixed.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic

@[expose] public section

namespace ShortNPD

/-! ### Polynomially bounded functions -/

/-- Polynomially bounded. -/
def PB (f : ℕ → ℕ) : Prop := ∃ C : ℕ, ∀ N, f N ≤ (N + 2) ^ C

theorem PB.id : PB (fun N => N) := ⟨1, fun N => by simp⟩

theorem PB.const (c : ℕ) : PB (fun _ => c) :=
  ⟨c, fun N => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) c)⟩

theorem PB.mono {f g : ℕ → ℕ} (hg : PB g) (h : ∀ N, f N ≤ g N) : PB f := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun N => (h N).trans (hC N)⟩

theorem PB.add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun N => f N + g N) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨max C D + 1, fun N => ?_⟩
  have h1 : f N ≤ (N + 2) ^ max C D :=
    (hC N).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : g N ≤ (N + 2) ^ max C D :=
    (hD N).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  calc f N + g N ≤ (N + 2) ^ max C D * 2 := by omega
    _ ≤ (N + 2) ^ max C D * (N + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (N + 2) ^ (max C D + 1) := (pow_succ _ _).symm

theorem PB.mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun N => f N * g N) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, fun N => by rw [pow_add]; exact Nat.mul_le_mul (hC N) (hD N)⟩

theorem PB.pow {f : ℕ → ℕ} (hf : PB f) (k : ℕ) : PB (fun N => f N ^ k) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C * k, fun N => by rw [pow_mul]; exact Nat.pow_le_pow_left (hC N) k⟩

theorem PB.comp {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun N => f (g N)) := by
  obtain ⟨C, hC⟩ := hf
  have h2 : PB (fun N => g N + 2) := hg.add (PB.const 2)
  exact (h2.pow C).mono fun N => hC (g N)

/-! ### Polynomial functions -/

/-- A polynomial function with integer coefficients on tuples of naturals. -/
def IsP {ι : Type} (f : (ι → ℕ) → ℤ) : Prop :=
  ∃ p : MvPolynomial ι ℤ, ∀ v, f v = MvPolynomial.eval (fun i => (v i : ℤ)) p

namespace IsP
variable {ι κ : Type}

theorem const (c : ℤ) : IsP (fun _ : ι → ℕ => c) := ⟨MvPolynomial.C c, fun v => by simp⟩

theorem var (i : ι) : IsP (fun v : ι → ℕ => (v i : ℤ)) := ⟨MvPolynomial.X i, fun v => by simp⟩

theorem add {f g : (ι → ℕ) → ℤ} (hf : IsP f) (hg : IsP g) : IsP (fun v => f v + g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun v => by simp [hp, hq]⟩

theorem mul {f g : (ι → ℕ) → ℤ} (hf : IsP f) (hg : IsP g) : IsP (fun v => f v * g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun v => by simp [hp, hq]⟩

theorem sub {f g : (ι → ℕ) → ℤ} (hf : IsP f) (hg : IsP g) : IsP (fun v => f v - g v) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun v => by simp [hp, hq]⟩

theorem subst {f : (κ → ℕ) → ℤ} (hf : IsP f) (g : κ → (ι → ℕ) → ℕ)
    (hg : ∀ k, IsP (fun v => (g k v : ℤ))) : IsP (fun v => f (fun k => g k v)) := by
  obtain ⟨p, hp⟩ := hf
  choose q hq using hg
  refine ⟨MvPolynomial.bind₁ q p, fun v => ?_⟩
  have h1 : (fun k => ((g k v : ℕ) : ℤ)) =
      fun k => MvPolynomial.eval (fun i => (v i : ℤ)) (q k) := by
    funext k; exact hq k v
  have h2 := MvPolynomial.aeval_bind₁ (fun i => (v i : ℤ)) q p
  simp only [MvPolynomial.aeval_eq_eval] at h2
  show f (fun k => g k v) = _
  rw [hp, h1]
  exact h2.symm

theorem reindex {f : (ι → ℕ) → ℤ} (hf : IsP f) (φ : ι → κ) : IsP (fun v : κ → ℕ => f (v ∘ φ)) :=
  hf.subst (fun i v => v (φ i)) fun i => var (φ i)

end IsP

/-- A polynomial function with natural values. -/
def IsN {ι : Type} (f : (ι → ℕ) → ℕ) : Prop := IsP (fun v => (f v : ℤ))

namespace IsN
variable {ι κ : Type}

theorem const (c : ℕ) : IsN (fun _ : ι → ℕ => c) := IsP.const _

theorem var (i : ι) : IsN (fun v : ι → ℕ => v i) := IsP.var i

theorem add {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) : IsN (fun v => f v + g v) := by
  have := IsP.add hf hg
  simpa [IsN] using this

theorem mul {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) : IsN (fun v => f v * g v) := by
  have := IsP.mul hf hg
  simpa [IsN] using this

theorem pow {f : (ι → ℕ) → ℕ} (hf : IsN f) (k : ℕ) : IsN (fun v => f v ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem sum {α : Type} (s : Finset α) {f : α → (ι → ℕ) → ℕ} (hf : ∀ a, IsN (f a)) :
    IsN (fun v => ∑ a ∈ s, f a v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (hf a).add ih

theorem ite {p : Prop} [Decidable p] {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) :
    IsN (fun v => if p then f v else g v) := by
  by_cases h : p <;> simpa [h]

end IsN

/-- Prove that an explicit expression is polynomial. -/
macro "isn" : tactic => `(tactic| repeat' (first
  | exact IsN.const _ | exact IsN.var _ | apply IsN.add | apply IsN.mul | apply IsN.pow
  | apply IsN.ite | (apply IsN.sum; intro _)))

/-! ### The budgeted calculus -/

/-- The combined valuation: guard, variables, unknowns. -/
def env {ι κ : Type} (V : ℕ) (v : ι → ℕ) (w : κ → ℕ) : Option (ι ⊕ κ) → ℕ
  | none => V
  | some (Sum.inl i) => v i
  | some (Sum.inr k) => w k

/-- See the file header. -/
def Short {ι : Type} (S : (ι → ℕ) → Prop) (H : ℕ → (ι → ℕ) → Prop) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (F : (Option (ι ⊕ κ) → ℕ) → ℤ), IsP F ∧
    (∀ V v w, (∀ k, w k < 2 ^ V) → F (env V v w) = 0 → S v) ∧
    ∃ C : ℕ, ∀ N V v, V < 2 ^ N → H N v →
      ∃ w : κ → ℕ, F (env V v w) = 0 ∧ ∀ k, w k < 2 ^ ((N + 2) ^ C)

namespace Short
variable {ι : Type}

theorem mono {S S' : (ι → ℕ) → Prop} {H H' : ℕ → (ι → ℕ) → Prop} (h : Short S H)
    (hS : ∀ v, S v → S' v) (f : ℕ → ℕ) (hf : PB f) (hN : ∀ N, N ≤ f N)
    (hH : ∀ N v, H' N v → H (f N) v) : Short S' H' := by
  obtain ⟨κ, i, F, hF, hs, C, hc⟩ := h
  refine ⟨κ, i, F, hF, fun V v w hw h0 => hS v (hs V v w hw h0), ?_⟩
  obtain ⟨D, hD⟩ := ((hf.add (PB.const 2)).pow C)
  refine ⟨D, fun N V v hV hv => ?_⟩
  obtain ⟨w, h0, hw⟩ := hc (f N) V v (hV.trans_le (Nat.pow_le_pow_right (by omega) (hN N)))
    (hH N v hv)
  exact ⟨w, h0, fun k => (hw k).trans_le (Nat.pow_le_pow_right (by omega) (hD N))⟩

theorem mono' {S S' : (ι → ℕ) → Prop} {H H' : ℕ → (ι → ℕ) → Prop} (h : Short S H)
    (hS : ∀ v, S v → S' v) (hH : ∀ N v, H' N v → H N v) : Short S' H' :=
  h.mono hS (fun N => N) PB.id (fun _ => le_rfl) hH

theorem eq {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) :
    Short (fun v => f v = g v) (fun _ v => f v = g v) := by
  refine ⟨Empty, inferInstance, fun e => (f (e ∘ fun i => some (Sum.inl i)) : ℤ) -
    (g (e ∘ fun i => some (Sum.inl i)) : ℤ), ?_, ?_, 0, ?_⟩
  · exact (IsP.reindex hf _).sub (IsP.reindex hg _)
  · intro V v w _ h0
    have : (f v : ℤ) = g v := by
      have := sub_eq_zero.mp h0
      exact this
    exact_mod_cast this
  · intro N V v _ h
    refine ⟨fun k => k.elim, ?_, fun k => k.elim⟩
    have : (f v : ℤ) - g v = 0 := by rw [h]; ring
    exact this

theorem and {S S' : (ι → ℕ) → Prop} {H H' : ℕ → (ι → ℕ) → Prop} (h : Short S H) (h' : Short S' H') :
    Short (fun v => S v ∧ S' v) (fun N v => H N v ∧ H' N v) := by
  obtain ⟨κ, i, F, hF, hs, C, hc⟩ := h
  obtain ⟨κ', i', F', hF', hs', C', hc'⟩ := h'
  let a : Option (ι ⊕ κ) → Option (ι ⊕ (κ ⊕ κ')) := Option.map (Sum.map id Sum.inl)
  let a' : Option (ι ⊕ κ') → Option (ι ⊕ (κ ⊕ κ')) := Option.map (Sum.map id Sum.inr)
  have ea : ∀ V v (w : κ ⊕ κ' → ℕ), env V v w ∘ a = env V v (w ∘ Sum.inl) := by
    intro V v w; funext o; rcases o with _ | (i | k) <;> rfl
  have ea' : ∀ V v (w : κ ⊕ κ' → ℕ), env V v w ∘ a' = env V v (w ∘ Sum.inr) := by
    intro V v w; funext o; rcases o with _ | (i | k) <;> rfl
  refine ⟨κ ⊕ κ', inferInstance, fun e => F (e ∘ a) * F (e ∘ a) + F' (e ∘ a') * F' (e ∘ a'),
    ?_, ?_, max C C', ?_⟩
  · exact ((hF.reindex a).mul (hF.reindex a)).add ((hF'.reindex a').mul (hF'.reindex a'))
  · intro V v w hw h0
    simp only [ea, ea'] at h0
    have h1 : F (env V v (w ∘ Sum.inl)) = 0 := by nlinarith [mul_self_nonneg (F (env V v (w ∘ Sum.inl))), mul_self_nonneg (F' (env V v (w ∘ Sum.inr)))]
    have h2 : F' (env V v (w ∘ Sum.inr)) = 0 := by nlinarith [mul_self_nonneg (F (env V v (w ∘ Sum.inl))), mul_self_nonneg (F' (env V v (w ∘ Sum.inr)))]
    exact ⟨hs V v _ (fun k => hw _) h1, hs' V v _ (fun k => hw _) h2⟩
  · intro N V v hV h
    obtain ⟨w, h0, hw⟩ := hc N V v hV h.1
    obtain ⟨w', h0', hw'⟩ := hc' N V v hV h.2
    refine ⟨Sum.elim w w', ?_, ?_⟩
    · simp only [ea, ea', Sum.elim_comp_inl, Sum.elim_comp_inr, h0, h0']
      simp
    · rintro (k | k)
      · exact (hw k).trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      · exact (hw' k).trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

/-- Existential quantification over finitely many new unknowns. -/
theorem exP {κ' : Type} [Fintype κ'] {S : (ι ⊕ κ' → ℕ) → Prop} {H : ℕ → (ι ⊕ κ' → ℕ) → Prop}
    (h : Short S H) (p : ℕ → ℕ) (hp : PB p) : Short (fun v => ∃ w : κ' → ℕ, S (Sum.elim v w))
      (fun N v => ∃ w : κ' → ℕ, H N (Sum.elim v w) ∧ ∀ k, w k < 2 ^ p N) := by
  obtain ⟨κ, i, F, hF, hs, C, hc⟩ := h
  obtain ⟨D, hD⟩ := hp
  let a : Option ((ι ⊕ κ') ⊕ κ) → Option (ι ⊕ (κ' ⊕ κ)) := Option.map (Equiv.sumAssoc ι κ' κ)
  have ea : ∀ V v (w : κ' ⊕ κ → ℕ),
      env V v w ∘ a = env V (Sum.elim v (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    intro V v w; funext o; rcases o with _ | ((i | k) | k) <;> rfl
  refine ⟨κ' ⊕ κ, inferInstance, fun e => F (e ∘ a), hF.reindex a, ?_, max D C, ?_⟩
  · intro V v w hw h0
    simp only [ea] at h0
    exact ⟨w ∘ Sum.inl, hs V _ _ (fun k => hw _) h0⟩
  · rintro N V v hV ⟨w, hH, hw⟩
    obtain ⟨w', h0, hw'⟩ := hc N V _ hV hH
    refine ⟨Sum.elim w w', ?_, ?_⟩
    · simp only [ea, Sum.elim_comp_inl, Sum.elim_comp_inr, h0]
    · rintro (k | k)
      · refine (hw k).trans_le (Nat.pow_le_pow_right (by omega) ?_)
        exact (hD N).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      · exact (hw' k).trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem ex {κ' : Type} [Fintype κ'] {S : (ι ⊕ κ' → ℕ) → Prop} {H : ℕ → (ι ⊕ κ' → ℕ) → Prop}
    (h : Short S H) : Short (fun v => ∃ w : κ' → ℕ, S (Sum.elim v w))
      (fun N v => ∃ w : κ' → ℕ, H N (Sum.elim v w) ∧ ∀ k, w k < 2 ^ N) :=
  h.exP (fun N => N) PB.id

/-- Change of scale. -/
theorem scale {S : (ι → ℕ) → Prop} {H : ℕ → (ι → ℕ) → Prop} (h : Short S H) (p : ℕ → ℕ)
    (hp : PB p) (hN : ∀ N, N ≤ p N) : Short S (fun N => H (p N)) :=
  h.mono (fun _ h => h) p hp hN (fun _ _ h => h)

/-- Substitution of polynomial functions for the variables. -/
theorem subst {κ : Type} {S : (κ → ℕ) → Prop} {H : ℕ → (κ → ℕ) → Prop} (h : Short S H)
    (g : κ → (ι → ℕ) → ℕ) (hg : ∀ k, IsN (g k)) :
    Short (fun v => S (fun k => g k v)) (fun N v => H N (fun k => g k v)) := by
  obtain ⟨κ0, i, F, hF, hs, C, hc⟩ := h
  let G : Option (κ ⊕ κ0) → (Option (ι ⊕ κ0) → ℕ) → ℕ := fun o e => match o with
    | none => e none
    | some (Sum.inl k) => g k (fun j => e (some (Sum.inl j)))
    | some (Sum.inr k) => e (some (Sum.inr k))
  have hG : ∀ V v (w : κ0 → ℕ), (fun o => G o (env V v w)) = env V (fun k => g k v) w := by
    intro V v w; funext o; rcases o with _ | (k | k) <;> rfl
  refine ⟨κ0, i, fun e => F (fun o => G o e), hF.subst G ?_, ?_, C, ?_⟩
  · rintro (_ | (k | k))
    · exact IsP.var none
    · exact IsP.reindex (hg k) (fun j => some (Sum.inl j))
    · exact IsP.var (some (Sum.inr k))
  · intro V v w hw h0
    have h0' : F (fun o => G o (env V v w)) = 0 := h0
    rw [hG] at h0'
    exact hs V _ w hw h0'
  · intro N V v hV hH
    obtain ⟨w, h0, hw⟩ := hc N V _ hV hH
    refine ⟨w, ?_, hw⟩
    show F (fun o => G o (env V v w)) = 0
    rw [hG]; exact h0

theorem true_ : Short (fun _ : ι → ℕ => True) (fun _ _ => True) :=
  (eq (f := fun _ : ι → ℕ => 0) (g := fun _ => 0) (IsN.const 0) (IsN.const 0)).mono'
    (fun _ _ => trivial) (fun _ _ _ => rfl)

/-- Finite conjunctions. -/
theorem all {J : Type} [Finite J] {S : J → (ι → ℕ) → Prop} {H : J → ℕ → (ι → ℕ) → Prop}
    (h : ∀ j, Short (S j) (H j)) : Short (fun v => ∀ j, S j v) (fun N v => ∀ j, H j N v) := by
  classical
  have := Fintype.ofFinite J
  have key : ∀ s : Finset J, Short (fun v => ∀ j ∈ s, S j v) (fun N v => ∀ j ∈ s, H j N v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact true_.mono' (fun _ _ => by simp) (fun _ _ _ => trivial)
    | insert a s _ ih =>
      exact ((h a).and ih).mono' (fun v hv => by simpa using hv) (fun N v hv => by simpa using hv)
  exact (key Finset.univ).mono' (fun v hv j => hv j (Finset.mem_univ j)) (fun N v hv j _ => hv j)

/-- The guard: `t < 2 ^ x`, complete as soon as `x` is at least `2 ^ N`. -/
theorem guard {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) (p : ℕ → ℕ) (hp : PB p) :
    Short (fun v => f v < 2 ^ g v)
      (fun N v => f v < 2 ^ p N ∧ 2 ^ N ≤ g v ∧ g v < 2 ^ p N) := by
  obtain ⟨C, hC⟩ := hp
  let r : ι → Option (ι ⊕ Bool) := fun i => some (Sum.inl i)
  let F : (Option (ι ⊕ Bool) → ℕ) → ℤ := fun e =>
    ((f (e ∘ r) : ℤ) - e (some (Sum.inr true))) * ((f (e ∘ r) : ℤ) - e (some (Sum.inr true))) +
    ((g (e ∘ r) : ℤ) - (e none + e (some (Sum.inr false)))) *
      ((g (e ∘ r) : ℤ) - (e none + e (some (Sum.inr false))))
  have p1 : IsP (fun e : Option (ι ⊕ Bool) → ℕ => (f (e ∘ r) : ℤ) - e (some (Sum.inr true))) :=
    (IsP.reindex hf r).sub (IsP.var _)
  have p2 : IsP (fun e : Option (ι ⊕ Bool) → ℕ =>
      (g (e ∘ r) : ℤ) - (e none + e (some (Sum.inr false)))) :=
    (IsP.reindex hg r).sub ((IsP.var _).add (IsP.var _))
  have hF : ∀ V v (w : Bool → ℕ), F (env V v w) =
      ((f v : ℤ) - w true) * ((f v : ℤ) - w true) +
      ((g v : ℤ) - (V + w false)) * ((g v : ℤ) - (V + w false)) := fun _ _ _ => rfl
  refine ⟨Bool, inferInstance, F, (p1.mul p1).add (p2.mul p2), ?_, C, ?_⟩
  · intro V v w hw h0
    rw [hF] at h0
    have h1 : (f v : ℤ) - w true = 0 := by
      nlinarith [mul_self_nonneg ((f v : ℤ) - w true), mul_self_nonneg ((g v : ℤ) - (V + w false))]
    have h2 : (g v : ℤ) - (V + w false) = 0 := by
      nlinarith [mul_self_nonneg ((f v : ℤ) - w true), mul_self_nonneg ((g v : ℤ) - (V + w false))]
    have h3 : f v = w true := by omega
    have h4 : g v = V + w false := by omega
    rw [h3, h4]
    exact (hw true).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  · rintro N V v hV ⟨h1, h2, h3⟩
    refine ⟨fun b => if b then f v else g v - V, ?_, ?_⟩
    · rw [hF]
      have : ((g v - V : ℕ) : ℤ) = (g v : ℤ) - V := by
        rw [Nat.cast_sub]; omega
      simp [this]
    · rintro (_ | _)
      · simp only [Bool.false_eq_true, if_false]
        exact (Nat.sub_le _ _).trans_lt (h3.trans_le (Nat.pow_le_pow_right (by omega) (hC N)))
      · simp only [if_true]
        exact h1.trans_le (Nat.pow_le_pow_right (by omega) (hC N))

theorem le {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) :
    Short (fun v => f v ≤ g v) (fun N v => f v ≤ g v ∧ g v < 2 ^ N) := by
  have h : Short (fun x : ι ⊕ Unit → ℕ => f (x ∘ Sum.inl) + x (Sum.inr ()) = g (x ∘ Sum.inl)) _ :=
    Short.eq (IsN.add (IsP.reindex hf _) (IsN.var _)) (IsP.reindex hg _)
  refine h.ex.mono' ?_ ?_
  · rintro v ⟨w, hw⟩
    simp only [Sum.elim_comp_inl, Sum.elim_inr] at hw
    omega
  · rintro N v ⟨h1, h2⟩
    refine ⟨fun _ => g v - f v, ?_, fun _ => (Nat.sub_le _ _).trans_lt h2⟩
    simp only [Sum.elim_comp_inl, Sum.elim_inr]
    omega

theorem lt {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) :
    Short (fun v => f v < g v) (fun N v => f v < g v ∧ g v < 2 ^ N) :=
  Short.le (hf.add (IsN.const 1)) hg

theorem modEq {f g m : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) (hm : IsN m) :
    Short (fun v => f v ≡ g v [MOD m v])
      (fun N v => f v ≡ g v [MOD m v] ∧ f v < 2 ^ N ∧ g v < 2 ^ N) := by
  have h : Short (fun x : ι ⊕ Bool → ℕ => f (x ∘ Sum.inl) + m (x ∘ Sum.inl) * x (Sum.inr true) =
      g (x ∘ Sum.inl) + m (x ∘ Sum.inl) * x (Sum.inr false)) _ :=
    Short.eq (IsN.add (IsP.reindex hf _) (IsN.mul (IsP.reindex hm _) (IsN.var _)))
      (IsN.add (IsP.reindex hg _) (IsN.mul (IsP.reindex hm _) (IsN.var _)))
  refine h.ex.mono' ?_ ?_
  · rintro v ⟨w, hw⟩
    simp only [Sum.elim_comp_inl, Sum.elim_inr] at hw
    have : (f v + m v * w true) % m v = (g v + m v * w false) % m v := by rw [hw]
    simpa [Nat.ModEq] using this
  · rintro N v ⟨h1, h2, h3⟩
    rcases Nat.eq_zero_or_pos (m v) with hm0 | hmp
    · refine ⟨fun _ => 0, ?_, fun _ => by positivity⟩
      rw [hm0] at h1
      simpa [Nat.ModEq] using h1
    rcases le_total (f v) (g v) with hl | hl
    · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hl).mp h1
      refine ⟨fun b => if b then c else 0, ?_, ?_⟩
      · simp only [Sum.elim_comp_inl, Sum.elim_inr]
        simp
        omega
      · have : c ≤ m v * c := Nat.le_mul_of_pos_left _ hmp
        rintro (_ | _) <;> simp <;> omega
    · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hl).mp h1.symm
      refine ⟨fun b => if b then 0 else c, ?_, ?_⟩
      · simp only [Sum.elim_comp_inl, Sum.elim_inr]
        simp
        omega
      · have : c ≤ m v * c := Nat.le_mul_of_pos_left _ hmp
        rintro (_ | _) <;> simp <;> omega

theorem coprime {f g : (ι → ℕ) → ℕ} (hf : IsN f) (hg : IsN g) :
    Short (fun v => Nat.Coprime (f v) (g v))
      (fun N v => Nat.Coprime (f v) (g v) ∧ 0 < f v ∧ 0 < g v ∧ f v < 2 ^ N ∧ g v < 2 ^ N) := by
  have h : Short (fun x : ι ⊕ Bool → ℕ => f (x ∘ Sum.inl) * x (Sum.inr true) =
      g (x ∘ Sum.inl) * x (Sum.inr false) + 1) _ :=
    Short.eq (IsN.mul (IsP.reindex hf _) (IsN.var _))
      ((IsN.mul (IsP.reindex hg _) (IsN.var _)).add (IsN.const 1))
  refine h.ex.mono' ?_ ?_
  · rintro v ⟨w, hw⟩
    simp only [Sum.elim_comp_inl, Sum.elim_inr] at hw
    refine Nat.Coprime.symm (Nat.coprime_of_dvd' ?_)
    intro k _ hk1 hk2
    have h1 : k ∣ g v * w false + 1 := hw ▸ hk2.mul_right _
    exact (Nat.dvd_add_right (hk1.mul_right _)).mp h1
  · rintro N v ⟨h1, h2, h3, h4, h5⟩
    rcases Nat.lt_or_ge 1 (g v) with hg1 | hg1
    · obtain ⟨u, hu1, hu2⟩ := Nat.exists_mul_mod_eq_one_of_coprime h1 hg1
      refine ⟨fun b => if b then u else f v * u / g v, ?_, ?_⟩
      · simp only [Sum.elim_comp_inl, Sum.elim_inr]
        simp
        have := Nat.div_add_mod (f v * u) (g v)
        omega
      · have : f v * u / g v < 2 ^ N := by
          refine lt_of_le_of_lt ?_ h4
          exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hu1.le)
        rintro (_ | _) <;> simp <;> omega
    · have hg1 : g v = 1 := by omega
      refine ⟨fun b => if b then 1 else f v - 1, ?_, ?_⟩
      · simp only [Sum.elim_comp_inl, Sum.elim_inr, hg1]
        simp
        omega
      · rintro (_ | _)
        · show f v - 1 < 2 ^ N
          omega
        · show 1 < 2 ^ N
          omega

end Short

end ShortNPD
