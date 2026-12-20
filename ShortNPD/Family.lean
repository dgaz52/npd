/-
Families of instances.  `Sh 𝔽 S val` says: some polynomial equation is sound for `S` and has short
solutions at all the valuations `val a`, for `a` in the family `𝔽`.
-/
module

public import ShortNPD.PowGadget

@[expose] public section

namespace ShortNPD

/-- A family of instances with sizes `sz` and guards `V`. -/
structure Fam where
  A : Type
  sz : A → ℕ
  V : A → ℕ
  hV : ∀ a, V a < 2 ^ sz a

variable (𝔽 : Fam)

/-- At most exponential in the size. -/
def Ex (f : 𝔽.A → ℕ) : Prop := ∃ p, PB p ∧ ∀ a, f a < 2 ^ p (𝔽.sz a)

/-- At most polynomial in the size. -/
def Po (f : 𝔽.A → ℕ) : Prop := ∃ p, PB p ∧ ∀ a, f a ≤ p (𝔽.sz a)

variable {𝔽}

namespace Po

theorem size : Po 𝔽 𝔽.sz := ⟨fun N => N, PB.id, fun _ => le_rfl⟩

theorem const (c : ℕ) : Po 𝔽 (fun _ => c) := ⟨_, PB.const c, fun _ => le_rfl⟩

theorem mono {f g : 𝔽.A → ℕ} (hg : Po 𝔽 g) (h : ∀ a, f a ≤ g a) : Po 𝔽 f := by
  obtain ⟨p, hp, hq⟩ := hg
  exact ⟨p, hp, fun a => (h a).trans (hq a)⟩

theorem add {f g : 𝔽.A → ℕ} (hf : Po 𝔽 f) (hg : Po 𝔽 g) : Po 𝔽 (fun a => f a + g a) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  exact ⟨_, hp.add hq, fun a => Nat.add_le_add (hf a) (hg a)⟩

theorem mul {f g : 𝔽.A → ℕ} (hf : Po 𝔽 f) (hg : Po 𝔽 g) : Po 𝔽 (fun a => f a * g a) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  exact ⟨_, hp.mul hq, fun a => Nat.mul_le_mul (hf a) (hg a)⟩

theorem pow {f : 𝔽.A → ℕ} (hf : Po 𝔽 f) (k : ℕ) : Po 𝔽 (fun a => f a ^ k) := by
  obtain ⟨p, hp, hf⟩ := hf
  exact ⟨_, hp.pow k, fun a => Nat.pow_le_pow_left (hf a) k⟩

end Po

namespace Ex

theorem mono {f g : 𝔽.A → ℕ} (hg : Ex 𝔽 g) (h : ∀ a, f a ≤ g a) : Ex 𝔽 f := by
  obtain ⟨p, hp, hq⟩ := hg
  exact ⟨p, hp, fun a => (h a).trans_lt (hq a)⟩

theorem two_pow {f : 𝔽.A → ℕ} (hf : Po 𝔽 f) : Ex 𝔽 (fun a => 2 ^ f a) := by
  obtain ⟨p, hp, hf⟩ := hf
  exact ⟨fun N => p N + 1, hp.add (PB.const 1), fun a =>
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_of_le (hf a))⟩

theorem of_po {f : 𝔽.A → ℕ} (hf : Po 𝔽 f) : Ex 𝔽 f :=
  (two_pow hf).mono fun _ => Nat.lt_two_pow_self.le

theorem const (c : ℕ) : Ex 𝔽 (fun _ => c) := of_po (Po.const c)

theorem mul {f g : 𝔽.A → ℕ} (hf : Ex 𝔽 f) (hg : Ex 𝔽 g) : Ex 𝔽 (fun a => f a * g a) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨_, hp.add hq, fun a => ?_⟩
  rw [pow_add]
  exact Nat.mul_lt_mul'' (hf a) (hg a)

theorem add {f g : 𝔽.A → ℕ} (hf : Ex 𝔽 f) (hg : Ex 𝔽 g) : Ex 𝔽 (fun a => f a + g a) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨_, (hp.add hq).add (PB.const 1), fun a => ?_⟩
  have h1 : 2 ^ p (𝔽.sz a) ≤ 2 ^ (p (𝔽.sz a) + q (𝔽.sz a)) := two_pow_le (by omega)
  have h2 : 2 ^ q (𝔽.sz a) ≤ 2 ^ (p (𝔽.sz a) + q (𝔽.sz a)) := two_pow_le (by omega)
  have := hf a
  have := hg a
  show f a + g a < _
  rw [pow_succ]
  omega

theorem pow {f e : 𝔽.A → ℕ} (hf : Ex 𝔽 f) (he : Po 𝔽 e) : Ex 𝔽 (fun a => f a ^ e a) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, he⟩ := he
  refine ⟨_, (hp.mul hq).add (PB.const 1), fun a => ?_⟩
  refine (Nat.pow_le_pow_left (hf a).le _).trans_lt ?_
  rw [← pow_mul]
  refine Nat.pow_lt_pow_right (by omega) ?_
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (he a))

end Ex

/-- Prove size bounds of explicit expressions. -/
macro "szb" : tactic => `(tactic| repeat' (first
  | assumption | exact Po.size | exact Po.const _ | exact Ex.const _ | apply Po.add | apply Po.mul
  | apply Po.pow | apply Ex.add | apply Ex.mul | apply Ex.pow
  | (apply Ex.of_po; assumption)))

variable (𝔽)

/-- See the file header. -/
def Sh {ι : Type} (S : (ι → ℕ) → Prop) (val : 𝔽.A → ι → ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (F : (Option (ι ⊕ κ) → ℕ) → ℤ), IsP F ∧
    (∀ V v w, (∀ k, w k < 2 ^ V) → F (env V v w) = 0 → S v) ∧
    ∃ C : ℕ, ∀ a, ∃ w : κ → ℕ, F (env (𝔽.V a) (val a) w) = 0 ∧ ∀ k, w k < 2 ^ ((𝔽.sz a + 2) ^ C)

variable {𝔽}

namespace Sh
variable {ι : Type} {val : 𝔽.A → ι → ℕ}

theorem of {S : (ι → ℕ) → Prop} {H : ℕ → (ι → ℕ) → Prop} (h : Short S H) (p : ℕ → ℕ) (hp : PB p)
    (hN : ∀ N, N ≤ p N) (hH : ∀ a, H (p (𝔽.sz a)) (val a)) : Sh 𝔽 S val := by
  obtain ⟨κ, i, F, hF, hs, C, hc⟩ := h.scale p hp hN
  exact ⟨κ, i, F, hF, hs, C, fun a => hc _ _ _ (𝔽.hV a) (hH a)⟩

theorem mono {S S' : (ι → ℕ) → Prop} (h : Sh 𝔽 S val) (hS : ∀ v, S v → S' v) : Sh 𝔽 S' val := by
  obtain ⟨κ, i, F, hF, hs, hc⟩ := h
  exact ⟨κ, i, F, hF, fun V v w hw h0 => hS v (hs V v w hw h0), hc⟩

/-- `Sh` as a special case of `Short`. -/
theorem toShort {S : (ι → ℕ) → Prop} (h : Sh 𝔽 S val) :
    ∃ (κ : Type) (_ : Fintype κ) (F : (Option (ι ⊕ κ) → ℕ) → ℤ), IsP F ∧
    (∀ V v w, (∀ k, w k < 2 ^ V) → F (env V v w) = 0 → S v) ∧
    ∃ C : ℕ, ∀ a, ∃ w : κ → ℕ, F (env (𝔽.V a) (val a) w) = 0 ∧ ∀ k, w k < 2 ^ ((𝔽.sz a + 2) ^ C) := h

theorem and {S S' : (ι → ℕ) → Prop} (h : Sh 𝔽 S val) (h' : Sh 𝔽 S' val) :
    Sh 𝔽 (fun v => S v ∧ S' v) val := by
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
  · intro x
    obtain ⟨w, h0, hw⟩ := hc x
    obtain ⟨w', h0', hw'⟩ := hc' x
    refine ⟨Sum.elim w w', ?_, ?_⟩
    · simp only [ea, ea', Sum.elim_comp_inl, Sum.elim_comp_inr, h0, h0']
      simp
    · rintro (k | k)
      · exact (hw k).trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      · exact (hw' k).trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

/-- New unknowns, given by the functions `W`. -/
theorem ex {κ' : Type} [Fintype κ'] {S : (ι ⊕ κ' → ℕ) → Prop} (W : κ' → 𝔽.A → ℕ)
    (hW : ∀ k, Ex 𝔽 (W k)) (h : Sh 𝔽 S (fun a => Sum.elim (val a) (fun k => W k a))) :
    Sh 𝔽 (fun v => ∃ w : κ' → ℕ, S (Sum.elim v w)) val := by
  obtain ⟨κ, i, F, hF, hs, C, hc⟩ := h
  choose p hp hq using hW
  choose D hD using hp
  let a : Option ((ι ⊕ κ') ⊕ κ) → Option (ι ⊕ (κ' ⊕ κ)) := Option.map (Equiv.sumAssoc ι κ' κ)
  have ea : ∀ V v (w : κ' ⊕ κ → ℕ),
      env V v w ∘ a = env V (Sum.elim v (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    intro V v w; funext o; rcases o with _ | ((i | k) | k) <;> rfl
  refine ⟨κ' ⊕ κ, inferInstance, fun e => F (e ∘ a), hF.reindex a, ?_,
    max (Finset.univ.sup D) C, ?_⟩
  · intro V v w hw h0
    simp only [ea] at h0
    exact ⟨w ∘ Sum.inl, hs V _ _ (fun k => hw _) h0⟩
  · intro x
    obtain ⟨w', h0, hw'⟩ := hc x
    refine ⟨Sum.elim (fun k => W k x) w', ?_, ?_⟩
    · simp only [ea, Sum.elim_comp_inl, Sum.elim_comp_inr, h0]
    · rintro (k | k)
      · refine (hq k x).trans_le (Nat.pow_le_pow_right (by omega) ?_)
        refine (hD k _).trans (Nat.pow_le_pow_right (by omega) (le_trans ?_ (le_max_left _ _)))
        exact Finset.le_sup (f := D) (Finset.mem_univ k)
      · exact (hw' k).trans_le (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem subst {κ : Type} {S : (κ → ℕ) → Prop} (g : κ → (ι → ℕ) → ℕ) (hg : ∀ k, IsN (g k))
    (h : Sh 𝔽 S (fun a k => g k (val a))) : Sh 𝔽 (fun v => S (fun k => g k v)) val := by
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
  · intro x
    obtain ⟨w, h0, hw⟩ := hc x
    refine ⟨w, ?_, hw⟩
    show F (fun o => G o (env (𝔽.V x) (val x) w)) = 0
    rw [hG]; exact h0

theorem true_ : Sh 𝔽 (fun _ : ι → ℕ => True) val :=
  of Short.true_ (fun N => N) PB.id (fun _ => le_rfl) (fun _ => trivial)

theorem all {J : Type} [Finite J] {S : J → (ι → ℕ) → Prop} (h : ∀ j, Sh 𝔽 (S j) val) :
    Sh 𝔽 (fun v => ∀ j, S j v) val := by
  classical
  have := Fintype.ofFinite J
  have key : ∀ s : Finset J, Sh 𝔽 (fun v => ∀ j ∈ s, S j v) val := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact true_.mono (fun _ _ => by simp)
    | insert a s _ ih => exact ((h a).and ih).mono (fun v hv => by simpa using hv)
  exact (key Finset.univ).mono (fun v hv j => hv j (Finset.mem_univ j))

variable {f g m e y : (ι → ℕ) → ℕ}

theorem eq (hf : IsN f) (hg : IsN g) (h : ∀ a, f (val a) = g (val a)) :
    Sh 𝔽 (fun v => f v = g v) val :=
  of (Short.eq hf hg) (fun N => N) PB.id (fun _ => le_rfl) h

theorem le (hf : IsN f) (hg : IsN g) (h : ∀ a, f (val a) ≤ g (val a))
    (h1 : Ex 𝔽 (fun a => g (val a))) : Sh 𝔽 (fun v => f v ≤ g v) val := by
  obtain ⟨p, hp, hq⟩ := h1
  refine of (Short.le hf hg) (fun N => N + p N) (PB.id.add hp) (fun _ => by omega) fun a =>
    ⟨h a, (hq a).trans_le (two_pow_le (by omega))⟩

theorem lt (hf : IsN f) (hg : IsN g) (h : ∀ a, f (val a) < g (val a))
    (h1 : Ex 𝔽 (fun a => g (val a))) : Sh 𝔽 (fun v => f v < g v) val :=
  le (hf.add (IsN.const 1)) hg h h1

theorem modEq (hf : IsN f) (hg : IsN g) (hm : IsN m) (h : ∀ a, f (val a) ≡ g (val a) [MOD m (val a)])
    (h1 : Ex 𝔽 (fun a => f (val a))) (h2 : Ex 𝔽 (fun a => g (val a))) :
    Sh 𝔽 (fun v => f v ≡ g v [MOD m v]) val := by
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨q, hq, h2⟩ := h2
  refine of (Short.modEq hf hg hm) (fun N => N + (p N + q N)) (PB.id.add (hp.add hq))
    (fun _ => by omega) fun a =>
    ⟨h a, (h1 a).trans_le (two_pow_le (by omega)), (h2 a).trans_le (two_pow_le (by omega))⟩

theorem coprime (hf : IsN f) (hg : IsN g) (h : ∀ a, Nat.Coprime (f (val a)) (g (val a)))
    (h0 : ∀ a, 0 < f (val a)) (h0' : ∀ a, 0 < g (val a))
    (h1 : Ex 𝔽 (fun a => f (val a))) (h2 : Ex 𝔽 (fun a => g (val a))) :
    Sh 𝔽 (fun v => Nat.Coprime (f v) (g v)) val := by
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨q, hq, h2⟩ := h2
  refine of (Short.coprime hf hg) (fun N => N + (p N + q N)) (PB.id.add (hp.add hq))
    (fun _ => by omega) fun a => ⟨h a, h0 a, h0' a,
      (h1 a).trans_le (two_pow_le (by omega)), (h2 a).trans_le (two_pow_le (by omega))⟩

theorem pow (hg : IsN g) (he : IsN e) (hy : IsN y) (h0 : ∀ a, 0 < g (val a))
    (h : ∀ a, y (val a) = g (val a) ^ e (val a))
    (h1 : Ex 𝔽 (fun a => g (val a))) (h2 : Po 𝔽 (fun a => e (val a))) :
    Sh 𝔽 (fun v => y v = g v ^ e v) val := by
  obtain ⟨p, hp, h1⟩ := h1
  obtain ⟨q, hq, h2⟩ := h2
  refine (of (Short.pow hg he hy) (fun N => N + (p N + q N)) (PB.id.add (hp.add hq))
    (fun _ => by omega) fun a => ⟨⟨h0 a, h a⟩, (h2 a).trans (by omega),
      (h1 a).trans_le (two_pow_le (by omega))⟩).mono fun v hv => hv.2

theorem pos (hf : IsN f) (h : ∀ a, 0 < f (val a)) (h1 : Ex 𝔽 (fun a => f (val a))) :
    Sh 𝔽 (fun v => 0 < f v) val := lt (IsN.const 0) hf h h1

end Sh

end ShortNPD
