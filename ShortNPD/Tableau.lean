/-
Runs of a Turing machine as bitwise inclusions and linear equations between numbers.
-/
module

public import ShortNPD.Machine
public import ShortNPD.Bits
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

namespace ShortNPD
open Finset

attribute [instance] NTM.finQ NTM.finΓ NTM.finΔ

section word
variable {Γ : Type} [DecidableEq Γ]

/-- The positions in `[1, p)` of the symbol `γ`. -/
def word (p : ℕ) (τ : ℕ → Γ) (γ : Γ) : ℕ := ∑ j ∈ Ico 1 p, if τ j = γ then 2 ^ j else 0

theorem word_eq (p : ℕ) (τ : ℕ → Γ) (γ : Γ) :
    word p τ γ = ∑ j ∈ (Ico 1 p).filter (fun j => τ j = γ), 2 ^ j := (sum_filter _ _).symm

theorem word_testBit (p : ℕ) (τ : ℕ → Γ) (γ : Γ) (j : ℕ) :
    (word p τ γ).testBit j = true ↔ (1 ≤ j ∧ j < p) ∧ τ j = γ := by
  rw [word_eq, testBit_sum_pow, mem_filter, mem_Ico]

theorem word_lt (p : ℕ) (τ : ℕ → Γ) (γ : Γ) : word p τ γ < 2 ^ (p + 1) := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_contra h
  have h' : (word p τ γ).testBit j = true := by simpa using h
  rw [word_testBit] at h'
  omega

theorem word_even (p : ℕ) (τ : ℕ → Γ) (γ : Γ) : (word p τ γ).testBit 0 = false := by
  by_contra h
  have h' : (word p τ γ).testBit 0 = true := by simpa using h
  rw [word_testBit] at h'
  omega

theorem word_update {p h : ℕ} (τ τ' : ℕ → Γ) (s : Γ) (h1 : 1 ≤ h) (h2 : h < p)
    (hτ : ∀ j, τ' j = if j = h then s else τ j) (γ : Γ) :
    word p τ' γ + (if τ h = γ then 2 ^ h else 0) = word p τ γ + (if s = γ then 2 ^ h else 0) := by
  have hm : h ∈ Ico 1 p := mem_Ico.mpr ⟨h1, h2⟩
  unfold word
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ (fun j => if τ j = γ then 2 ^ j else 0) hm]
  have e1 : ∑ j ∈ (Ico 1 p).erase h, (if τ' j = γ then 2 ^ j else 0) =
      ∑ j ∈ (Ico 1 p).erase h, (if τ j = γ then 2 ^ j else 0) := by
    apply sum_congr rfl
    intro j hj
    rw [hτ, if_neg (ne_of_mem_erase hj)]
  have e2 : τ' h = s := by rw [hτ, if_pos rfl]
  rw [e1, e2]
  ring

end word

section sys
variable (M : NTM) [Fintype M.Δ] [DecidableEq M.Q] [DecidableEq M.Γ] [DecidableEq M.Δ]

/-- The equations of a run of `R` steps in columns `1, ..., p - 1`. -/
structure Sys (p R : ℕ) (I : M.Q → ℕ) (X : M.Γ → ℕ) (T : M.Δ → ℕ) (Y Z : M.Γ → ℕ) (f : ℕ) : Prop where
  head : ∀ q, (∑ δ, if M.src δ = q then T δ else 0) +
      (if M.acc = q then (2 ^ (p + 1)) ^ R * f else 0) =
    I q + ∑ δ, if M.dst δ = q then 2 ^ p * 2 ^ (M.mv δ : ℕ) * T δ else 0
  tape : ∀ γ, Y γ + (2 ^ (p + 1)) ^ R * Z γ + 2 ^ (p + 1) * (∑ δ, if M.rd δ = γ then T δ else 0) =
    X γ + 2 ^ (p + 1) * (Y γ + ∑ δ, if M.wr δ = γ then T δ else 0)
  lt : ∀ γ, Y γ < (2 ^ (p + 1)) ^ R
  sub : ∀ δ, Sub (T δ) (Y (M.rd δ))
  disj : ∀ δ δ', δ ≠ δ' → Disj (T δ) (T δ')

/-- The columns of the tape. -/
def col (o : ℤ) (c : M.Cfg) (j : ℕ) : M.Γ := c.tape ((j : ℤ) - o)

variable {M}

theorem split_sum {α : Type} [DecidableEq α] (a : M.Δ → α) (δ0 : M.Δ) (h B : ℕ) (w T' : M.Δ → ℕ)
    (q : α) :
    (∑ δ, if a δ = q then w δ * ((if δ = δ0 then 2 ^ h else 0) + B * T' δ) else 0) =
      (if a δ0 = q then w δ0 * 2 ^ h else 0) + B * ∑ δ, if a δ = q then w δ * T' δ else 0 := by
  have h1 : ∀ δ, (if a δ = q then w δ * ((if δ = δ0 then 2 ^ h else 0) + B * T' δ) else 0) =
      (if δ = δ0 then (if a δ0 = q then w δ0 * 2 ^ h else 0) else 0) +
        B * (if a δ = q then w δ * T' δ else 0) := by
    intro δ
    by_cases hd : δ = δ0
    · subst hd
      by_cases hq : a δ = q
      · simp [hq]; ring
      · simp [hq]
    · by_cases hq : a δ = q
      · simp [hq, hd]; ring
      · simp [hq, hd]
  rw [sum_congr rfl fun δ _ => h1 δ, sum_add_distrib, ← mul_sum]
  congr 1
  rw [sum_ite_eq']
  simp

theorem split_sum' {α : Type} [DecidableEq α] (a : M.Δ → α) (δ0 : M.Δ) (h B : ℕ) (T' : M.Δ → ℕ)
    (q : α) :
    (∑ δ, if a δ = q then ((if δ = δ0 then 2 ^ h else 0) + B * T' δ) else 0) =
      (if a δ0 = q then 2 ^ h else 0) + B * ∑ δ, if a δ = q then T' δ else 0 := by
  have := split_sum (M := M) a δ0 h B (fun _ => 1) T' q
  simpa using this

theorem head_iff {p R h h1 : ℕ} {δ0 : M.Δ} (hh : h1 + 1 = h + (M.mv δ0 : ℕ)) (T T' : M.Δ → ℕ) (f : ℕ)
    (hT : ∀ δ, T δ = (if δ = δ0 then 2 ^ h else 0) + 2 ^ (p + 1) * T' δ) (q : M.Q) :
    ((∑ δ, if M.src δ = q then T δ else 0) +
      (if M.acc = q then (2 ^ (p + 1)) ^ (R + 1) * f else 0) =
    (if M.src δ0 = q then 2 ^ h else 0) +
      ∑ δ, if M.dst δ = q then 2 ^ p * 2 ^ (M.mv δ : ℕ) * T δ else 0) ↔
    ((∑ δ, if M.src δ = q then T' δ else 0) +
      (if M.acc = q then (2 ^ (p + 1)) ^ R * f else 0) =
    (if M.dst δ0 = q then 2 ^ h1 else 0) +
      ∑ δ, if M.dst δ = q then 2 ^ p * 2 ^ (M.mv δ : ℕ) * T' δ else 0) := by
  simp only [hT]
  rw [split_sum', split_sum (M := M) M.dst δ0 h (2 ^ (p + 1)) (fun δ => 2 ^ p * 2 ^ (M.mv δ : ℕ))]
  set B := 2 ^ (p + 1) with hB
  have hB0 : 0 < B := by positivity
  have e1 : 2 ^ p * 2 ^ (M.mv δ0 : ℕ) * 2 ^ h = B * 2 ^ h1 := by
    rw [hB, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have e2 : (if M.dst δ0 = q then 2 ^ p * 2 ^ (M.mv δ0 : ℕ) * 2 ^ h else 0) =
      B * (if M.dst δ0 = q then 2 ^ h1 else 0) := by
    split
    · exact e1
    · simp
  have e3 : (if M.acc = q then B ^ (R + 1) * f else 0) = B * (if M.acc = q then B ^ R * f else 0) := by
    split
    · ring
    · simp
  rw [e2, e3]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left hB0
    rw [mul_add, mul_add]
    omega
  · intro h
    have := congrArg (B * ·) h
    simp only [mul_add] at this
    omega

theorem tape_iff {p R h : ℕ} {δ0 : M.Δ} (T T' : M.Δ → ℕ) (x x1 y y' z : ℕ)
    (hT : ∀ δ, T δ = (if δ = δ0 then 2 ^ h else 0) + 2 ^ (p + 1) * T' δ) (γ : M.Γ)
    (hy : y = x + 2 ^ (p + 1) * y')
    (hx : x1 + (if M.rd δ0 = γ then 2 ^ h else 0) = x + (if M.wr δ0 = γ then 2 ^ h else 0)) :
    (y + (2 ^ (p + 1)) ^ (R + 1) * z + 2 ^ (p + 1) * (∑ δ, if M.rd δ = γ then T δ else 0) =
      x + 2 ^ (p + 1) * (y + ∑ δ, if M.wr δ = γ then T δ else 0)) ↔
    (y' + (2 ^ (p + 1)) ^ R * z + 2 ^ (p + 1) * (∑ δ, if M.rd δ = γ then T' δ else 0) =
      x1 + 2 ^ (p + 1) * (y' + ∑ δ, if M.wr δ = γ then T' δ else 0)) := by
  simp only [hT]
  rw [split_sum', split_sum']
  set B := 2 ^ (p + 1) with hB
  have hB0 : 0 < B := by positivity
  set s1 := ∑ δ, if M.rd δ = γ then T' δ else 0
  set s2 := ∑ δ, if M.wr δ = γ then T' δ else 0
  set a1 := if M.rd δ0 = γ then 2 ^ h else 0
  set a2 := if M.wr δ0 = γ then 2 ^ h else 0
  have e1 : y + B ^ (R + 1) * z + B * (a1 + B * s1) = x + B * (y' + B ^ R * z + (a1 + B * s1)) := by
    rw [hy]; ring
  have e2 : x + B * (y + (a2 + B * s2)) = x + B * (x + a2 + B * (y' + s2)) := by rw [hy]; ring
  rw [e1, e2, ← hx]
  constructor
  · intro h
    have := Nat.eq_of_mul_eq_mul_left hB0 (Nat.add_left_cancel h)
    omega
  · intro h
    congr 2
    omega

theorem col_app {o : ℤ} {c : M.Cfg} {h : ℕ} (hh : c.head + o = h) (δ : M.Δ) (j : ℕ) :
    col M o (c.app δ) j = if j = h then M.wr δ else col M o c j := by
  unfold col NTM.Cfg.app
  simp only
  by_cases hj : j = h
  · rw [if_pos (by omega), if_pos hj]
  · rw [if_neg (by omega), if_neg hj]

theorem sys_sound (p : ℕ) (o : ℤ) (R : ℕ) : ∀ (c : M.Cfg) (h : ℕ) (T : M.Δ → ℕ) (Y Z : M.Γ → ℕ)
    (f : ℕ), h < p + 1 → c.head + o = h →
    Sys M p R (fun q => if c.q = q then 2 ^ h else 0) (word p (col M o c)) T Y Z f →
    ∃ c', NTM.Reach R c c' ∧ c'.q = M.acc := by
  induction R with
  | zero =>
    intro c h T Y Z f hp hh S
    refine ⟨c, rfl, ?_⟩
    have hT : ∀ δ, T δ = 0 := by
      intro δ
      have h1 := S.lt (M.rd δ)
      have h2 : Y (M.rd δ) = 0 := by simpa using h1
      have h3 := S.sub δ
      rw [h2] at h3
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_contra hj
      have := h3 j (by simpa using hj)
      simp at this
    have h1 := S.head c.q
    simp only [hT] at h1
    by_contra hne
    have hne' : ¬ M.acc = c.q := fun e => hne e.symm
    simp [hne'] at h1
    have : 0 < 2 ^ h := by positivity
    omega
  | succ R ih =>
    intro c h T Y Z f hp hh S
    set B := 2 ^ (p + 1) with hB
    have hB0 : 0 < B := by positivity
    have hBp : B ∣ B ^ (R + 1) := dvd_pow_self B (by omega)
    set X := word p (col M o c) with hX
    -- the lowest row of the tape
    have hy : ∀ γ, Y γ % B = X γ := by
      intro γ
      have h1 := S.tape γ
      obtain ⟨b, hb⟩ := hBp
      have h2 : (Y γ + B ^ (R + 1) * Z γ + B * ∑ δ, (if M.rd δ = γ then T δ else 0)) % B = Y γ % B := by
        rw [hb, mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
      rw [← h2, h1, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (word_lt p _ γ)
    have hsub : ∀ δ, Sub (T δ % B) (X (M.rd δ)) := fun δ => by
      rw [← hy]; exact (S.sub δ).mod (p + 1)
    have heven : ∀ δ, 2 ∣ T δ := by
      intro δ
      have h1 : ¬ (T δ % B).testBit 0 = true := by
        intro h2
        have := hsub δ 0 h2
        rw [hX, word_even] at this
        exact absurd this (by simp)
      rw [testBit_zero'] at h1
      have h3 : T δ % B % 2 = T δ % 2 := Nat.mod_mod_of_dvd _ (by rw [hB, pow_succ]; exact Dvd.intro_left _ rfl)
      omega
    have hdisj : ∀ s : Finset M.Δ, ∀ δ ∈ s, ∀ δ' ∈ s, δ ≠ δ' → Disj (T δ % B) (T δ' % B) :=
      fun s δ _ δ' _ hne => (S.disj δ δ' hne).mod (p + 1)
    have hrow : ∀ q, ∑ δ ∈ univ.filter (fun δ => M.src δ = q), T δ % B =
        if c.q = q then 2 ^ h else 0 := by
      intro q
      have hI : (if c.q = q then 2 ^ h else 0) < B := by
        split
        · exact Nat.pow_lt_pow_right (by omega) hp
        · exact hB0
      have hL : ∑ δ ∈ univ.filter (fun δ => M.src δ = q), T δ % B < B :=
        sum_lt_pow _ _ (p + 1) (hdisj _) fun δ _ => Nat.mod_lt _ hB0
      have h1 := S.head q
      rw [← sum_filter] at h1
      have h2 : B ∣ ∑ δ, (if M.dst δ = q then 2 ^ p * 2 ^ (M.mv δ : ℕ) * T δ else 0) := by
        apply dvd_sum
        intro δ _
        split
        · obtain ⟨k, hk⟩ := heven δ
          rw [hk]
          exact ⟨2 ^ (M.mv δ : ℕ) * k, by rw [hB, pow_succ]; ring⟩
        · exact dvd_zero _
      have h3 : B ∣ (if M.acc = q then B ^ (R + 1) * f else 0) := by
        split
        · exact hBp.mul_right f
        · exact dvd_zero _
      obtain ⟨k2, hk2⟩ := h2
      obtain ⟨k3, hk3⟩ := h3
      rw [hk2, hk3] at h1
      have h4 : (∑ δ ∈ univ.filter (fun δ => M.src δ = q), T δ) % B = if c.q = q then 2 ^ h else 0 := by
        have := congrArg (· % B) h1
        simp only [Nat.add_mul_mod_self_left] at this
        rw [this]; exact Nat.mod_eq_of_lt hI
      rw [← h4, sum_nat_mod]
      exact (Nat.mod_eq_of_lt hL).symm
    -- the transition
    have hq := hrow c.q
    rw [if_pos rfl] at hq
    obtain ⟨δ0, hδ0, ht0, hother⟩ := sum_eq_pow _ _ (hdisj _) h hq
    have hsrc : M.src δ0 = c.q := (mem_filter.mp hδ0).2
    have ht : ∀ δ, T δ % B = if δ = δ0 then 2 ^ h else 0 := by
      intro δ
      by_cases hd : δ = δ0
      · rw [if_pos hd, hd, ht0]
      · rw [if_neg hd]
        by_cases hs : M.src δ = c.q
        · exact hother δ (mem_filter.mpr ⟨mem_univ _, hs⟩) hd
        · have h1 := hrow (M.src δ)
          rw [if_neg (fun e => hs e.symm)] at h1
          exact (sum_eq_zero_iff.mp h1) δ (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have hread := hsub δ0 h (by rw [ht0]; exact (testBit_pow h h).mpr rfl)
    rw [hX, word_testBit] at hread
    obtain ⟨⟨hh1, hh2⟩, hrd⟩ := hread
    have hrd' : c.tape c.head = M.rd δ0 := by
      rw [← hrd]; unfold col; congr 1; omega
    -- the next configuration
    obtain ⟨h1, hh3⟩ : ∃ h1, h1 + 1 = h + (M.mv δ0 : ℕ) := ⟨h + (M.mv δ0 : ℕ) - 1, by omega⟩
    have hmv : (M.mv δ0 : ℕ) < 3 := (M.mv δ0).2
    have hTd : ∀ δ, T δ = (if δ = δ0 then 2 ^ h else 0) + 2 ^ (p + 1) * (T δ / B) := by
      intro δ
      rw [← ht δ]; exact (Nat.mod_add_div (T δ) B).symm
    have hYd : ∀ γ, Y γ = X γ + 2 ^ (p + 1) * (Y γ / B) := by
      intro γ
      rw [← hy γ]; exact (Nat.mod_add_div (Y γ) B).symm
    have hcolh : col M o c h = M.rd δ0 := hrd
    obtain ⟨c', hc', hacc⟩ := ih (c.app δ0) h1 (fun δ => T δ / B) (fun γ => Y γ / B) Z f (by omega)
      (by unfold NTM.Cfg.app; simp only; omega) {
        head := fun q => by
          have e := (head_iff (p := p) (R := R) hh3 T (fun δ => T δ / B) f hTd q).mp (by
            rw [hsrc]; exact S.head q)
          exact e
        tape := fun γ => by
          have hw := word_update (p := p) (col M o c) (col M o (c.app δ0)) (M.wr δ0) hh1 hh2
            (col_app hh δ0) γ
          rw [hcolh] at hw
          exact (tape_iff (p := p) (R := R) T (fun δ => T δ / B) (X γ) _ (Y γ) (Y γ / B) (Z γ) hTd γ
            (hYd γ) hw).mp (S.tape γ)
        lt := fun γ => by
          apply Nat.div_lt_of_lt_mul
          rw [← pow_succ']
          exact S.lt γ
        sub := fun δ => (S.sub δ).div (p + 1)
        disj := fun δ δ' hne => (S.disj δ δ' hne).div (p + 1) }
    exact ⟨c', ⟨c.app δ0, ⟨δ0, hsrc, hrd', rfl⟩, hc'⟩, hacc⟩

theorem sys_complete (p : ℕ) (o : ℤ) (R : ℕ) : ∀ (c c' : M.Cfg) (h : ℕ), NTM.Reach R c c' →
    c'.q = M.acc → c.head + o = h → R + 1 ≤ h → h + R + 1 ≤ p →
    ∃ (T : M.Δ → ℕ) (Y Z : M.Γ → ℕ) (f : ℕ),
    Sys M p R (fun q => if c.q = q then 2 ^ h else 0) (word p (col M o c)) T Y Z f ∧
      (∀ γ, Z γ < 2 ^ (p + 1)) ∧ f < 2 ^ (p + 1) := by
  induction R with
  | zero =>
    intro c c' h hr hacc hh h1 h2
    have hcc : c = c' := hr
    subst hcc
    refine ⟨fun _ => 0, fun _ => 0, word p (col M o c), 2 ^ h, ⟨?_, ?_, ?_, ?_, ?_⟩, word_lt p _,
      Nat.pow_lt_pow_right (by omega) (by omega)⟩
    · intro q; simp [hacc]
    · intro γ; simp
    · intro γ; simp
    · intro δ j hj; simp at hj
    · intro δ δ' _ j hj; simp at hj
  | succ R ih =>
    rintro c c' h ⟨d, ⟨δ0, hsrc, hrd, rfl⟩, hr⟩ hacc hh hl1 hl2
    have hmv : (M.mv δ0 : ℕ) < 3 := (M.mv δ0).2
    obtain ⟨h1, hh3⟩ : ∃ h1, h1 + 1 = h + (M.mv δ0 : ℕ) := ⟨h + (M.mv δ0 : ℕ) - 1, by omega⟩
    obtain ⟨T', Y', Z, f, S, hZ, hf⟩ := ih (c.app δ0) c' h1 hr hacc
      (by unfold NTM.Cfg.app; simp only; omega) (by omega) (by omega)
    set X := word p (col M o c) with hX
    have hcolh : col M o c h = M.rd δ0 := by
      rw [← hrd]; unfold col; congr 1; omega
    have hpow : 2 ^ h < 2 ^ (p + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hlow : ∀ δ, (if δ = δ0 then 2 ^ h else 0) < 2 ^ (p + 1) := by
      intro δ; split
      · exact hpow
      · positivity
    refine ⟨fun δ => (if δ = δ0 then 2 ^ h else 0) + 2 ^ (p + 1) * T' δ,
      fun γ => X γ + 2 ^ (p + 1) * Y' γ, Z, f, ⟨?_, ?_, ?_, ?_, ?_⟩, hZ, hf⟩
    · intro q
      have e := (head_iff (p := p) (R := R) hh3
        (fun δ => (if δ = δ0 then 2 ^ h else 0) + 2 ^ (p + 1) * T' δ) T' f (fun _ => rfl) q).mpr
        (S.head q)
      rw [hsrc] at e
      exact e
    · intro γ
      have hw := word_update (p := p) (col M o c) (col M o (c.app δ0)) (M.wr δ0) (by omega) (by omega)
        (col_app hh δ0) γ
      rw [hcolh] at hw
      exact (tape_iff (p := p) (R := R)
        (fun δ => (if δ = δ0 then 2 ^ h else 0) + 2 ^ (p + 1) * T' δ) T' (X γ) _
        (X γ + 2 ^ (p + 1) * Y' γ) (Y' γ) (Z γ) (fun _ => rfl) γ rfl hw).mpr (S.tape γ)
    · intro γ
      have h3 := S.lt γ
      have h4 := word_lt p (col M o c) γ
      rw [← hX] at h4
      show X γ + 2 ^ (p + 1) * Y' γ < _
      rw [pow_succ' (2 ^ (p + 1)) R]
      have h5 : 2 ^ (p + 1) * (Y' γ + 1) ≤ 2 ^ (p + 1) * (2 ^ (p + 1)) ^ R :=
        Nat.mul_le_mul_left _ h3
      rw [mul_add, mul_one] at h5
      omega
    · intro δ
      refine Sub.row (hlow δ) (word_lt p _ _) ?_ (S.sub δ)
      by_cases hd : δ = δ0
      · rw [if_pos hd]
        intro j hj
        rw [testBit_pow] at hj
        subst hj
        rw [word_testBit, hd]
        exact ⟨⟨by omega, by omega⟩, hcolh⟩
      · rw [if_neg hd]
        intro j hj; simp at hj
    · intro δ δ' hne
      refine Disj.row (hlow δ) (hlow δ') ?_ (S.disj δ δ' hne)
      intro j h3 h4
      by_cases hd : δ = δ0
      · rw [if_neg (fun e => hne (hd.trans e.symm))] at h4; simp at h4
      · rw [if_neg hd] at h3; simp at h3

end sys

end ShortNPD
