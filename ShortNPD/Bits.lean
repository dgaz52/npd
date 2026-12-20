/-
Bitwise inclusion and disjointness of natural numbers.
-/
module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

namespace ShortNPD

/-- Every bit of `a` is a bit of `b`. -/
def Sub (a b : ℕ) : Prop := ∀ j, a.testBit j = true → b.testBit j = true

/-- No common bit. -/
def Disj (a b : ℕ) : Prop := ∀ j, a.testBit j = true → b.testBit j = true → False

theorem Disj.symm {a b : ℕ} (h : Disj a b) : Disj b a := fun j h1 h2 => h j h2 h1

theorem testBit_zero' (a : ℕ) : a.testBit 0 = true ↔ a % 2 = 1 := by
  simp [Nat.testBit_zero]

theorem testBit_add (j : ℕ) : ∀ {u v : ℕ}, Disj u v →
    ((u + v).testBit j = true ↔ u.testBit j = true ∨ v.testBit j = true) := by
  induction j with
  | zero =>
    intro u v h
    have h0 : ¬ (u % 2 = 1 ∧ v % 2 = 1) := fun hh =>
      h 0 ((testBit_zero' u).mpr hh.1) ((testBit_zero' v).mpr hh.2)
    simp only [testBit_zero']
    omega
  | succ j ih =>
    intro u v h
    have h0 : ¬ (u % 2 = 1 ∧ v % 2 = 1) := fun hh =>
      h 0 ((testBit_zero' u).mpr hh.1) ((testBit_zero' v).mpr hh.2)
    have e : (u + v) / 2 = u / 2 + v / 2 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, e]
    apply ih
    intro k h1 h2
    rw [← Nat.testBit_succ] at h1 h2
    exact h _ h1 h2

theorem disj_of_sub : ∀ {u v : ℕ}, Sub u (u + v) → Disj u v := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro v h
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · intro j h1; simp at h1
    have h0 := h 0
    simp only [testBit_zero'] at h0
    have e : (u + v) / 2 = u / 2 + v / 2 := by omega
    have h' : Disj (u / 2) (v / 2) := by
      apply ih (u / 2) (by omega)
      intro j hj
      rw [← Nat.testBit_succ] at hj
      have := h _ hj
      rw [Nat.testBit_succ, e] at this
      exact this
    intro j h1 h2
    rcases j with _ | j
    · simp only [testBit_zero'] at h1 h2; omega
    · rw [Nat.testBit_succ] at h1 h2
      exact h' j h1 h2

theorem sub_of_disj {u v : ℕ} (h : Disj u v) : Sub u (u + v) := fun j hj =>
  (testBit_add j h).mpr (Or.inl hj)

theorem Sub.mod {a b : ℕ} (h : Sub a b) (P : ℕ) : Sub (a % 2 ^ P) (b % 2 ^ P) := by
  intro j hj
  rw [Nat.testBit_mod_two_pow] at hj ⊢
  simp only [Bool.and_eq_true] at hj ⊢
  exact ⟨hj.1, h j hj.2⟩

theorem Sub.div {a b : ℕ} (h : Sub a b) (P : ℕ) : Sub (a / 2 ^ P) (b / 2 ^ P) := by
  intro j hj
  rw [Nat.testBit_div_two_pow] at hj ⊢
  exact h _ hj

theorem Disj.mod {a b : ℕ} (h : Disj a b) (P : ℕ) : Disj (a % 2 ^ P) (b % 2 ^ P) := by
  intro j h1 h2
  rw [Nat.testBit_mod_two_pow] at h1 h2
  simp only [Bool.and_eq_true] at h1 h2
  exact h j h1.2 h2.2

theorem Disj.div {a b : ℕ} (h : Disj a b) (P : ℕ) : Disj (a / 2 ^ P) (b / 2 ^ P) := by
  intro j h1 h2
  rw [Nat.testBit_div_two_pow] at h1 h2
  exact h _ h1 h2

theorem testBit_row {t P : ℕ} (ht : t < 2 ^ P) (T j : ℕ) : (t + 2 ^ P * T).testBit j = true ↔
    (j < P ∧ t.testBit j = true) ∨ (P ≤ j ∧ T.testBit (j - P) = true) := by
  rcases lt_or_ge j P with hj | hj
  · have h1 : ((t + 2 ^ P * T) % 2 ^ P).testBit j = (t + 2 ^ P * T).testBit j := by
      rw [Nat.testBit_mod_two_pow]; simp [hj]
    rw [← h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    constructor
    · intro h; exact Or.inl ⟨hj, h⟩
    · rintro (h | h)
      · exact h.2
      · omega
  · have h1 : ((t + 2 ^ P * T) / 2 ^ P).testBit (j - P) = (t + 2 ^ P * T).testBit j := by
      rw [Nat.testBit_div_two_pow]
      congr 1; omega
    rw [← h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ht, zero_add]
    constructor
    · intro h; exact Or.inr ⟨hj, h⟩
    · rintro (h | h)
      · omega
      · exact h.2

theorem Sub.row {t y P T Y : ℕ} (ht : t < 2 ^ P) (hy : y < 2 ^ P) (h1 : Sub t y) (h2 : Sub T Y) :
    Sub (t + 2 ^ P * T) (y + 2 ^ P * Y) := by
  intro j hj
  rw [testBit_row ht] at hj
  rw [testBit_row hy]
  rcases hj with h | h
  · exact Or.inl ⟨h.1, h1 _ h.2⟩
  · exact Or.inr ⟨h.1, h2 _ h.2⟩

theorem Disj.row {t y P T Y : ℕ} (ht : t < 2 ^ P) (hy : y < 2 ^ P) (h1 : Disj t y) (h2 : Disj T Y) :
    Disj (t + 2 ^ P * T) (y + 2 ^ P * Y) := by
  intro j hj hj'
  rw [testBit_row ht] at hj
  rw [testBit_row hy] at hj'
  rcases hj with h | h <;> rcases hj' with h' | h'
  · exact h1 _ h.2 h'.2
  · omega
  · omega
  · exact h2 _ h.2 h'.2

theorem testBit_pow (i j : ℕ) : (2 ^ i).testBit j = true ↔ i = j := by
  rw [Nat.testBit_two_pow]; simp

theorem testBit_sum {α : Type*} (s : Finset α) (t : α → ℕ)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disj (t a) (t b)) (j : ℕ) :
    (∑ a ∈ s, t a).testBit j = true ↔ ∃ a ∈ s, (t a).testBit j = true := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih fun b hb c hc => h b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc)
    have hd : Disj (t a) (∑ b ∈ s, t b) := by
      intro k h1 h2
      obtain ⟨b, hb, hb2⟩ := (ih' k).mp h2
      exact h a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
        (by rintro rfl; exact ha hb) k h1 hb2
    rw [Finset.sum_insert ha, testBit_add j hd, ih' j]
    simp

theorem testBit_sum_pow (s : Finset ℕ) (j : ℕ) :
    (∑ i ∈ s, 2 ^ i).testBit j = true ↔ j ∈ s := by
  rw [testBit_sum]
  · simp [testBit_pow]
  · intro a _ b _ hab k h1 h2
    rw [testBit_pow] at h1 h2
    omega

theorem eq_sum_pow (a n : ℕ) (h : a < 2 ^ n) :
    a = ∑ i ∈ (Finset.range n).filter (fun i => a.testBit i = true), 2 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_sum_pow]
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hj
    refine ⟨?_, hj⟩
    by_contra hn
    have h1 : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have := Nat.testBit_lt_two_pow (h.trans_le h1)
    rw [this] at hj
    exact absurd hj (by simp)
  · exact fun hj => hj.2

/-- Disjoint numbers adding up to a power of two. -/
theorem sum_eq_pow {α : Type*} (s : Finset α) (t : α → ℕ)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disj (t a) (t b)) (i : ℕ) (hs : ∑ a ∈ s, t a = 2 ^ i) :
    ∃ a ∈ s, t a = 2 ^ i ∧ ∀ b ∈ s, b ≠ a → t b = 0 := by
  have hb := testBit_sum s t h
  rw [hs] at hb
  obtain ⟨a, ha, ha2⟩ := (hb i).mp ((testBit_pow i i).mpr rfl)
  have hbit : ∀ c ∈ s, ∀ j, (t c).testBit j = true → j = i := by
    intro c hc j hj
    exact ((testBit_pow i j).mp ((hb j).mpr ⟨c, hc, hj⟩)).symm
  refine ⟨a, ha, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro j
    rw [Bool.eq_iff_iff, testBit_pow]
    constructor
    · exact fun hj => (hbit a ha j hj).symm
    · rintro rfl; exact ha2
  · intro b hbs hne
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_contra hj
    have hj' : (t b).testBit j = true := by simpa using hj
    have := hbit b hbs j hj'
    subst this
    exact h b hbs a ha hne j hj' ha2

theorem sum_lt_pow {α : Type*} (s : Finset α) (t : α → ℕ) (P : ℕ)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disj (t a) (t b)) (ht : ∀ a ∈ s, t a < 2 ^ P) :
    ∑ a ∈ s, t a < 2 ^ P := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_contra hb
  have hb' : (∑ a ∈ s, t a).testBit j = true := by simpa using hb
  obtain ⟨a, ha, h1⟩ := (testBit_sum s t h j).mp hb'
  have h2 : 2 ^ P ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
  rw [Nat.testBit_lt_two_pow ((ht a ha).trans_le h2)] at h1
  exact absurd h1 (by simp)

/-! ### Sums of powers of two -/

/-- Number of ones. -/
def pc (N : ℕ) : ℕ := if h : N = 0 then 0 else N % 2 + pc (N / 2)
decreasing_by omega

theorem pc_eq (N : ℕ) : pc N = N % 2 + pc (N / 2) := by
  rw [pc]
  split
  · subst ‹N = 0›; simp [pc]
  · rfl

theorem pc_succ (N : ℕ) : pc (N + 1) ≤ pc N + 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rw [pc_eq (N + 1), pc_eq N]
    rcases Nat.mod_two_eq_zero_or_one N with h | h
    · have : (N + 1) / 2 = N / 2 := by omega
      rw [this]; omega
    · have : (N + 1) / 2 = N / 2 + 1 := by omega
      rw [this]
      have := ih (N / 2) (by omega)
      omega

theorem pc_add_pow (j : ℕ) : ∀ N, pc (N + 2 ^ j) ≤ pc N + 1 := by
  induction j with
  | zero => exact pc_succ
  | succ j ih =>
    intro N
    rw [pc_eq (N + 2 ^ (j + 1)), pc_eq N]
    have h1 : (N + 2 ^ (j + 1)) / 2 = N / 2 + 2 ^ j := by rw [pow_succ]; omega
    have h2 : (N + 2 ^ (j + 1)) % 2 = N % 2 := by rw [pow_succ]; omega
    rw [h1, h2]
    have := ih (N / 2)
    omega

theorem pc_ones (n : ℕ) : pc (2 ^ n - 1) = n := by
  induction n with
  | zero => simp [pc]
  | succ n ih =>
    rw [pc_eq]
    have hp : 0 < 2 ^ n := by positivity
    have h1 : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by rw [pow_succ]; omega
    have h2 : (2 ^ (n + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    rw [h1, h2, ih]; omega

theorem pc_sum_le {α : Type*} (s : Finset α) (f : α → ℕ) : pc (∑ a ∈ s, 2 ^ f a) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pc]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (pc_add_pow _ _).trans (by omega)

theorem inj_of_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) (n : ℕ) (hn : s.card = n)
    (h : ∑ a ∈ s, 2 ^ f a = 2 ^ n - 1) : Set.InjOn f s := by
  intro a ha b hb hab
  by_contra hne
  have hb' : b ∈ s := hb
  have ha' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hne, ha⟩
  have e : ∑ c ∈ s.erase b, 2 ^ (Function.update f a (f a + 1)) c = 2 ^ n - 1 := by
    rw [← h, ← Finset.add_sum_erase s _ hb', ← Finset.add_sum_erase _ _ ha',
      ← Finset.add_sum_erase _ (fun c => 2 ^ f c) ha']
    have e1 : ∑ c ∈ (s.erase b).erase a, 2 ^ (Function.update f a (f a + 1)) c =
        ∑ c ∈ (s.erase b).erase a, 2 ^ f c := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [e1, Function.update_self, pow_succ, ← hab]
    ring
  have h1 := pc_sum_le (s.erase b) (Function.update f a (f a + 1))
  rw [e, pc_ones, Finset.card_erase_of_mem hb', hn] at h1
  have : 0 < s.card := Finset.card_pos.mpr ⟨b, hb'⟩
  omega

end ShortNPD
