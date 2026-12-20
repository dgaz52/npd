/-
The gadget for central coefficients.
-/
module

public import ShortNPD.Family
public import ShortNPD.LogPure

@[expose] public section

namespace ShortNPD
namespace Sh

theorem cenVar {𝔽 : Fam} {val : 𝔽.A → Fin 4 → ℕ}
    (h : ∀ x, val x 3 = cen (val x 0) (val x 1) (val x 2))
    (h0 : Ex 𝔽 (fun x => val x 0)) (h1 : Ex 𝔽 (fun x => val x 1)) (h2 : Po 𝔽 (fun x => val x 2)) :
    Sh 𝔽 (fun v => v 3 = cen (v 0) (v 1) (v 2)) val := by
  let y : 𝔽.A → ℕ := fun x => ((1 + val x 0) * (1 + val x 1)) ^ val x 2
  let R : 𝔽.A → ℕ := fun x => y x + 1
  have hc : ∀ x, ∃ h l, l < R x ^ val x 2 ∧
      ((R x + val x 0) * (R x + val x 1)) ^ val x 2 = (h * R x + val x 3) * R x ^ val x 2 + l := by
    intro x
    rw [h x]
    exact cen_complete _ _ _ _ (Nat.lt_succ_self _)
  choose H l hl hH using hc
  have by_ : Ex 𝔽 y := by szb
  have bR : Ex 𝔽 R := by szb
  have bRn : Ex 𝔽 (fun x => R x ^ val x 2) := by szb
  have bH : Ex 𝔽 (fun x => ((R x + val x 0) * (R x + val x 1)) ^ val x 2) := by szb
  let W : Fin 5 → 𝔽.A → ℕ := ![y, fun x => R x ^ val x 2,
    fun x => ((R x + val x 0) * (R x + val x 1)) ^ val x 2, H, l]
  have hW : ∀ k, Ex 𝔽 (W k) := by
    intro k
    fin_cases k
    · exact by_
    · exact bRn
    · exact bH
    · refine bH.mono fun x => ?_
      show H x ≤ ((R x + val x 0) * (R x + val x 1)) ^ val x 2
      rw [hH x]
      have hR : 0 < R x := Nat.succ_pos _
      have hR2 : 0 < R x ^ val x 2 := by positivity
      calc H x ≤ H x * R x := Nat.le_mul_of_pos_right _ hR
        _ ≤ H x * R x + val x 3 := by omega
        _ ≤ (H x * R x + val x 3) * R x ^ val x 2 := Nat.le_mul_of_pos_right _ hR2
        _ ≤ _ := by omega
    · exact bRn.mono fun x => (hl x).le
  let VAL : 𝔽.A → Fin 4 ⊕ Fin 5 → ℕ := fun x => Sum.elim (val x) (fun k => W k x)
  have c1 : Sh 𝔽 (fun v => v (Sum.inr 0) = ((1 + v (Sum.inl 0)) * (1 + v (Sum.inl 1))) ^ v (Sum.inl 2))
      VAL := Sh.pow (by isn) (by isn) (by isn)
        (fun x => Nat.mul_pos (by omega) (by omega)) (fun x => rfl) (by
          show Ex 𝔽 (fun x => (1 + val x 0) * (1 + val x 1)); szb) h2
  have c2 : Sh 𝔽 (fun v => v (Sum.inr 1) = (v (Sum.inr 0) + 1) ^ v (Sum.inl 2)) VAL :=
    Sh.pow (by isn) (by isn) (by isn) (fun x => Nat.succ_pos _) (fun x => rfl) bR h2
  have c3 : Sh 𝔽 (fun v => v (Sum.inr 2) = ((v (Sum.inr 0) + 1 + v (Sum.inl 0)) *
      (v (Sum.inr 0) + 1 + v (Sum.inl 1))) ^ v (Sum.inl 2)) VAL :=
    Sh.pow (by isn) (by isn) (by isn) (fun x => Nat.mul_pos (by omega) (by omega)) (fun x => rfl)
      (by show Ex 𝔽 (fun x => (R x + val x 0) * (R x + val x 1)); szb) h2
  have c4 : Sh 𝔽 (fun v => v (Sum.inl 3) < v (Sum.inr 0) + 1) VAL :=
    Sh.lt (by isn) (by isn) (fun x => by
      show val x 3 < y x + 1
      rw [h x]; exact Nat.lt_succ_of_le (cen_le _ _ _)) bR
  have c5 : Sh 𝔽 (fun v => v (Sum.inr 4) < v (Sum.inr 1)) VAL :=
    Sh.lt (by isn) (by isn) hl bRn
  have c6 : Sh 𝔽 (fun v => v (Sum.inr 2) = (v (Sum.inr 3) * (v (Sum.inr 0) + 1) + v (Sum.inl 3)) *
      v (Sum.inr 1) + v (Sum.inr 4)) VAL := Sh.eq (by isn) (by isn) hH
  refine (Sh.ex W hW (c1.and (c2.and (c3.and (c4.and (c5.and c6)))))).mono ?_
  rintro v ⟨w, e1, e2, e3, e4, e5, e6⟩
  simp only [Sum.elim_inl, Sum.elim_inr] at e1 e2 e3 e4 e5 e6
  rw [e3, e2] at e6
  rw [e2] at e5
  exact cen_sound (by rw [e1]; exact Nat.lt_succ_self _) e4 e5 e6

theorem cen {𝔽 : Fam} {ι : Type} {val : 𝔽.A → ι → ℕ} {a c n p : (ι → ℕ) → ℕ} (ha : IsN a)
    (hc : IsN c) (hn : IsN n) (hp : IsN p)
    (h : ∀ x, p (val x) = ShortNPD.cen (a (val x)) (c (val x)) (n (val x)))
    (h0 : Ex 𝔽 (fun x => a (val x))) (h1 : Ex 𝔽 (fun x => c (val x)))
    (h2 : Po 𝔽 (fun x => n (val x))) :
    Sh 𝔽 (fun v => p v = ShortNPD.cen (a v) (c v) (n v)) val :=
  Sh.subst ![a, c, n, p] (by intro k; fin_cases k <;> assumption) (cenVar h h0 h1 h2)

end Sh
end ShortNPD
