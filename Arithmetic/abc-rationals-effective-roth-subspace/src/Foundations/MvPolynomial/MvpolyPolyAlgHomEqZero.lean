module
public import Foundations.MvPolynomial.MvpolyPolyAlgHomEq

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace AuxNs1002

theorem mvpoly_eq_zero_lem_70 (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((iff_of_mvpoly_lem_25 0 _).1 (by simpa using (AuxNs5760.C (w := w) 0 (1 : k))))

theorem eq_of_mvpoly_lem_257 (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, mvpoly_eq_zero_lem_70]
  | succ n ih => rw [pow_succ, eq_of_mvpoly_lem_44 (pow_ne_zero _ hF) hF, ih]; ring

theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases aux_sym_3246 : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → 2 * a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [mvpoly_eq_zero_lem_70]; omega, aux_sym_3246⟩
  push Not at aux_sym_3246
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := aux_sym_3246
  have aux_sym_4153 : a ≠ 0 := by omega
  have h_step_37085 : F ^ a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have h_step_17208 : Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt : DvdNotUnit Q P :=
    ⟨h_step_17208, F ^ a, fun hu => hF.not_isUnit ((isUnit_pow_iff aux_sym_4153).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', h_step_47210, hQe, hU', aux_sym_8921, h_step_12352⟩ := ih Q hlt h_step_17208
  have h_step_529 : U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ h_step_17208)
  refine ⟨F * H', F ^ a * U', P₁, a + r', mul_ne_zero hF.ne_zero h_step_47210, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, h_step_12352⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [eq_of_mvpoly_lem_44 hF.ne_zero h_step_47210, eq_of_mvpoly_lem_44 h_step_37085 h_step_529, eq_of_mvpoly_lem_257 w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith

end AuxNs1002

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : AuxNs5760 w N P) (hs : 0 < s)
    (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ AuxNs5760 w (2 * M) H ∧ P = U * P₁ ∧
      U ∣ H ^ r ∧ ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, aux_sym_8921, h_step_12352⟩ := AuxNs1002.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, h_step_12352⟩
  have h_step_23455 : U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1 : P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [iff_of_mvpoly_lem_25] at hN ⊢
  rw [hPe, eq_of_mvpoly_lem_44 h_step_23455 hP1] at hN
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs

end aux_sym_6310
