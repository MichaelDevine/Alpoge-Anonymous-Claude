module
public import Foundations.WittJets.WittJetPolynomialsWittSubspaceEq

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace PolynomialRingsNs304

theorem mvpoly_poly_eq_zero_lem_282 (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((mvpoly_poly_iff_lem_134 0 _).1 (by simpa using (PolynomialRingsNs1934.C (w := w) 0 (1 : k))))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1194 (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, mvpoly_poly_eq_zero_lem_282]
  | succ n ih => rw [pow_succ, polynomial_rings_eq_of_mvpoly_poly_lem_196 (pow_ne_zero _ hF) hF, ih]; ring

theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases core_arithmetic_eq_lem_7230 : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → 2 * a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [mvpoly_poly_eq_zero_lem_282]; omega, core_arithmetic_eq_lem_7230⟩
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := core_arithmetic_eq_lem_7230
  have polynomial_rings_lt_lem_106 : a ≠ 0 := by omega
  have h_ne_zero_hyp_1330 : F ^ a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt : DvdNotUnit Q P :=
    ⟨h_ne_zero_hyp_604, F ^ a, fun hu => hF.not_isUnit ((isUnit_pow_iff polynomial_rings_lt_lem_106).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', h_lt_hyp_1960, hQe, hU', IsPolyCoeffNatDegLePred6, h_prod_mem_hyp_4⟩ := ih Q hlt h_ne_zero_hyp_604
  have h_coeff_eq_hyp : U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ h_ne_zero_hyp_604)
  refine ⟨F * H', F ^ a * U', P₁, a + r', mul_ne_zero hF.ne_zero h_lt_hyp_1960, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, h_prod_mem_hyp_4⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [polynomial_rings_eq_of_mvpoly_poly_lem_196 hF.ne_zero h_lt_hyp_1960, polynomial_rings_eq_of_mvpoly_poly_lem_196 h_ne_zero_hyp_1330 h_coeff_eq_hyp, polynomial_rings_eq_of_mvpoly_poly_lem_1194 w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith

end PolynomialRingsNs304

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : PolynomialRingsNs1934 w N P) (hs : 0 < s)
    (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ PolynomialRingsNs1934 w (2 * M) H ∧ P = U * P₁ ∧
      U ∣ H ^ r ∧ ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, IsPolyCoeffNatDegLePred6, h_prod_mem_hyp_4⟩ := PolynomialRingsNs304.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, h_prod_mem_hyp_4⟩
  have h_le_hyp_6554 : U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1 : P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [mvpoly_poly_iff_lem_134] at hN ⊢
  rw [hPe, polynomial_rings_eq_of_mvpoly_poly_lem_196 h_le_hyp_6554 hP1] at hN
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs

end WittJetPolynomials
