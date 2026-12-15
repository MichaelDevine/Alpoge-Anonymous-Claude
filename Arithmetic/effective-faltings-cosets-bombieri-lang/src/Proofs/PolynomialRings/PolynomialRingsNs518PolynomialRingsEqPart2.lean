module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsNs1416

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1208 {F : Type} [Field F] {δ : ℕ} {P f : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous δ) (hf : f.IsHomogeneous δ) (hd : f ∣ P) : ∃ a : F, P = C a * f := by
  obtain ⟨q, rfl⟩ := hd
  by_cases h0 : f * q = 0
  · exact ⟨0, by rw [h0, C_0, zero_mul]⟩
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := left_ne_zero_of_mul h0
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := right_ne_zero_of_mul h0
  have IsPolyCoeffNatDegLePred6 := totalDegree_mul_of_isDomain core_arithmetic_eq_zero_lem_46 polynomial_rings_eq_lem_1442
  rw [hP.totalDegree h0, hf.totalDegree core_arithmetic_eq_zero_lem_46] at IsPolyCoeffNatDegLePred6
  have hq : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  exact ⟨q.coeff 0, by rw [mul_comm, ← hq]⟩

theorem polynomial_rings_eq_lem_3980 : IsPolynomialRingsEqPred1588 := by
  intro hrel F _ δ f P₀ P₁ hP₀ hP₁ heq
  have hr := hrel F δ f
  obtain ⟨a₀, ha₀⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1208 hP₀ (f.homogeneous 0)
    (hr.dvd_of_dvd_mul_right ⟨P₁, by rw [heq, mul_comm]⟩)
  obtain ⟨a₁, ha₁⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_1208 hP₁ (f.homogeneous 1)
    (hr.symm.dvd_of_dvd_mul_right ⟨P₀, by rw [← heq, mul_comm]⟩)
  by_cases h₀ : f.form 0 = 0
  · exact ⟨a₁, by rw [ha₀, h₀, mul_zero, mul_zero], ha₁⟩
  by_cases h₁ : f.form 1 = 0
  · exact ⟨a₀, ha₀, by rw [ha₁, h₁, mul_zero, mul_zero]⟩
  refine ⟨a₀, ha₀, ?_⟩
  rw [ha₁]
  congr 1
  rw [ha₀, ha₁] at heq
  have h : C a₀ * (f.form 0 * f.form 1) = C a₁ * (f.form 0 * f.form 1) := by
    rw [← mul_assoc, heq]; ring
  rw [mul_left_inj' (mul_ne_zero h₀ h₁)] at h
  exact h.symm

end Arithmetic2.PolynomialRingsNs518
