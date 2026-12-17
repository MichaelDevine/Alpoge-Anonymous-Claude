module
public import Proofs.NumberField.NumberFieldMvpolyMatrix53

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

private theorem eq_of_mvpoly_lem_261 {F : Type} [Field F] {δ : ℕ} {P f : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous δ) (hf : f.IsHomogeneous δ) (hd : f ∣ P) : ∃ a : F, P = C a * f := by
  obtain ⟨q, rfl⟩ := hd
  by_cases h0 : f * q = 0
  · exact ⟨0, by rw [h0, C_0, zero_mul]⟩
  have aux_sym_706 : f ≠ 0 := left_ne_zero_of_mul h0
  have aux_sym_2439 : q ≠ 0 := right_ne_zero_of_mul h0
  have aux_sym_8921 := totalDegree_mul_of_isDomain aux_sym_706 aux_sym_2439
  rw [hP.totalDegree h0, hf.totalDegree aux_sym_706] at aux_sym_8921
  have hq : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  exact ⟨q.coeff 0, by rw [mul_comm, ← hq]⟩

theorem aux_lem_17926 : auxDef_13353 := by
  intro hrel F _ δ f P₀ P₁ hP₀ hP₁ heq
  have hr := hrel F δ f
  obtain ⟨a₀, ha₀⟩ := eq_of_mvpoly_lem_261 hP₀ (f.homogeneous 0)
    (hr.dvd_of_dvd_mul_right ⟨P₁, by rw [heq, mul_comm]⟩)
  obtain ⟨a₁, ha₁⟩ := eq_of_mvpoly_lem_261 hP₁ (f.homogeneous 1)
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

end aux_sym_5167.AuxNs1607
