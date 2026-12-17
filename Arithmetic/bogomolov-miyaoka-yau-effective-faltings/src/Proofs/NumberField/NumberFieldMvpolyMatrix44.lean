import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.MvPolynomial.MvpolyAlgHomLogLe
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

open MvPolynomial NumberField Module Height

namespace aux_sym_5167.AuxNs5216.AuxNs6741

private noncomputable def mvpolyMatrixDef_7 (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  Matrix.vandermonde fun k => X (Sum.inl k)

private noncomputable def mvpolyDetDef_3 (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  (mvpolyMatrixDef_7 n).det

private noncomputable def mvpolyDetDef_5 (n : ℕ) (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  ((mvpolyMatrixDef_7 n).updateCol j fun k => X (Sum.inr k)).det

private theorem det_eq_of_matrix_lem_35 {R : Type*} [CommRing R] {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (γ s : Fin n → R) (h : V.mulVec γ = s) (j : Fin n) : (V.updateCol j s).det = V.det * γ j := by
  have hadj : V.adjugate.mulVec s = V.det • γ := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key := congrFun (Matrix.cramer_eq_adjugate_mulVec V s) j
  rw [Matrix.cramer_apply, hadj] at key
  simpa using key

private theorem matrix_det_eq_lem_8 {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) :
    aeval (Sum.elim r s) (mvpolyDetDef_3 n) = (Matrix.vandermonde r).det := by
  rw [mvpolyDetDef_3, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  simp [mvpolyMatrixDef_7, Matrix.vandermonde_apply]

private theorem matrix_det_eq_lem_63 {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) (j : Fin n) :
    aeval (Sum.elim r s) (mvpolyDetDef_5 n j) = ((Matrix.vandermonde r).updateCol j s).det := by
  rw [mvpolyDetDef_5, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [mvpolyMatrixDef_7, hk, Matrix.vandermonde_apply]

theorem sum_le_lem_374 (n : ℕ) : ∃ A B : ℝ, 0 ≤ B ∧
    ∀ (E : Type) [Field E] [CharZero E] [AdmissibleAbsValues E] (r s γ : Fin n → E), Function.Injective r →
      (∀ k, s k = ∑ j, γ j * r k ^ (j : ℕ)) →
        ∀ j, logHeight₁ (γ j) ≤ totalWeight E * A + B * ∑ k, (logHeight₁ (r k) + logHeight₁ (s k)) := by
  classical
  obtain ⟨aux_sym_3344, aux_sym_9728, h_step_10826, hD⟩ := AuxNs5358.mvpoly_aeval_le_lem_37 (mvpolyDetDef_3 n)
  choose h_step_17031 EN h_step_29946 hN using fun j : Fin n => AuxNs5358.mvpoly_aeval_le_lem_37 (mvpolyDetDef_5 n j)
  refine ⟨aux_sym_3344 + ∑ j, |h_step_17031 j|, aux_sym_9728 + ∑ j, EN j, add_nonneg h_step_10826 (Finset.sum_nonneg fun j _ => h_step_29946 j), ?_⟩
  intro E _ _ _ r s γ hr hs j
  set S := ∑ k, (logHeight₁ (r k) + logHeight₁ (s k))
  have hsum : ∑ i, logHeight₁ (Sum.elim r s i) = S := by
    simp [S, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hmul : (Matrix.vandermonde r).mulVec γ = s := by
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hs k, mul_comm]
  have aux_sym_6395 : (Matrix.vandermonde r).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hγ : γ j = aeval (Sum.elim r s) (mvpolyDetDef_5 n j) * (aeval (Sum.elim r s) (mvpolyDetDef_3 n))⁻¹ := by
    rw [matrix_det_eq_lem_63, matrix_det_eq_lem_8, det_eq_of_matrix_lem_35 _ γ s hmul j]
    field_simp
  have h1 : h_step_17031 j ≤ ∑ i, |h_step_17031 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (h_step_17031 i)) (Finset.mem_univ j))
  have h2 : EN j ≤ ∑ i, EN i := Finset.single_le_sum (fun i _ => h_step_29946 i) (Finset.mem_univ j)
  have h_step_50472 : (0 : ℝ) ≤ totalWeight E := Nat.cast_nonneg _
  have h_step_19525 := hN j E (Sum.elim r s)
  have h_step_17915 := hD E (Sum.elim r s)
  rw [hsum] at h_step_19525 h_step_17915
  rw [hγ]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  nlinarith [mul_le_mul_of_nonneg_left h1 h_step_50472, mul_le_mul_of_nonneg_right h2 hS]

end aux_sym_5167.AuxNs5216.AuxNs6741
