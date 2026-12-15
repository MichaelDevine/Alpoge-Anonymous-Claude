import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.AbelianHeights.PolynomialRingsNs1794LogHeightSum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

open MvPolynomial NumberField Module Height

namespace Arithmetic2.WittSubspaceNs904.AbelianHeightsNs566

private noncomputable def mvpolyPolyMatrixDef_34 (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  Matrix.vandermonde fun k => X (Sum.inl k)

private noncomputable def mvpolyPolyDetDef_14 (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  (mvpolyPolyMatrixDef_34 n).det

private noncomputable def mvpolyPolyMatrixDef_88 (n : ℕ) (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  ((mvpolyPolyMatrixDef_34 n).updateCol j fun k => X (Sum.inr k)).det

private theorem det_eq_of_matrix_lem_200 {R : Type*} [CommRing R] {n : ℕ} (V : Matrix (Fin n) (Fin n) R)
    (γ s : Fin n → R) (h : V.mulVec γ = s) (j : Fin n) : (V.updateCol j s).det = V.det * γ j := by
  have hadj : V.adjugate.mulVec s = V.det • γ := by
    rw [← h, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have key := congrFun (Matrix.cramer_eq_adjugate_mulVec V s) j
  rw [Matrix.cramer_apply, hadj] at key
  simpa using key

private theorem matrix_det_eq_lem_30 {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) :
    aeval (Sum.elim r s) (mvpolyPolyDetDef_14 n) = (Matrix.vandermonde r).det := by
  rw [mvpolyPolyDetDef_14, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  simp [mvpolyPolyMatrixDef_34, Matrix.vandermonde_apply]

private theorem matrix_det_eq_lem_160 {E : Type} [Field E] [CharZero E] {n : ℕ} (r s : Fin n → E) (j : Fin n) :
    aeval (Sum.elim r s) (mvpolyPolyMatrixDef_88 n j) = ((Matrix.vandermonde r).updateCol j s).det := by
  rw [mvpolyPolyMatrixDef_88, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [mvpolyPolyMatrixDef_34, hk, Matrix.vandermonde_apply]

theorem log_height_inj_sum_le_lem (n : ℕ) : ∃ A B : ℝ, 0 ≤ B ∧
    ∀ (E : Type) [Field E] [CharZero E] [AdmissibleAbsValues E] (r s γ : Fin n → E), Function.Injective r →
      (∀ k, s k = ∑ j, γ j * r k ^ (j : ℕ)) →
        ∀ j, logHeight₁ (γ j) ≤ totalWeight E * A + B * ∑ k, (logHeight₁ (r k) + logHeight₁ (s k)) := by
  classical
  obtain ⟨ComplexAnalyticNs58, CombinatoricsGraphNs948, h_le_hyp_2940, hD⟩ := PolynomialRingsNs1794.MvpolyPolyLogHeightStruct30 (mvpolyPolyDetDef_14 n)
  choose h_step_hyp_19254 EN h_le_hyp_8370 hN using fun j : Fin n => PolynomialRingsNs1794.MvpolyPolyLogHeightStruct30 (mvpolyPolyMatrixDef_88 n j)
  refine ⟨ComplexAnalyticNs58 + ∑ j, |h_step_hyp_19254 j|, CombinatoricsGraphNs948 + ∑ j, EN j, add_nonneg h_le_hyp_2940 (Finset.sum_nonneg fun j _ => h_le_hyp_8370 j), ?_⟩
  intro E _ _ _ r s γ hr hs j
  set S := ∑ k, (logHeight₁ (r k) + logHeight₁ (s k))
  have hsum : ∑ i, logHeight₁ (Sum.elim r s i) = S := by
    simp [S, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hmul : (Matrix.vandermonde r).mulVec γ = s := by
    funext k
    simp [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hs k, mul_comm]
  have diff_det_eq_of_matrix_lem_6 : (Matrix.vandermonde r).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hr
  have hγ : γ j = aeval (Sum.elim r s) (mvpolyPolyMatrixDef_88 n j) * (aeval (Sum.elim r s) (mvpolyPolyDetDef_14 n))⁻¹ := by
    rw [matrix_det_eq_lem_160, matrix_det_eq_lem_30, det_eq_of_matrix_lem_200 _ γ s hmul j]
    field_simp
  have h1 : h_step_hyp_19254 j ≤ ∑ i, |h_step_hyp_19254 i| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (h_step_hyp_19254 i)) (Finset.mem_univ j))
  have h2 : EN j ≤ ∑ i, EN i := Finset.single_le_sum (fun i _ => h_le_hyp_8370 i) (Finset.mem_univ j)
  have h_step_hyp_57022 : (0 : ℝ) ≤ totalWeight E := Nat.cast_nonneg _
  have h_eq_hyp_3440 := hN j E (Sum.elim r s)
  have h_norm_hyp_46 := hD E (Sum.elim r s)
  rw [hsum] at h_eq_hyp_3440 h_norm_hyp_46
  rw [hγ]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  nlinarith [mul_le_mul_of_nonneg_left h1 h_step_hyp_57022, mul_le_mul_of_nonneg_right h2 hS]

end Arithmetic2.WittSubspaceNs904.AbelianHeightsNs566
