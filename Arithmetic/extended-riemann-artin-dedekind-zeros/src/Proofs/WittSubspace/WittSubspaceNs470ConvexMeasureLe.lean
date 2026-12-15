module

public import Proofs.CoreArithmetic.WittSubspaceNs470Matrix772
public import Proofs.WittSubspace.CoreArithmeticNs1810WittSubspaceLe
public import Proofs.MatrixLinear.AbelianHeightsNs14MatrixCoeffLt
public import Proofs.WittSubspace.WittSubspaceNs428DetNeZero
public import Proofs.WittSubspace.WittSubspaceNs1044WittSubspaceEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial
open scoped ENNReal

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem convex_measure_le_lem_1960 {𝔟 : MatrixLinearNs1896 A.M} (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) : 0 ≤ 𝔟.artinGaloisDef_56 := by
  have h := ConvexMeasureNs826.matrix_le_lem_220 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (1 : Matrix (Fin 2) (Fin 2) ℚ) 1)
  rw [MatrixLinearNs1896.convex_measure_eq_lem_3672 𝔟 (by simp) 1] at h
  simpa using h

theorem witt_subspace_eq_lem_1342 (r : ℤ[X]) (b : ℕ) :
    matrixMatrixDef_262 ℚ (matrixCoeffDef_6 r b b) = matrixCoeffDef_6 (r.map (Int.castRingHom ℚ)) b b :=
  poly_matrix_coeff_eq_lem (Int.castRingHom ℚ) r b b

theorem padic_val_coeff_le_of_prime_lem (ℓ : Nat.Primes) {𝔟 : MatrixLinearNs1896 A.M} (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) {b : ℕ} (m : Fin k)
    {I : (A.pl ℓ).T.Sub (Fin b)} (hI : I ∈ (A.pl ℓ).T.C (Fin b)) (hIJ : I ≤ primePrimeDef_34 F ℓ 𝔟 b m)
    (p q f' : ℤ[X]) (hp : p.coeff 0 ≠ 0) {c : ℤ} (hc : c ≠ 0)
    (hqf : ∀ j < b, (q * f').coeff j = if j = 0 then c else 0) :
    (A.pl ℓ).T.rel (primePrimeDef_34 F ℓ 𝔟 b m)
        ((I ⊔ (primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 q b b)).map (matrixCoeffDef_6 p b b)) ≤
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.artinGaloisDef_56)) +
        (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.artinGaloisDef_56 - (A.pl ℓ).T.artinGaloisDef_56 I) := by
  have hg := WittSubspaceNs428.det_ne_zero_lem_174 F m
  have h_step_hyp_17242 : (A.pl ℓ).T.ConvexMeasureNs26 (primePrimeDef_34 F ℓ 𝔟 b m) := (A.prop_fld_224 ℓ _).1
  have hJC : primePrimeDef_34 F ℓ 𝔟 b m ∈ (A.pl ℓ).T.C (Fin b) := h_step_hyp_17242.1
  have hlg : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g m) b) = b * 𝔟.artinGaloisDef_56 := MatrixLinearNs1896.convex_measure_eq_lem_3672 𝔟 hg b
  have h_eq_hyp_1272 : (A.pl ℓ).T.artinGaloisDef_56 (primePrimeDef_34 F ℓ 𝔟 b m) = b * 𝔟.artinGaloisDef_56 := by
    rw [← hlg]
    exact (A.prop_fld_224 ℓ _).2
  have hstab : ∀ r : ℤ[X], (primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 r b b) ≤ primePrimeDef_34 F ℓ 𝔟 b m := fun r =>
    (A.convex_measure_eq_of_matrix_lem_88 ℓ _ _).trans ((A.IsPolynomialRingsExistsPred102 ℓ).monotone (by
      rw [witt_subspace_eq_lem_1342]
      exact MatrixLinearNs1896.matrix_le_lem_232 𝔟 hg _ b))
  have h_eq_hyp_8270 : matrixCoeffDef_6 q b b * matrixCoeffDef_6 f' b b = c • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    rw [← Loc.MatrixLinearNs544.AbelianHeightsNs14.matrix_coeff_lt_lem, ← Loc.MatrixLinearNs544.AbelianHeightsNs14.matrix_det_coeff_eq_lem_8]
    exact Loc.MatrixLinearNs544.AbelianHeightsNs14.matrix_linear_eq_of_coeff_lem_2 fun j hj => by rw [hqf j hj, Polynomial.coeff_C]
  have h_eq_hyp_6708 : (A.pl ℓ).T.tensorPower (padicValInt ℓ c : ℕ) (primePrimeDef_34 F ℓ 𝔟 b m) ≤
      (primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 q b b) := by
    rw [← A.witt_subspace_eq_zero_of_prime_lem_2 ℓ _ hJC c hc, ← h_eq_hyp_8270, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (hstab f')
  have hX : ((𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g m) b).map (matrixMatrixDef_262 ℚ (matrixCoeffDef_6 (Polynomial.X : ℤ[X]) b b)) :
      A.M.Sub (Fin b)) ≤ 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g m) b := by
    rw [WittSubspaceNs428.poly_eq_lem_158]
    exact MatrixLinearNs1896.matrix_le_lem_232 𝔟 hg _ b
  have h1 := CoreArithmeticNs3730.convex_measure_le_lem_2974 (A.pl ℓ).T.toCoreArithmeticNs3730 (primePrimeDef_34 F ℓ 𝔟 b m)
    ((primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 p b b))
    ((I ⊔ (primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 q b b)).map (matrixCoeffDef_6 p b b))
  have h2 := CoreArithmeticNs3730.convex_measure_le_of_mono_lem (A.pl ℓ).T.toCoreArithmeticNs3730 (matrixCoeffDef_6 p b b) (primePrimeDef_34 F ℓ 𝔟 b m)
    (I ⊔ (primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 q b b))
  have h3 : (A.pl ℓ).T.rel (primePrimeDef_34 F ℓ 𝔟 b m) ((primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 p b b)) =
      ENNReal.ofReal (padicValInt ℓ (p.coeff 0) * (b * 𝔟.artinGaloisDef_56)) := by
    rw [← hlg]
    exact padic_val_coeff_eq_of_poly_prime_lem_2 ℓ hX hp
  have h4 : (A.pl ℓ).T.rel (primePrimeDef_34 F ℓ 𝔟 b m) (I ⊔ (primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 q b b)) ≤
      (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (b * 𝔟.artinGaloisDef_56 - (A.pl ℓ).T.artinGaloisDef_56 I) := by
    refine (WittSubspaceNs1044.convex_measure_le_lem_3936 _ (sup_le_sup_left h_eq_hyp_6708 I)).trans ?_
    refine (witt_subspace_le_lem_350 _ hI hJC hIJ _).trans (le_of_eq ?_)
    rw [witt_subspace_eq_lem_90 _ hI h_step_hyp_17242 hIJ, h_eq_hyp_1272]
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (le_of_eq h3) (h2.trans h4)

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470
