module
public import Proofs.CoreArithmetic.MatrixLinearNs760MatrixCoeff10
public import Proofs.MatrixLinear.CoreArithmeticNs460MatrixLe180

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760.CoreArithmeticNs3024
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.MatrixLinearNs760
open ArtinDedekindLSeries.CoreArithmeticNs460

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {F G : K[X]} {𝔟 : MatrixLinearNs1896 M}

theorem core_arithmetic_prop_of_coprime_lem_8
    (H : ∀ (F G : K[X]) (𝔟 : MatrixLinearNs1896 M), IsCoprime F G → 1 ≤ natDegDef_16 F G → 𝔟.ConvexMeasureNs128 →
      coeffDef_78 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) → ∀ z : M.F,
        (valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.convex_measure_le_lem_46 (matrixDef_26 (coeffDef_78 F G ((0 : K) : OnePoint K))) z ≤
          (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_le_lem_46 (matrixDef_26 ((0 : K) : OnePoint K)) ((valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z))
    (hFG : IsCoprime F G) (hδ : 1 ≤ natDegDef_16 F G) (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) (s : OnePoint K) (z : M.F) :
    (valPrimeSpectrumDef_6 s (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G s) F G) : ℝ) * 𝔟.convex_measure_le_lem_46 (matrixDef_26 (coeffDef_78 F G s)) z ≤
      (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).convex_measure_le_lem_46 (matrixDef_26 s) ((valPrimeSpectrumDef_6 s (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G s) F G) : ℝ≥0) • z) := by
  classical
  have hF : F.natDegree ≤ natDegDef_16 F G := le_max_left _ _
  have hG : G.natDegree ≤ natDegDef_16 F G := le_max_right _ _
  obtain ⟨β, hβ⟩ := matrix_linear_eq_lem_9834 s
  obtain ⟨α, hα⟩ := matrix_linear_eq_lem_9834 (coeffDef_78 F G s)
  have base := fun (N : Finset Unit) (A : ℕ) => coprime_eq_lem_6 β (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => coeffDef_78 F G s) hFG
  have h_coprime_eq_hyp_4 := (base ∅ 0).1
  have fibre := fun (N : Finset Unit) (A : ℕ) => coprime_eq_lem_26 α⁻¹ (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => coeffDef_78 F G s) h_coprime_eq_hyp_4
  set PolynomialRingsNs1186 := coeffSumDef_16 β (natDegDef_16 F G) F with val_fld_1424
  set CoreArithmeticNs3954 := coeffSumDef_16 β (natDegDef_16 F G) G with val_fld_2938
  set MatrixLinearNs1124 := C ((α⁻¹ : GL (Fin 2) K) 1 0) * CoreArithmeticNs3954 + C ((α⁻¹ : GL (Fin 2) K) 1 1) * PolynomialRingsNs1186 with val_fld_2760
  set G2 := C ((α⁻¹ : GL (Fin 2) K) 0 0) * CoreArithmeticNs3954 + C ((α⁻¹ : GL (Fin 2) K) 0 1) * PolynomialRingsNs1186 with val_fld_4718
  have h_coprime_hyp_34 : IsCoprime MatrixLinearNs1124 G2 := (fibre ∅ 0).1
  have witt_subspace_eq_zero_lem_174 : (α⁻¹ : GL (Fin 2) K) • coeffDef_78 F G s = ((0 : K) : OnePoint K) := by
    rw [← hα, inv_smul_smul]
  have zmodDef_48 : coeffDef_78 MatrixLinearNs1124 G2 ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    rw [(fibre ∅ 0).2.2, (base ∅ 0).2.2, hβ, witt_subspace_eq_zero_lem_174]
  have h_nat_deg_hyp_56 : natDegDef_16 PolynomialRingsNs1186 CoreArithmeticNs3954 = natDegDef_16 F G := by
    have := (base ∅ 0).2.1
    rw [matrix_linear_eq_lem_5916, matrix_linear_eq_lem_5916] at this
    omega
  have h_le_hyp_6498 : natDegDef_16 MatrixLinearNs1124 G2 = natDegDef_16 F G := by
    have := (fibre ∅ 0).2.1
    rw [matrix_linear_eq_lem_5916, matrix_linear_eq_lem_5916] at this
    omega
  have hδ2 : 1 ≤ natDegDef_16 MatrixLinearNs1124 G2 := h_le_hyp_6498 ▸ hδ
  have h_step_hyp_30152 : valPrimeSpectrumDef_6 s (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G s) F G) =
      valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 MatrixLinearNs1124 G2) (convexMeasureDef_430 ((0 : K) : OnePoint K) MatrixLinearNs1124 G2) := by
    apply matrix_linear_eq_lem_7026 (matrix_linear_ne_zero_of_coprime_lem_4 hFG hδ _) (matrix_linear_ne_zero_of_coprime_lem_4 h_coprime_hyp_34 hδ2 _)
    have h1 := (base Finset.univ (valPrimeSpectrumDef_6 s (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G s) F G) +
      valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 MatrixLinearNs1124 G2) (convexMeasureDef_430 ((0 : K) : OnePoint K) MatrixLinearNs1124 G2))).2.1
    have h2 := (fibre Finset.univ (valPrimeSpectrumDef_6 s (natDegDef_16 F G) (convexMeasureDef_430 (coeffDef_78 F G s) F G) +
      valPrimeSpectrumDef_6 ((0 : K) : OnePoint K) (natDegDef_16 MatrixLinearNs1124 G2) (convexMeasureDef_430 ((0 : K) : OnePoint K) MatrixLinearNs1124 G2))).2.1
    rw [matrix_linear_eq_lem_9436, matrix_linear_eq_lem_9436] at h1 h2
    simp only [hβ, witt_subspace_eq_zero_lem_174] at h1 h2
    omega
  have hB : coreArithmeticDef_1158 MatrixLinearNs1124 G2 (natDegDef_16 F G) (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 α) = (coreArithmeticDef_1158 F G (natDegDef_16 F G) 𝔟).artin_galois_eq_zero_of_mvpoly_poly_lem_20 β := by
    apply MatrixLinearNs1896.ext
    funext e
    show ConvexMeasureNs1988.IsMatrixProdNeZeroPred (IsNatDegLePred26 MatrixLinearNs1124 G2 (natDegDef_16 F G) (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 α).b) e =
      ((IsNatDegLePred26 F G (natDegDef_16 F G) 𝔟.b).IsMatrixProdNeZeroPred e).map (matrixDef_736 (β : Matrix (Fin 2) (Fin 2) K) e)
    rw [matrix_eq_lem_672]
    congr 1
    funext e'
    exact (matrix_linear_prop_of_matrix_nat_deg_lem α β hF hG rfl rfl 𝔟.b e').symm
  have hfin : (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 α).ConvexMeasureNs128 := (MatrixLinearNs1896.convex_measure_iff_lem_18 𝔟 α).2.1.2 h_eq_hyp_258
  have hH := H MatrixLinearNs1124 G2 (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 α) h_coprime_hyp_34 hδ2 hfin zmodDef_48 z
  rw [zmodDef_48, ← h_step_hyp_30152, h_le_hyp_6498, hB, MatrixLinearHomNs.matrix_linear_eq_lem_9314, MatrixLinearHomNs.matrix_linear_eq_lem_9314, hβ, hα] at hH
  exact hH

end ArtinDedekindLSeries.MatrixLinearNs760.CoreArithmeticNs3024
