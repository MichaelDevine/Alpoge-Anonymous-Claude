import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.ArtinGalois.MatrixLinearNs1630Eq86

set_option autoImplicit false
namespace ProjectiveVarieties
open MvPolynomial

theorem polynomial_rings_eq_lem_1302 : CoreArithmeticStruct302 → SmoothHypersurfaces.PolynomialRingsStruct350 → IsMvpolyPolyExistsPred90 → IsMvpolyPolyMatrixExistsPred160 → Base := by
  intro matrix_linear_eq_lem_7804 deriv_sum_eq_of_coeff_lem polynomial_rings_eq_lem_2330 sl s N c d k K _ _ _ _ F hF
  have artin_galois_le_lem_2234 := matrix_linear_eq_lem_7804.matrixSumMatrixDef_20
  obtain ⟨g, I, hg⟩ := polynomial_rings_eq_lem_2330 s N c d k (AlgebraicClosure K) ⊤ (map (algebraMap K _) F) (fun _ => ValuationSubring.mem_top _) hF
  clear hF
  have hfix : ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (map (algebraMap K (AlgebraicClosure K)) F) =
        map (algebraMap K (AlgebraicClosure K)) F := fun σ => by
    rw [map_map]
    congr 2
    ext x
    exact σ.commutes x
  generalize map (algebraMap K (AlgebraicClosure K)) F = F' at hg hfix ⊢
  have matrix_linear_eq_lem_10524 : ∀ (D : Derivation k (AlgebraicClosure K) (AlgebraicClosure K)) α,
      (mvpolyPolySuppDef_76 D (matrixSumMatrixDef_20 g.val F')).coeff α = D ((matrixSumMatrixDef_20 g.val F').coeff α) :=
    fun D => ((artin_galois_le_lem_2234 s N _ (matrixSumMatrixDef_20 g.val F')).2.2.2.2.2.2.2.2.2 k D).1
  obtain ⟨p, τ, h1, h2⟩ := SmoothHypersurfaces.MatrixLinearNs1630.absDef_170 (k := k) (K := K) (L := AlgebraicClosure K)
    (fun D y hy => ((deriv_sum_eq_of_coeff_lem k _).1 _ y).1 hy D fun _ hs => hs) (matrixSumMatrixDef_20 g.val F').support
    (fun α => (matrixSumMatrixDef_20 g.val F').coeff α) (fun D hD α _ σ => by
      have e : matrixSumMatrixDef_20 (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g).val
          (matrixSumMatrixDef_20 g.val F') = map (σ : AlgebraicClosure K →+* AlgebraicClosure K) (matrixSumMatrixDef_20 g.val F') := by
        rw [(artin_galois_le_lem_2234 s N _ F').2.1, ← Units.val_mul, mul_inv_cancel_left, ((artin_galois_le_lem_2234 s N _ F').2.2.2.2.2.1 _ _).1, hfix]
        rfl
      have polynomial_rings_eq_lem_5442 : IsMvpolyPolyPropPred k ⊤ (matrixSumMatrixDef_20 g.val F')
          (g⁻¹ * Matrix.GeneralLinearGroup.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) g) I := by
        refine ⟨fun _ _ => ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩, fun q => ?_, ?_⟩
        · obtain ⟨a, ha⟩ := hg.2.1 q
          refine ⟨a, ?_⟩
          rw [e, coeff_map, ← ha, IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
          exact (σ.commutes _).symm
        · rw [e, ((artin_galois_le_lem_2234 s N _ (matrixSumMatrixDef_20 g.val F')).2.2.2.2.2.1 _ _).2.2.1]
          apply SmoothHypersurfaces.MatrixLinearNs1630.val_eq_lem_86
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.map_ne_zero]
          intro h0
          have h3 := hg.2.2
          rw [h0, map_zero] at h3
          exact zero_ne_one h3
      obtain ⟨c, -, hc⟩ := (sl s N k _ ⊤ _ _ I polynomial_rings_eq_lem_5442 fun _ => ValuationSubring.mem_top _).1 α
      have h4 := hc D
      rw [e, coeff_map] at h4
      refine Eq.trans h4 (Finset.sum_eq_zero fun β hβ => ?_)
      rw [hD β hβ, mul_zero])
  have z : ∀ α, (0 : PolynomialRingsNs1434 s N (AlgebraicClosure K)).coeff α = 0 := fun _ => by simp
  refine ⟨p, τ, g, I, h1, hg, fun D => (h2 D).trans ⟨fun h => ?_, fun h α _ => ?_⟩⟩
  · refine MvPolynomial.ext _ _ fun α => (matrix_linear_eq_lem_10524 D α).trans (Eq.trans ?_ (z α).symm)
    by_cases hα : α ∈ (matrixSumMatrixDef_20 g.val F').support
    · exact h α hα
    · rw [notMem_support_iff.1 hα, map_zero]
  · rw [← matrix_linear_eq_lem_10524, h, z]

end ProjectiveVarieties
