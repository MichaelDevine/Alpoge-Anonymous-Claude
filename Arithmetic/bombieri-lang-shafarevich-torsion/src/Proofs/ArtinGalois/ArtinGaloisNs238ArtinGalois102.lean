import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.ArtinGalois.ArtinGaloisNs2656ArtinGaloisEqPart3
import Proofs.CoreArithmetic.ArtinGaloisNs238TacStep30
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.ArtinGaloisNs238
open IntermediateField GT Set UniformBounds UniformBounds.MatrixLinearNs1860
open DynamicalSetting (ArtinGaloisStruct462)
theorem artin_galois_prop_lem_102 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem_2 : UniformBounds.MatrixLinearNs2428) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Algebra ArtinGaloisStruct462 k] {n m : ℕ} (h : UniformPoints2.MatrixLinearNs2814 n m)
    (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 k K) (t : Algebra.trdeg k K = n) (gt : GeneralType k K) : ConvexMeasureSitesNs k K m := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_step_hyp_51936⟩ := ArtinGaloisNs2750.convexMeasureDef_26 ArtinGaloisStruct462 gt.1 polynomial_rings_eq_lem_2166
  have := submoduleDef_248 ArtinGaloisStruct462 k₁
  exact UniformPoints2.ArtinGaloisNs2656.artin_galois_eq_lem_9162 matrixLinearDef_1116 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 K₁.val h_step_hyp_51936 fr (h k₁ K₁ f₁ h_step_hyp_51936 (fr.2.symm.trans t) (deriv_norm_integral_le_lem_2 k₁ k K K₁ K₁.val f₂ fr gt))
theorem artin_galois_le_lem_2804 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sub : UniformBounds.IsMatrixLinearEqPred912) (deriv_norm_integral_le_lem_2 : UniformBounds.MatrixLinearNs2428) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (core_arithmetic_eq_lem_20596 : UniformBounds.IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : UniformBounds.IsCardAbsIffPred8) : UniformPoints2.IsMatrixLinearEqPred1588 := by
  rintro ⟨f, cf, hf⟩
  obtain ⟨c, cc, hc⟩ := tac_step_30 (H := UniformPoints2.MatrixLinearNs2814) (fun d m j ideal_zmod_eventually_lem h k K _ _ _ _ _ fg polynomial_rings_eq_lem_2166 t gt => by
    have l := h k K fg polynomial_rings_eq_lem_2166 t gt
    obtain ⟨σ, _, _, z, D, polynomial_rings_iff_lem_218, -⟩ := id l
    exact ((matrix_linear_eq_lem_10882 k K polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 m).2.2.2.2.1 l).1 j ideal_zmod_eventually_lem) cf hf
  refine ⟨c, cc, fun n => ⟨(hc n).1, fun k K _ _ _ _ polynomial_rings_eq_lem_2166 le gt => ?_⟩⟩
  obtain ⟨d, z, -, -, -, tb, -⟩ := gt.2
  have t : Algebra.trdeg k K = d := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin d)
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra ArtinGaloisStruct462 F) := by
    have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := submoduleDef_248 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := sum_iff_lem_44.2 k K gt.1 F
  exact UniformPoints2.ArtinGaloisNs2656.artin_galois_eq_lem_9824 matrixLinearDef_1116 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 j gt.1 polynomial_rings_eq_lem_2166 fr (artin_galois_prop_lem_102 matrixLinearDef_1116 deriv_norm_integral_le_lem_2 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 ((hc n).2 d (Nat.cast_le.1 (t.ge.trans le))) (sum_iff_lem_44.1 k F L K j gt.1 polynomial_rings_eq_lem_2166 fr).1 (fr.2.trans t)
    (sub k F L K j gt (ArtinGaloisNs1562.matrix_linear_prop_lem_232 j fr.1 gt.1) (ArtinGaloisNs1562.matrix_linear_eq_lem_10552 _ fr.1)))
end UniformPoints2.ArtinGaloisNs238
