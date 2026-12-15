import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.ArtinGaloisNs2750ArtinGaloisExists
import Proofs.ArtinGalois.CMatrixLinearEventually
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1962.C
open IntermediateField UniformBounds UniformBounds.ArtinGaloisNs2750
theorem artin_galois_eq_lem_1986 (convexMeasureDef_660 : UniformPoints2.C.IsPolynomialRingsEqPred944) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sumDef_528 : UniformBounds.IsSumIffPred26) (core_arithmetic_eq_lem_25148 : UniformBounds.IsFinrankSubmoduleFrequentlyPred) (matrix_linear_eq_lem_13264 : UniformBounds.ArtinDedekindLSeries) (ord : UniformBounds.IsContNormAbsExistsPred) (abelian_heights_eq_lem_3072 : UniformBounds.IsArtinGaloisExistsPred130) (matrix_linear_eq_lem_3946 : UniformBounds.MatrixZmodStruct14) (cn : UniformBounds.IsIdealNcardEventuallyPred) : UniformPoints2.C.IsSubmoduleExistsPred46 := by
  intro k K _ _ _ _ f polynomial_rings_eq_lem_2166 n mvpolyPolyIdealDef_142 n0 U fU h_step_hyp_25160
  obtain ⟨n', t, ht, e⟩ := artin_galois_exists_lem_380 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans mvpolyPolyIdealDef_142)
  obtain ⟨D, hD, -⟩ := (matrixLinearDef_1116 k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (sumDef_528.1 k K f _ t D hD).1
  have hb := IsCoreArithmeticEqPred2 fU h_step_hyp_25160 fun a => (ht.isEmpty_iff_isAlgebraic.2 a).false ⟨0, n0⟩
  have wittSubspaceDef_592 : U ≠ ⊥ := fun z => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  obtain ⟨j, ideal_zmod_eventually_lem, a, ha, cp, hs⟩ := (ord k K polynomial_rings_eq_lem_2166 _ t D τ _ ty fU).2.2 1 one_pos (2 ^ n') (by positivity) ((ord k K polynomial_rings_eq_lem_2166 _ t D τ U ty fU).1 1 ((one_pow _).trans_lt hb))
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos one_pos ideal_zmod_eventually_lem).trans_le ha)
  obtain ⟨F, h_step_hyp_52440, diffOnDiffProdDef, hF⟩ := abelian_heights_eq_lem_3072 k K polynomial_rings_eq_lem_2166 _ t D τ _ ty (fU.pow j) a a0 hs
  have IsArtinGaloisExistsPred252 : ArtinGaloisNs k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.ArtinGaloisNs1020.artin_galois_eq_lem_6846 le_top f))
  obtain ⟨q, t', ht', e'⟩ := artin_galois_exists_lem_380 IsArtinGaloisExistsPred252
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_step_hyp_52440 (bot_unique fun x m => polynomial_rings_eq_lem_2166 x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (matrixLinearDef_1116 k F IsArtinGaloisExistsPred252 _ t' ht').1
  obtain ⟨τ', ty'⟩ := (sumDef_528.1 k F IsArtinGaloisExistsPred252 _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n' := ((trdeg_add_eq k F).trans mvpolyPolyIdealDef_142).le
  obtain ⟨j', p', N, artin_galois_eq_lem_2998, l⟩ := low core_arithmetic_eq_lem_25148 matrix_linear_eq_lem_13264 matrix_linear_eq_lem_3946 cn f polynomial_rings_eq_lem_2166 ty' le_rfl (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (fU.pow j) (pow_ne_zero j wittSubspaceDef_592)
    (artin_galois_eq_lem_7992 wittSubspaceDef_592 h_step_hyp_25160 ideal_zmod_eventually_lem) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_step_hyp_52440, diffOnDiffProdDef, j, ideal_zmod_eventually_lem, 2 * 2 ^ n' * a, by positivity, j', p', N, convexMeasureDef_660 k K polynomial_rings_eq_lem_2166 _ t D τ _ ty (fU.pow j) _ cp, by rwa [pow_mul], ?_⟩
  exact (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ l).trans ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (abelian_heights_le_lem_14 n'))))
end UniformPoints2.ArtinGaloisNs1962.C
