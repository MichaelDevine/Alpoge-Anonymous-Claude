import Proofs.ArtinGalois.LinearRecurrenceNs164SubmodulePred2
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimura.LinearRecurrenceNs164
open MatrixLinearNs806

theorem matrix_linear_eq_zero_lem_720 (h : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsDetSeparableNormNeZeroPred := fun D x a δ b c d => ⟨(h D x a δ b.1 c d).2.1, (h D x a δ b.1 c d).2.2.1⟩
theorem core_arithmetic_prop_lem_1584 (abs_subset_lem : F.IsAbsMemPred16) (core_arithmetic_eq_lem_482 : TensorLiouvilleNs180.IsArtinGaloisEqPred1782) (S : WittSubspaceNs1120) (env : CoreArithmeticNs1734.IsPrimeExistsPred6 S) : IsSubmodulePropPred2 S := fun D IsCoreArithmeticExistsPred526 => by
  obtain ⟨g, c, ζ, a, env⟩ := env D IsCoreArithmeticExistsPred526
  obtain ⟨c', -, core_arithmetic_eq_lem_482⟩ := core_arithmetic_eq_lem_482 D _ g IsCoreArithmeticExistsPred526
  refine ⟨c + c', ζ, a, fun p v x δ l cp z cm r x' u m => ?_⟩
  have := Fact.mk v.hp.1
  obtain ⟨e, rfl, e2⟩ := env p v (by omega) cp z
  exact (core_arithmetic_eq_lem_482 p e e2 (by omega) x δ ⟨e.cm x cm.1 (((abs_subset_lem D).2.1 x cm.1).1 cm), r⟩ x' u m).imp fun α h => ⟨h.1, h.2.1, h.2.2.2⟩
def IsCoreArithmeticExistsPred222 : Prop := E.PolynomialRingsMapsNs → ArtinGaloisNs1064.IsValIffPred16 → Top.IsArtinGaloisExistsPred26 → (∃ S, IsSubmodulePropPred2 S) → IsCardExistsPred64
theorem core_arithmetic_prop_lem_3362 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (s2 : MatrixLinearNs2372.F.IsMvpolyPolyCoeffExistsPred8) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (tr : MatrixLinearNs2372.F.ArtinGaloisNs3102) (artin_galois_le_lem_2710 : MatrixLinearNs2372.F.AbsStruct64) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234)
    (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (p2 : MatrixLinearNs2372.F.BinaryPolynomial) (core_arithmetic_ne_zero_lem_70 : MatrixLinearNs2372.F.MatrixLinearNs1854) (matrix_linear_eq_lem_10522 : MatrixLinearNs2372.F.ArtinGaloisNs2836) (finrank_eq_lem_10 : MatrixLinearNs2372.MatrixLinearNs1854.MatrixLinearNs756) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (core_arithmetic_eq_lem_10620 : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4)
    (core_arithmetic_eq_lem_13686 : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (val_fld_5530 : F.ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_le_lem_842 : F.IsCompactExistsPred)
    (t0 : F.IsAbsIffPred14) (re : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (al : ArtinGaloisStruct436) (IsNormAbsLtPred : IsAbsExistsPred366) (sc : InjStruct50) (matrixDef_896 : MvpolyPolyCoeffStruct26) (polynomial_rings_lt_lem_158 : G.IsComplexAnalyticExistsPred82) (ge : G.IsMvpolyPolyIdealExistsPred162) (m0 : MatrixLinearNs14) (pt : IsNormExistsPred54)
    (t1 : PolynomialRingsNs120) (t2 : MatrixLinearNs352) (matrix_linear_le_lem_2088 : PolynomialRingsNs1402) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (matrix_linear_eq_lem_12402 : PolynomialRingsNs16) (matrix_linear_prop_lem_1706 : MatrixLinearNs2380) (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60)
    (sp : AbelianHeightsNs16.IsPolynomialRingsExistsPred454) (linear_recurrence_exists_of_matrix_lem_4 : AbelianHeightsNs16.IsLogNeZeroPred6) (dg : Top.IsFinrankExistsPred132) (cd : Top.IsArtinGaloisExistsPred522) (ap : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsCoreArithmeticExistsPred222 := fun ch pl en ⟨S, fr⟩ =>
  core_arithmetic_eq_of_matrix_lem_476 n1 artin_galois_le_lem_2710 tensorKronecker p2 lv matrixDef_896 primeDef_258 ho mvpolyPolyIdealDef_138 polynomial_rings_iff_lem_218 sp linear_recurrence_exists_of_matrix_lem_4 S fun D => matrix_linear_prop_lem_1054 n1 tensorKronecker p2 core_arithmetic_ne_zero_lem_70 (schemes_curves_prop_lem_188 artinGaloisDef_260 a2 s2 n1 tr linear_recurrence_eq_lem_500 tensorKronecker linear_recurrence_eq_lem_320 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_eq_lem_10522) lv core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 val_fld_5530 complex_analytic_eq_lem_634
    abs_subset_lem matrix_linear_le_lem_842 t0 re artin_galois_le_lem_820 al IsNormAbsLtPred sc polynomial_rings_lt_lem_158 ge m0 pt t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706 S
    (artin_galois_eq_lem_656 en dg cd S (fun _ => artin_galois_prop_lem_1304 a2 finrank_eq_lem_10 f1 core_arithmetic_eq_lem_10620 core_arithmetic_eq_lem_13686 ch pl lv core_arithmetic_le_lem_6338 (matrix_linear_eq_zero_lem_720 ap) S fr) D)
theorem top (h : IsCoreArithmeticExistsPred222) (abs_subset_lem : F.IsAbsMemPred16) (ch : E.PolynomialRingsMapsNs) (pl : ArtinGaloisNs1064.IsValIffPred16) (en : Top.IsArtinGaloisExistsPred26) (core_arithmetic_eq_lem_482 : TensorLiouvilleNs180.IsArtinGaloisEqPred1782) (env : ∃ S, CoreArithmeticNs1734.IsPrimeExistsPred6 S) : IsCardExistsPred64 :=
  h ch pl en (env.imp (core_arithmetic_prop_lem_1584 abs_subset_lem core_arithmetic_eq_lem_482))
end PureShimura.LinearRecurrenceNs164
