import Proofs.CoreArithmetic.DivisorialModelsPolynomialRingsStruct232
import Proofs.CoreArithmetic.CoreArithmeticNs2554CoreArithmetic3526
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEqPart4
import Proofs.SchemesCurves.SchemeSettingMvpolyPoly370
import Proofs.MatrixLinear.SchemeSettingSchemesCurvesEqPart2

namespace Arithmetic2.DivisorialModels
open AbcStatement Arithmetic2.V Arithmetic2.V.SchemeSetting Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848

theorem core_arithmetic_eq_lem_136 : PolynomialRingsStruct232 where
  core_arithmetic_prop_lem_1492 := CoreArithmeticNs144.nat_deg_abs_exists_lem_4 CoreArithmeticNs144.core_arithmetic_eq_lem_23980 CoreArithmeticNs144.val_eq_lem_372 CoreArithmeticNs144.IsNormExistsPred96
  closure := CoreArithmeticNs144.schemes_curves_eq_lem_698
  dual := MatrixLinearNs2526.core_arithmetic_eq_lem_3742
  monic := EffectiveForm.Field.artin_galois_eq_lem_7284
  count := WittSubspaceNs1084.log_eq_lem_46
  trdeg := polynomial_rings_eq_lem_482
  basis := schemes_curves_eq_lem_2386
  evaluation := matrix_linear_eq_lem_9578

theorem core_arithmetic_le_lem_3634 (p : WittSubspaceNs1034) : ExplicitInequalities :=
  core_arithmetic_prop_lem_242 CompleteVarieties.core_arithmetic_eq_lem_13762 CoreArithmeticNs676.core_arithmetic_eq_lem_13762 PolynomialRingsNs858.core_arithmetic_prop_lem_2590 CompleteVarieties.IsAbsExistsPred4 CompleteVarieties.CoreArithmeticNs2554.core_arithmetic_prop_lem_3526 core_arithmetic_eq_lem_136 p
    core_arithmetic_eq_lem_18332 core_arithmetic_eq_lem_10502

theorem core_arithmetic_le_lem_6440 (g : ℕ) : coreArithmeticDef_2840 g ≤ ack 17 (g + 5) := CoreArithmeticNs676.core_arithmetic_le_lem_1514 3 g

theorem core_arithmetic_prop_lem_2134 {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : PolynomialRingsNs264.IsMatrixLinearEqPred736 P m k u f) (i : Fin N) : IsValExistsPred36 P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem core_arithmetic_prop_lem_2724 {P : Pair} {m k : ℕ} {f : P.K} (h : P.IsSumProdExistsPred2 m k f) :
    IsValExistsPred36 P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := PolynomialRingsNs264.core_arithmetic_eq_lem_2054 P m k 1 (fun _ => f) fun _ => h
  core_arithmetic_prop_lem_2134 hu 0

end Arithmetic2.DivisorialModels
