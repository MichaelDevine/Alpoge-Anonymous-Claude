import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992

namespace Arithmetic2.CoreArithmeticNs3662

structure CoreArithmeticNs168 : Prop where
  polynomial_rings_mem_of_has_deriv_deriv_lem : LinearRecurrenceNs64
  val_fld_1726 : LinearRecurrenceNs64 → DegStruct10
  val_fld_966 : LinearRecurrenceNs64 → DegStruct10 → SubmoduleStruct74
  loc : Ground → CoreArithmeticNs2030
  forms : Ground → CoreArithmeticNs2030 → IsContMatrixAbsExistsPred2 ∧ (IsMatrixLinearExistsPred186 → IsLinIndepSubmoduleExistsPred6)
  val_fld_886 : Ground → CoreArithmeticNs2030 → IsContMatrixAbsExistsPred2 → CoreArithmeticNs3288 ∧ IsMatrixLinearExistsPred354 ∧ (IsMvpolyPolyAbsNeZeroPred → IsMatrixLinearExistsPred186 → IsMatrixLinearExistsPred14)
  nodal : Ground → CoreArithmeticNs2030 → IsContMatrixAbsExistsPred2 → CoreArithmeticNs3288 → IsMvpolyPolyAbsNeZeroPred ∧ IsMatrixLinearExistsPred186
  trace : LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → FinrankSumStruct12 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearExistsPred186 → IsMatrixLinearExistsPred14 →
    MatrixLinearStruct8 ∧ CoreArithmeticNs3874 ∧ IsMatrixLinearEqZeroPred38 ∧ IsMatrixLinearEqPred1982
  height : LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → IsLinIndepSubmoduleExistsPred6 → IsMatrixLinearExistsPred14 → IsMatrixLinearEqPred1982 → Positivity
  matrix_linear_dvd_of_ideal_prime_lem : LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3288 → IsMatrixLinearExistsPred354 → WittSubspaceWeightsNs4 → IsLinIndepSubmoduleExistsPred6 → MatrixLinearStruct8 → IsMatrixLinearEqPred1982 → Positivity → WittSubspaceWeightsNs
  age : LinearRecurrenceNs64 → DegStruct10 → CoreArithmeticNs3288 → IsMvpolyPolyAbsNeZeroPred → IsMatrixLinearExistsPred14 → WittSubspaceWeightsNs4 → IsLinIndepSubmoduleExistsPred6 → MatrixLinearStruct8 → IsMatrixLinearEqZeroPred38 →
    CoreArithmeticNs3874 → IsMatrixLinearEqPred1982 → Positivity → WittSubspaceWeightsNs → Count2
  pair : LinearRecurrenceNs64 → DegStruct10 → IsLinIndepSubmoduleExistsPred6 → MatrixLinearStruct8 → Positivity → Count2 → Core
  field : LinearRecurrenceNs64 → MatrixLinearStruct8 → (Core → ConvexMeasureNs48) ∧ ArtinGaloisStruct64 ∧ IsArtinGaloisExistsPred244

structure IsArtinGaloisEqPred696 : Prop where
  bound : ConvexMeasureNs48
  val_fld_2314 : ArtinGaloisStruct64
  val_fld_2368 : IsArtinGaloisExistsPred244
  schemes_curves_eq_lem_248 : IsMatrixLinearExistsPred14
  connected : IsMvpolyPolyAbsNeZeroPred
  combinatoricsGraphDef_454 : IsLinIndepSubmoduleExistsPred6
  pairing : MatrixLinearStruct8
  val_fld_3044 : IsMatrixLinearEqPred1982
  positivity : Positivity
  slope : WittSubspaceWeightsNs
  forms : WittSubspaceWeightsNs4
  val_fld_1894 : FinrankSumStruct12
  model : CoreArithmeticNs3288
  nodal : IsMatrixLinearExistsPred186

theorem CoreArithmeticNs168.core_arithmetic_prop_lem_22 (h : CoreArithmeticNs168) : IsArtinGaloisEqPred696 :=
  have c := h.polynomial_rings_mem_of_has_deriv_deriv_lem
  have a := h.val_fld_1726 c
  have G : Ground := ⟨c, a, h.val_fld_966 c a⟩
  have K := h.loc G
  have W := (h.forms G K).1
  have S := h.val_fld_886 G K W
  have n := h.nodal G K W S.1
  have b := (h.forms G K).2 n.2
  have s := S.2.2 n.1 n.2
  have t := h.trace c a S.1 W.forms W.val_fld_1894 b n.2 s
  have p := h.height c a S.1 W.forms b s t.2.2.2
  have l := h.matrix_linear_dvd_of_ideal_prime_lem c a S.1 S.2.1 W.forms b t.1 t.2.2.2 p
  have f := h.field c t.1
  ⟨f.1 (h.pair c a b t.1 p (h.age c a S.1 n.1 s W.forms b t.1 t.2.2.1 t.2.1 t.2.2.2 p l)), f.2.1, f.2.2, s, n.1, b,
    t.1, t.2.2.2, p, l, W.forms, W.val_fld_1894, S.1, n.2⟩

end Arithmetic2.CoreArithmeticNs3662
