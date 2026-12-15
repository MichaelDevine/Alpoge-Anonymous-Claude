module

public import Proofs.CoreArithmetic.CoreArithmeticNs926MatrixMatrixLe

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs926
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R]

theorem convex_measure_ne_zero_lem_16 (M : CoreArithmeticNs3730.{u} R) (c : ℝ≥0) : ConvexMeasureStruct74 M.toCoreArithmeticNs170 fun A B => c * M.rel A B where
  convex_measure_eq_zero_lem_766 h := by rw [M.convex_measure_eq_zero_lem_766 h, mul_zero]
  prop_fld_2318 A B := by rw [M.prop_fld_2318]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem core_arithmetic_ne_lem_164 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞} (h : (⨆ n, c * f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])

private theorem tendsto_eq_lem_398 (c : ℝ≥0) {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c * f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))

theorem convex_measure_eq_lem_2410 (M : ConvexMeasureNs826.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 M.toCoreArithmeticNs170 (fun A B => c * M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (core_arithmetic_ne_lem_164 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_eq_lem_398 c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (core_arithmetic_ne_lem_164 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendsto_eq_lem_398 c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section MatrixLinearNs1734
variable {κ : Type} [Fintype κ]

theorem convex_measure_eq_lem_3138 (M : CoreArithmeticNs3730.{u} R) (A B : M.toCoreArithmeticNs170.Sub κ) (hBA : B ≤ A) :
    ConvexMeasureStruct74 (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA) fun S T => M.rel (matrixLinearDef_156 S) (matrixLinearDef_156 T) where
  convex_measure_eq_zero_lem_766 h := M.convex_measure_eq_zero_lem_766 (matrix_linear_iff_lem_46.2 h)
  prop_fld_2318 S T := by rw [matrix_linear_eq_lem_3242, M.prop_fld_2318]
  rel_add h h' := M.rel_add (matrix_linear_iff_lem_46.2 h) (matrix_linear_iff_lem_46.2 h')
  rel_map t S T := by
    rw [matrix_linear_eq_lem_6420, matrix_eq_lem_324, matrix_eq_lem_2912, sup_assoc, sup_eq_right.2 (matrix_linear_le_lem_72 T), M.rel_map]
    refine M.matrix_linear_le_lem_34 ?_
    rw [inf_comm (Sub.tensorLiouvilleDef_10 _ _), ← inf_assoc, inf_eq_left.2 (matrix_linear_le_lem_418 S)]

theorem convex_measure_eq_lem_6876 (M : CoreArithmeticNs3872.{u} R) (A B : M.toCoreArithmeticNs170.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA) (fun S T => M.rel (matrixLinearDef_156 S) (matrixLinearDef_156 T)) h') where
  strict e := matrix_linear_iff_lem_46.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => matrixLinearDef_156 (S n)) (fun _ _ l => matrix_linear_iff_lem_46.2 (hS l)) hb
        have low : B.polynomial_rings_eq_lem_4394 _ ≤ X := (matrix_linear_le_lem_72 (S 0)).trans (M.strict (h₀ 0))
        have high : X ≤ A.polynomial_rings_eq_lem_4394 _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.convex_measure_le_lem_3936 X (matrix_linear_le_lem_418 (S n))
        refine ⟨matrixLinearDef_1050 hBA X, ?_⟩
        change (∀ n, M.rel _ (matrixLinearDef_156 _) = 0) ∧ Tendsto (fun n => M.rel (matrixLinearDef_156 _) _) _ _
        rw [matrix_linear_eq_lem_5582 low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => matrixLinearDef_156 (S n)) (fun _ _ l => matrix_linear_iff_lem_46.2 (hS l)) hb
        have high : X ≤ A.polynomial_rings_eq_lem_4394 _ := (M.strict (h₀ 0)).trans (matrix_linear_le_lem_418 (S 0))
        have low : B.polynomial_rings_eq_lem_4394 _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.convex_measure_le_lem_2076 (matrix_linear_le_lem_72 (S n)) X
        refine ⟨matrixLinearDef_1050 hBA X, ?_⟩
        change (∀ n, M.rel (matrixLinearDef_156 _) _ = 0) ∧ Tendsto (fun n => M.rel _ (matrixLinearDef_156 _)) _ _
        rw [matrix_linear_eq_lem_5582 low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (matrixLinearDef_156 _) (matrixLinearDef_156 _) ≠ ∞
    rw [matrix_linear_eq_lem_5642, matrix_eq_lem_2008, M.card_eq_lem_262]
    simpa using h
end MatrixLinearNs1734

section Pi
variable {J : Type} {ι κ : Type} [Fintype ι] [Fintype κ]
section Comp
variable {N : J → CoreArithmeticNs170.{u} R}
def IsCoreArithmeticPropPred36 (N : J → CoreArithmeticNs170.{u} R) (ι : Type) [Fintype ι] : (∀ j, (N j).Sub ι) ≃o (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι where
  toFun := IsSubmoduleIffPred52
  invFun := matrixLinearDef_948
  left_inv := matrix_linear_eq_lem_2384
  right_inv := matrix_linear_eq_lem_6486
  map_rel_iff' := matrix_linear_iff_lem_296
theorem core_arithmetic_le_lem_6354 {A B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι} (h : A ≤ B) (j : J) : matrixLinearDef_948 A j ≤ matrixLinearDef_948 B j :=
  (IsCoreArithmeticPropPred36 N ι).symm.monotone h j
theorem core_arithmetic_eq_lem_3240 (A B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι) (j : J) : matrixLinearDef_948 (A ⊓ B) j = matrixLinearDef_948 A j ⊓ matrixLinearDef_948 B j :=
  congrFun ((IsCoreArithmeticPropPred36 N ι).symm.map_inf A B) j
theorem matrix_eq_lem_2810 (A B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι) (j : J) : matrixLinearDef_948 (A ⊔ B) j = matrixLinearDef_948 A j ⊔ matrixLinearDef_948 B j :=
  congrFun ((IsCoreArithmeticPropPred36 N ι).symm.map_sup A B) j
theorem matrix_eq_lem_388 (t : Matrix κ ι R) (A : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι) (j : J) : matrixLinearDef_948 (A.map t) j = (matrixLinearDef_948 A j).map t := by
  conv_lhs => rw [← matrix_linear_eq_lem_6486 A, ← matrix_eq_lem_1476, matrix_linear_eq_lem_2384]
theorem core_arithmetic_eq_of_matrix_lem_434 (t : Matrix κ ι R) (A : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub κ) (j : J) :
    matrixLinearDef_948 (A.tensorLiouvilleDef_10 t) j = (matrixLinearDef_948 A j).tensorLiouvilleDef_10 t := by
  conv_lhs => rw [← matrix_linear_eq_lem_6486 A, ← matrix_linear_eq_of_matrix_lem_1148, matrix_linear_eq_lem_2384]
end Comp

variable [Fintype J]
theorem sum_eq_lem_1024 (M : J → ConvexMeasureNs826.{u} R) : ConvexMeasureStruct74 (CoreArithmeticNs170.coreArithmeticDef_34 fun j => (M j).toCoreArithmeticNs170)
    fun A B => ∑ j, (M j).rel (matrixLinearDef_948 A j) (matrixLinearDef_948 B j) where
  convex_measure_eq_zero_lem_766 h := Finset.sum_eq_zero fun j _ => (M j).convex_measure_eq_zero_lem_766 (core_arithmetic_le_lem_6354 h j)
  prop_fld_2318 A B := by simp only [core_arithmetic_eq_lem_3240, CoreArithmeticNs3730.prop_fld_2318]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (core_arithmetic_le_lem_6354 h j) (core_arithmetic_le_lem_6354 h' j)
  rel_map t A B := by simp only [matrix_eq_lem_2810, matrix_eq_lem_388, core_arithmetic_eq_of_matrix_lem_434, CoreArithmeticNs3730.rel_map]

private theorem tendsto_sum_ne_lem {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) : (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))

private theorem tendsto_sum_eq_lem_8 {f : ℕ → J → ℝ≥0∞} (h : ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j

theorem sum_eq_lem_732 (M : J → ConvexMeasureNs826.{u} R) (h) : ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.coreArithmeticDef_34 fun j => (M j).toCoreArithmeticNs170)
    (fun A B => ∑ j, (M j).rel (matrixLinearDef_948 A j) (matrixLinearDef_948 B j)) h) where
  strict {_ _ A B} e := (IsCoreArithmeticPropPred36 _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => matrixLinearDef_948 (A n) j)
          (fun _ _ l => core_arithmetic_le_lem_6354 (hA l) j) (tendsto_sum_ne_lem hb j)
        refine ⟨IsSubmoduleIffPred52 B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [matrix_linear_eq_lem_2384, h₀]
        · exact tendsto_sum_eq_lem_8 fun j => by simpa only [matrix_linear_eq_lem_2384] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => matrixLinearDef_948 (A n) j)
          (fun _ _ l => core_arithmetic_le_lem_6354 (hA l) j) (tendsto_sum_ne_lem hb j)
        refine ⟨IsSubmoduleIffPred52 B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [matrix_linear_eq_lem_2384, h₀]
        · exact tendsto_sum_eq_lem_8 fun j => by simpa only [matrix_linear_eq_lem_2384] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _

end Pi

end PlacedTensorLiouville.CoreArithmeticNs926
