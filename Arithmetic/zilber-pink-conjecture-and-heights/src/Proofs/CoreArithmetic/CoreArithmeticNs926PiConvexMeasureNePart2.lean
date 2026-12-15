module

public import Proofs.CoreArithmetic.CoreArithmeticNs926MatrixMatrixLePart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs926
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R]

theorem convex_measure_ne_zero_lem_16 (M : CoreArithmeticNs3730.{u} R) (c : ℝ≥0) :
    ConvexMeasureStruct74 M.toCoreArithmeticNs170 fun A B => c * M.rel A B where
  convex_measure_eq_zero_lem_766 h := by rw [M.convex_measure_eq_zero_lem_766 h, mul_zero]
  prop_fld_2318 A B := by rw [M.prop_fld_2318]
  rel_add h₁ h₂ := by rw [M.rel_add h₁ h₂, mul_add]
  rel_map t A B := by rw [M.rel_map]

private theorem core_arithmetic_ne_lem_164 {c : ℝ≥0} (hc : c ≠ 0) {f : ℕ → ℝ≥0∞}
    (h : (⨆ n, c * f n) ≠ ∞) : (⨆ n, f n) ≠ ∞ :=
  fun h' => h (by rw [← ENNReal.mul_iSup, h', ENNReal.mul_top (by simpa)])

theorem convex_measure_eq_lem_2410 (M : ConvexMeasureNs826.{u} R) (c : ℝ≥0) (hc : c ≠ 0) (h) :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 M.toCoreArithmeticNs170 (fun A B => c * M.rel A B) h) where
  strict hAB := M.strict ((mul_eq_zero.mp hAB).resolve_left (by simpa))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.up A hA (core_arithmetic_ne_lem_164 hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
    · obtain ⟨B, h₁, h₂⟩ := M.complete.down A hA (core_arithmetic_ne_lem_164 hc hs)
      exact ⟨B, fun n => by simp [h₁ n], by simpa using ENNReal.Tendsto.const_mul h₂ (by simp)⟩
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin

section MatrixLinearNs1734
variable {κ : Type} [Fintype κ]

theorem convex_measure_eq_lem_3138 (M : CoreArithmeticNs3730.{u} R) (A B : M.toCoreArithmeticNs170.Sub κ) (hBA : B ≤ A) :
    ConvexMeasureStruct74 (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA) fun S T => M.rel (matrixLinearDef_156 S) (matrixLinearDef_156 T) where
  convex_measure_eq_zero_lem_766 h := M.convex_measure_eq_zero_lem_766 (matrix_linear_iff_lem_46.mpr h)
  prop_fld_2318 S T := by rw [matrix_linear_eq_lem_3242, M.prop_fld_2318]
  rel_add h₁ h₂ := M.rel_add (matrix_linear_iff_lem_46.mpr h₁) (matrix_linear_iff_lem_46.mpr h₂)
  rel_map t S T := by
    rw [matrix_linear_eq_lem_6420, matrix_eq_lem_324, sup_assoc, sup_eq_right.mpr (matrix_linear_le_lem_72 T), M.rel_map,
      matrix_eq_lem_2912, ← M.prop_fld_2318 _ (_ ⊓ A.polynomial_rings_eq_lem_4394 _), ← inf_assoc, inf_right_comm,
      inf_eq_left.mpr (matrix_linear_le_lem_418 S), M.prop_fld_2318]

theorem convex_measure_eq_lem_6876 (M : CoreArithmeticNs3872.{u} R) (A B : M.toCoreArithmeticNs170.Sub κ) (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (h') :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA) (fun S T => M.rel (matrixLinearDef_156 S) (matrixLinearDef_156 T)) h') where
  strict hST := matrix_linear_iff_lem_46.mp (M.strict hST)
  complete := by
    refine ⟨fun {ι} _ S hS hs => ?_, fun {ι} _ S hS hs => ?_⟩
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.up (fun n => matrixLinearDef_156 (S n)) (fun m n hmn => matrix_linear_iff_lem_46.mpr (hS hmn)) hs
      have hle n : matrixLinearDef_156 (S n) ≤ X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι :=
        le_sup_of_le_left (le_inf (M.strict (h₁ n)) (matrix_linear_le_lem_418 _))
      have hX : X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι ≤ X :=
        sup_le inf_le_left ((matrix_linear_le_lem_72 (S 0)).trans (M.strict (h₁ 0)))
      refine ⟨matrixLinearDef_1050 hBA X, fun n => ?_, ?_⟩ <;> simp only [inj_eq_lem_464]
      · exact M.convex_measure_eq_zero_lem_766 (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_add_self.trans_eq (M.rel_add (hle n) hX).symm
    · obtain ⟨X, h₁, h₂⟩ :=
        M.complete.down (fun n => matrixLinearDef_156 (S n)) (fun m n hmn => matrix_linear_iff_lem_46.mpr (hS hmn)) hs
      have hle n : X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι ≤ matrixLinearDef_156 (S n) :=
        sup_le (inf_le_left.trans (M.strict (h₁ n))) (matrix_linear_le_lem_72 _)
      have hX : X ≤ X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι :=
        le_sup_of_le_left (le_inf le_rfl ((M.strict (h₁ 0)).trans (matrix_linear_le_lem_418 _)))
      refine ⟨matrixLinearDef_1050 hBA X, fun n => ?_, ?_⟩ <;> simp only [inj_eq_lem_464]
      · exact M.convex_measure_eq_zero_lem_766 (hle n)
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ => zero_le)
          fun n => le_self_add.trans_eq (M.rel_add hX (hle n)).symm
  fin := by
    have e (C : M.toCoreArithmeticNs170.Sub κ) : core_arithmetic_eq_lem_22754 (Equiv.punitProd κ).symm C = C.polynomial_rings_eq_lem_4394 Unit := by
      ext x
      rw [core_arithmetic_iff_lem_554, Sub.core_arithmetic_iff_of_matrix_lem_14]
      exact ⟨fun hx _ => hx, fun hx => hx ()⟩
    simpa only [matrix_linear_eq_lem_5642, matrix_eq_lem_2008, ← e, core_arithmetic_eq_lem_5404]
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

theorem core_arithmetic_eq_lem_3240 (A B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι) (j : J) :
    matrixLinearDef_948 (A ⊓ B) j = matrixLinearDef_948 A j ⊓ matrixLinearDef_948 B j :=
  congrFun ((IsCoreArithmeticPropPred36 N ι).symm.map_inf A B) j

theorem matrix_eq_lem_2810 (A B : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι) (j : J) :
    matrixLinearDef_948 (A ⊔ B) j = matrixLinearDef_948 A j ⊔ matrixLinearDef_948 B j :=
  congrFun ((IsCoreArithmeticPropPred36 N ι).symm.map_sup A B) j

theorem matrix_eq_lem_388 (t : Matrix κ ι R) (A : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub ι) (j : J) :
    matrixLinearDef_948 (A.map t) j = (matrixLinearDef_948 A j).map t := by
  rw [← matrix_linear_eq_lem_6486 A, ← matrix_eq_lem_1476, matrix_linear_eq_lem_2384, matrix_linear_eq_lem_2384]

theorem core_arithmetic_eq_of_matrix_lem_434 (t : Matrix κ ι R) (A : (CoreArithmeticNs170.coreArithmeticDef_34 N).Sub κ) (j : J) :
    matrixLinearDef_948 (A.tensorLiouvilleDef_10 t) j = (matrixLinearDef_948 A j).tensorLiouvilleDef_10 t := by
  rw [← matrix_linear_eq_lem_6486 A, ← matrix_linear_eq_of_matrix_lem_1148, matrix_linear_eq_lem_2384, matrix_linear_eq_lem_2384]
end Comp

variable [Fintype J]
theorem sum_eq_lem_1024 (M : J → ConvexMeasureNs826.{u} R) : ConvexMeasureStruct74 (CoreArithmeticNs170.coreArithmeticDef_34 fun j => (M j).toCoreArithmeticNs170)
    fun A B => ∑ j, (M j).rel (matrixLinearDef_948 A j) (matrixLinearDef_948 B j) where
  convex_measure_eq_zero_lem_766 h := Finset.sum_eq_zero fun j _ => (M j).convex_measure_eq_zero_lem_766 (core_arithmetic_le_lem_6354 h j)
  prop_fld_2318 A B := Finset.sum_congr rfl fun j _ => by rw [core_arithmetic_eq_lem_3240, (M j).prop_fld_2318]
  rel_add h₁ h₂ := (Finset.sum_congr rfl fun j _ =>
    (M j).rel_add (core_arithmetic_le_lem_6354 h₁ j) (core_arithmetic_le_lem_6354 h₂ j)).trans Finset.sum_add_distrib
  rel_map t A B := Finset.sum_congr rfl fun j _ => by
    rw [matrix_eq_lem_2810, matrix_eq_lem_388, core_arithmetic_eq_of_matrix_lem_434, (M j).rel_map]

private theorem tendsto_sum_ne_lem {f : ℕ → J → ℝ≥0∞} (h : (⨆ n, ∑ j, f n j) ≠ ∞) (j : J) :
    (⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h <| iSup_mono fun _ =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)

theorem sum_eq_lem_732 (M : J → ConvexMeasureNs826.{u} R) (h) : ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.coreArithmeticDef_34 fun j => (M j).toCoreArithmeticNs170)
    (fun A B => ∑ j, (M j).rel (matrixLinearDef_948 A j) (matrixLinearDef_948 B j)) h) where
  strict hAB := (IsCoreArithmeticPropPred36 _ _).symm.le_iff_le.mp fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.mp hAB j (Finset.mem_univ j))
  complete := by
    refine ⟨fun A hA hs => ?_, fun A hA hs => ?_⟩
    · choose X h₁ h₂ using fun j => (M j).complete.up (fun n => matrixLinearDef_948 (A n) j)
        (fun m n hmn => core_arithmetic_le_lem_6354 (hA hmn) j) (tendsto_sum_ne_lem hs j)
      refine ⟨IsSubmoduleIffPred52 X, fun n => ?_, ?_⟩ <;> simp only [matrix_linear_eq_lem_2384]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
    · choose X h₁ h₂ using fun j => (M j).complete.down (fun n => matrixLinearDef_948 (A n) j)
        (fun m n hmn => core_arithmetic_le_lem_6354 (hA hmn) j) (tendsto_sum_ne_lem hs j)
      refine ⟨IsSubmoduleIffPred52 X, fun n => ?_, ?_⟩ <;> simp only [matrix_linear_eq_lem_2384]
      exacts [Finset.sum_eq_zero fun j _ => h₁ j n,
        by simpa using tendsto_finsetSum _ fun j _ => h₂ j]
  fin := by
    simp only [← matrix_linear_eq_lem_4438, ← matrix_eq_lem_1068, matrix_linear_eq_lem_2384]
    exact ENNReal.sum_ne_top.mpr fun j _ => (M j).fin

end Pi

end PlacedTensorLiouville.CoreArithmeticNs926
