module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticStruct330
import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mono_mem_lem_10 (hn : n ∈ T.L Unit) (S : M.Sub ι) : core_arithmetic_prop_lem_2 b n E S ∈ T.C ι :=
  (T.C ι).inf_mem (Closed2.witt_subspace_mem_of_witt_lem (T.prop_fld_1106 Unit hn)) (T.submodule_lt_lem_10 _ _ (b.pure S).1.1)

theorem core_arithmetic_eq_lem_14112 {T : Closed2} {ι : Type} [Fintype ι] {X : T.Sub ι} (hX : X ∈ T.C ι) (s t : ℝ) :
    T.tensorPower t (T.tensorPower s X) = T.tensorPower s (T.tensorPower t X) := by
  rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ hX, ← Closed2.core_arithmetic_eq_lem_15122 _ _ hX, add_comm]

theorem core_arithmetic_le_lem_4736 {T : Closed2} {ι : Type} [Fintype ι] {n : T.Sub Unit} {E : ℝ}
    (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) : n.pow ι ≤ T.tensorPower (-E) (T.o.pow ι) := by
  have h_step_hyp_12022 : T.o ∈ T.C Unit := T.prop_fld_1106 Unit PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_le_lem_4830
  rw [Closed2.convex_measure_eq_lem_7308 _ h_step_hyp_12022]
  exact CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 h_le_hyp_6690

theorem core_arithmetic_le_lem_1096 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.IsPolynomialRingsExistsPred102 S ≤ core_arithmetic_prop_lem_2 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hon)) ?_
  have h := Closed2.convex_measure_le_lem_3892 (show -E ≤ 0 by linarith) hB.1
  rwa [Closed2.convex_measure_mem_lem_46 hB.1] at h

theorem core_arithmetic_ne_lem_196 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (S : M.Sub ι) : T.rel (core_arithmetic_prop_lem_2 b n E S) (b.IsPolynomialRingsExistsPred102 S) ≠ ⊤ := by
  have h := CoreArithmeticNs3730.convex_measure_le_lem_2076 _ (inf_le_right : core_arithmetic_prop_lem_2 b n E S ≤ T.tensorPower (-E) (b.IsPolynomialRingsExistsPred102 S)) (b.IsPolynomialRingsExistsPred102 S)
  rw [PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_eq_lem_11408 (b.pure S).1] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem core_arithmetic_eq_lem_3640 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    core_arithmetic_prop_lem_2 b n E S ⊓ T.tensorPower t (n.pow ι) = T.tensorPower t (core_arithmetic_prop_lem_2 b n E S) := by
  clear hE hon
  have hB := (b.pure S).1
  have hBC : b.IsPolynomialRingsExistsPred102 S ∈ T.C ι := hB.1
  have h_norm_hyp_122 : n.pow ι ∈ T.C ι := Closed2.witt_subspace_mem_of_witt_lem (T.prop_fld_1106 Unit hn)
  have h_step_hyp_12022 : T.o.pow ι ∈ T.C ι := Closed2.convex_measure_le_lem_3976
  have h_step_hyp_35208 : T.tensorPower (-E) (b.IsPolynomialRingsExistsPred102 S) ∈ T.C ι := T.submodule_lt_lem_10 _ _ hBC
  have hnt : T.tensorPower t (n.pow ι) ≤ T.tensorPower (-E) (T.tensorPower t (T.o.pow ι)) := by
    rw [← core_arithmetic_eq_lem_14112 h_step_hyp_12022]
    exact (Closed2.submodule_abs_le_lem_32 t h_norm_hyp_122 (T.submodule_lt_lem_10 _ _ h_step_hyp_12022)).2 (core_arithmetic_le_lem_4736 h_le_hyp_6690)
  have matrix_linear_exists_lem_288 : T.tensorPower (-E) (T.tensorPower t (b.IsPolynomialRingsExistsPred102 S)) = T.tensorPower (-E) (b.IsPolynomialRingsExistsPred102 S) ⊓ T.tensorPower (-E) (T.tensorPower t (T.o.pow ι)) := by
    rw [← hB.2.2 t ht, Closed2.convex_measure_eq_lem_2640 _ hBC (T.submodule_lt_lem_10 _ _ h_step_hyp_12022)]
  have hmono : T.tensorPower (-E) (T.tensorPower t (b.IsPolynomialRingsExistsPred102 S)) ≤ T.tensorPower (-E) (b.IsPolynomialRingsExistsPred102 S) :=
    (Closed2.submodule_abs_le_lem_32 (-E) (T.submodule_lt_lem_10 _ _ hBC) hBC).2 (T.polynomial_rings_le_lem_388 t ht _ hBC)
  rw [core_arithmetic_prop_lem_2, Closed2.convex_measure_eq_lem_2640 t h_norm_hyp_122 h_step_hyp_35208, core_arithmetic_eq_lem_14112 hBC]
  apply le_antisymm
  · refine le_inf inf_le_right ?_
    rw [matrix_linear_exists_lem_288]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hnt)
  · exact le_inf (le_inf (inf_le_left.trans (T.polynomial_rings_le_lem_388 t ht _ h_norm_hyp_122)) (inf_le_right.trans hmono)) inf_le_left

theorem core_arithmetic_eq_lem_24202 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (core_arithmetic_prop_lem_2 b n E S) (T.tensorPower t (n.pow ι)) = ENNReal.ofReal (t * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  have hB := (b.pure S).1
  have hBC : b.IsPolynomialRingsExistsPred102 S ∈ T.C ι := hB.1
  have hX : core_arithmetic_prop_lem_2 b n E S ∈ T.C ι := mono_mem_lem_10 b hn S
  have hBX : b.IsPolynomialRingsExistsPred102 S ≤ core_arithmetic_prop_lem_2 b n E S := core_arithmetic_le_lem_1096 b hE hon S
  have hfin := core_arithmetic_ne_lem_196 b (n := n) (E := E) S
  have h_step_hyp_11428 : T.tensorPower t (core_arithmetic_prop_lem_2 b n E S) ≤ core_arithmetic_prop_lem_2 b n E S := T.polynomial_rings_le_lem_388 t ht _ hX
  have hBt : T.tensorPower t (b.IsPolynomialRingsExistsPred102 S) ≤ b.IsPolynomialRingsExistsPred102 S := T.polynomial_rings_le_lem_388 t ht _ hBC
  have h_step_hyp_20702 : T.tensorPower t (b.IsPolynomialRingsExistsPred102 S) ≤ T.tensorPower t (core_arithmetic_prop_lem_2 b n E S) := (Closed2.submodule_abs_le_lem_32 t hBC hX).2 hBX
  have e1 := T.rel_add hBt hBX
  have e2 := T.rel_add h_step_hyp_20702 h_step_hyp_11428
  rw [Closed2.convex_measure_eq_lem_4098 t hX hBC, e1] at e2
  have matrix_linear_eq_lem_9940 : T.rel (core_arithmetic_prop_lem_2 b n E S) (T.tensorPower t (n.pow ι)) = T.rel (core_arithmetic_prop_lem_2 b n E S) (T.tensorPower t (core_arithmetic_prop_lem_2 b n E S)) := by
    apply CoreArithmeticNs3730.matrix_linear_le_lem_34
    rw [core_arithmetic_eq_lem_3640 b hE hn hon h_le_hyp_6690 S ht, inf_eq_right.2 h_step_hyp_11428]
  rw [matrix_linear_eq_lem_9940, ← (b.pure S).2, ← PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_eq_lem_15946 hB t]
  rw [add_comm (T.rel (core_arithmetic_prop_lem_2 b n E S) (T.tensorPower t (core_arithmetic_prop_lem_2 b n E S)))] at e2
  exact ((ENNReal.add_right_inj hfin).1 e2).symm

theorem convex_measure_eq_lem_2918 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o)
    (S : M.Sub ι) :
    T.rel (core_arithmetic_prop_lem_2 b n E S) (b.IsPolynomialRingsExistsPred102 S) ≠ ⊤ ∧ T.convexMeasureDef_562 (b.IsPolynomialRingsExistsPred102 S) n = (T.rel (core_arithmetic_prop_lem_2 b n E S) (b.IsPolynomialRingsExistsPred102 S)).toReal := by
  refine ⟨core_arithmetic_ne_lem_196 b S, ?_⟩
  rw [Closed2.convex_measure_eq_lem_3988 (b.pure S).1 hn h_le_hyp_6690]
  exact PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_ne_lem_10 (core_arithmetic_le_lem_1096 b hE hon S)

end AnalyticZeroFree.Field.CoreArithmeticNs2854
