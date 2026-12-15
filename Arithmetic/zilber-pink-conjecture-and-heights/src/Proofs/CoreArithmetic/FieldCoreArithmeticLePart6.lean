module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart7
public import Proofs.CoreArithmetic.CoreArithmeticNs926MatrixMatrixLePart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace CoreArithmeticNs3238

theorem core_arithmetic_le_lem_2702 (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ] (A A' : T.Sub ι) (C C' : T.Sub κ) :
    T.rel (A.convex_measure_eq_lem_4092 C) (A'.convex_measure_eq_lem_4092 C') ≤ T.rel A A' + T.rel C C' := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700]
  refine (core_arithmetic_le_lem_4462 _ _ _).trans (add_le_add ?_ ?_)
  · exact (core_arithmetic_le_lem_4302 inf_le_left _).trans (CoreArithmeticNs3730.matrix_linear_le_of_matrix_lem_42 _ _ _ _)
  · exact (core_arithmetic_le_lem_4302 inf_le_right _).trans (CoreArithmeticNs3730.matrix_linear_le_of_matrix_lem_42 _ _ _ _)

open Classical in
theorem core_arithmetic_eq_lem_14760 {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (h_ne_hyp_174 : CoreArithmeticStableNs T ω f) (B : MatrixLinearNs1482 T ω f)
    (ι κ : Type) [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).convex_measure_eq_lem_4092 (B.u κ)).map (matrixDef_788 (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← h_ne_hyp_174.matrix_linear_eq_lem_8206 B (ι ⊕ κ), CoreArithmeticNs926.matrix_eq_lem_128, h_ne_hyp_174.prop_fld_1868, h_ne_hyp_174.matrix_linear_eq_lem_8206, h_ne_hyp_174.matrix_linear_eq_lem_8206]

end CoreArithmeticNs3238

namespace CoreArithmeticNs994
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_hyp_174 : CoreArithmeticStableNs T ω f} {B : MatrixLinearNs1482 T ω f}

theorem core_arithmetic_mem_lem_826 {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι, ∀ S' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B κ,
    S.convex_measure_eq_lem_4092 S' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B (ι ⊕ κ) := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_ne_hyp_174.prop_fld_1868]
  · exact T.matrix_mem_fld_2 _ _ (T.prop_fld_1370 _ hS.1 _ hS'.1)
  · have h := hS.2.add hS'.2
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
    dsimp only
    rw [CoreArithmeticNs3238.core_arithmetic_eq_lem_14760 h_ne_hyp_174 B ι κ, Closed2.convex_measure_eq_of_matrix_lem_154 _ _ (T.prop_fld_1370 _ B.core_arithmetic_mem_lem_318 _ B.core_arithmetic_mem_lem_318),
      Closed2.convex_measure_eq_lem_2482 _ B.core_arithmetic_mem_lem_318 B.core_arithmetic_mem_lem_318]
    exact (CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _).trans (CoreArithmeticNs3238.core_arithmetic_le_lem_2702 T _ _ _ _)

theorem core_arithmetic_mem_lem_252 {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ matrixLinearDef_298 h_ne_hyp_174 B ι, ∀ A' ∈ matrixLinearDef_298 h_ne_hyp_174 B κ,
    A.convex_measure_eq_lem_4092 A' ∈ matrixLinearDef_298 h_ne_hyp_174 B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨core_arithmetic_mem_lem_826 A hA.1 A' hA'.1, ?_⟩
  rw [h_ne_hyp_174.prop_fld_1868, CoreArithmeticNs3238.core_arithmetic_eq_lem_14760 h_ne_hyp_174 B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((CoreArithmeticNs3730.convex_measure_le_of_mono_lem _ _ _ _).trans (CoreArithmeticNs3238.core_arithmetic_le_lem_2702 T _ _ _ _))

end CoreArithmeticNs994

end AnalyticZeroFree.Field
