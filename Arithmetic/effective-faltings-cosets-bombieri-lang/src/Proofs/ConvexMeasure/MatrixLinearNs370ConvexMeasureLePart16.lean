module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleNs10
import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticNs32
import Proofs.CombinatoricsGraph.MatrixLinearNs370CardLe286
import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmetic68
import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

omit [Infinite K] in
theorem CoreArithmeticNs3906.convex_measure_le_lem_848 (S : CoreArithmeticNs3906 M) : ∃ S' : ConvexMeasureNs906 M, S'.toCoreArithmeticNs3906 = S := by
  obtain ⟨ρ, hu, core_arithmetic_eq_lem_15176, ht⟩ := S.core_arithmetic_exists_of_abs_lem
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (core_arithmetic_eq_lem_15176 β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem CoreArithmeticNs3906.convex_measure_exists_lem_116 (S : CoreArithmeticNs3906 M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ), S.CoreArithmeticNs50 O ∧
    ConvexMeasureNs826.matrixLinearDef_900 O ≤ ε ∧ S.toCoreArithmeticNs506.suppSumProdDef n ≤ O ∧ S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.combinatorics_graph_exists_lem_54 hε
  exact ⟨S.computable_eq_lem_18 N, N, S.combinatorics_graph_le_lem_2362 N, hN, S.combinatorics_graph_le_lem_390 N, S.combinatorics_graph_le_lem_1110 N⟩
namespace ConvexMeasureNs906
variable (S : ConvexMeasureNs906 M)
omit [Infinite K]
theorem convex_measure_mem_lem_422 {T : M.Sub Unit} (h : S.CoreArithmeticNs50 T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (detDef_2 (A := K)) ∪ Set.range detDef_8) :=
    convex_measure_prop_lem_494 (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.sum_mem_fld_6 α ▸ h.core_arithmetic_eq_lem_13484 α
    · exact S.sum_mem_fld_2 β ▸ h.core_arithmetic_eq_lem_5218 β
  | one => simpa using Stab.mvpoly_poly_eq_lem T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.core_arithmetic_eq_lem_90
theorem convex_measure_eq_lem_1784 : S.mvpoly_poly_weighted_homog_le_lem_2 (0 : K) = S.toCoreArithmeticNs506.convexMeasureDef_8 :=
  convex_measure_eq_lem_4248 fun _ => ((S.sum_mem_fld_6 0).trans S.combinatorics_graph_prop_lem_512.convex_measure_eq_lem_6856).symm ▸ Stab.mvpoly_poly_eq_lem _
theorem convex_measure_eq_lem_4658 : S.mvpoly_poly_weighted_homog_le_lem_2 OnePoint.infty = S.toCoreArithmeticNs506.w' := by
  have hu : ∀ α, S.ρ (detDef_2 α) = S.sumDef_606 α := fun α => Units.ext (S.sum_mem_fld_6 α)
  have core_arithmetic_eq_lem_15176 : ∀ β, S.ρ (detDef_8 β) = S.polynomial_rings_eq_lem_2610 β := fun β => Units.ext (S.sum_mem_fld_2 β)
  have e : S.ρ (detDef_18 OnePoint.infty) = convexMeasureDef_324 S.sumDef_606 S.polynomial_rings_eq_lem_2610 1 := by simp only [matrix_eq_zero_lem_8, convexMeasureDef_324, map_mul, hu, core_arithmetic_eq_lem_15176]
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [mvpoly_poly_weighted_homog_le_lem_2, convex_measure_eq_lem_3418, e]
  exact congrFun (S.core_arithmetic_ne_zero_lem_620 one_ne_zero) _
theorem convex_measure_eq_lem_6986 (a : ℝ) : (S.mvpoly_poly_weighted_homog_le_lem_2 (1 : K)).step a = (S.toCoreArithmeticNs506.suppSumProdDef ⌈a - 1 / 2⌉).matrixLinearDef_58 (S.u 1) := by
  rw [mvpoly_poly_weighted_homog_le_lem_2, convex_measure_eq_lem_3418, ← S.sum_mem_fld_6]
  rfl
theorem convex_measure_eq_lem_2406 (g : SpecialLinearGroup (Fin 2) K) : convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.convexMeasureDef_8 = S.mvpoly_poly_weighted_homog_le_lem_2 (artin_galois_eq_lem_56 (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := convex_measure_exists_lem_400 _ (matrix_exists_lem_72 g)
  have fix : convexMeasureDef_570 (S.ρ (detDef_24 t * detDef_8 β)) S.toCoreArithmeticNs506.convexMeasureDef_8 = S.toCoreArithmeticNs506.convexMeasureDef_8 := convex_measure_eq_lem_4248 fun a => by
    rw [map_mul, Units.val_mul, S.sum_mem_fld, S.sum_mem_fld_2]
    exact (S.toCoreArithmeticNs506.core_arithmetic_eq_lem_21102 _ _).mul ((S.abs_eq_lem_1438 β).artin_galois_exists_of_submodule_lem _)
  rw [mvpoly_poly_weighted_homog_le_lem_2, ← congrArg (convexMeasureDef_570 (S.ρ (detDef_18 _))) fix, ← convex_measure_eq_lem_4206, ← map_mul, ← e, mul_inv_cancel_left]
private theorem core_arithmetic_le_lem_1182 {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.mvpoly_poly_weighted_homog_le_lem_2 s = convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.convexMeasureDef_8 ∧ S.mvpoly_poly_weighted_homog_le_lem_2 s' = convexMeasureDef_570 (S.ρ g) S.toCoreArithmeticNs506.w' := by
  obtain ⟨g, rfl, rfl⟩ := core_arithmetic_eq_lem_12270 h
  refine ⟨g, (S.convex_measure_eq_lem_2406 g).symm, ?_⟩
  have e := S.convex_measure_eq_lem_2406 (g * detDef_18 OnePoint.infty)
  rw [map_mul, convex_measure_eq_lem_4206, ← mvpoly_poly_weighted_homog_le_lem_2, S.convex_measure_eq_lem_4658] at e
  simpa [core_arithmetic_eq_lem_9638, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem convex_measure_eq_lem_6580 {s s' : OnePoint K} (h : s ≠ s') : FilteredRingGrading.ConvexMeasureShiftNs (S.mvpoly_poly_weighted_homog_le_lem_2 s) (S.mvpoly_poly_weighted_homog_le_lem_2 s') := by
  obtain ⟨g, e, e'⟩ := S.core_arithmetic_le_lem_1182 h
  rw [e, e']
  exact core_arithmetic_eq_lem_17006 _ S.toCoreArithmeticNs506.convex_measure_ne_lem_58
theorem convex_measure_prop_lem_718 {T : M.Sub Unit} (hT : S.CoreArithmeticNs50 T) {s s' : OnePoint K} (h : s ≠ s') :
    FilteredRingGrading.ConvexMeasureShiftNs2 (S.mvpoly_poly_weighted_homog_le_lem_2 s) (S.mvpoly_poly_weighted_homog_le_lem_2 s') T := by
  obtain ⟨g, e, e'⟩ := S.core_arithmetic_le_lem_1182 h
  rw [e, e']
  exact core_arithmetic_prop_lem_2748 (S.convex_measure_mem_lem_422 hT g) ((S.toCoreArithmeticNs506.convex_measure_iff_lem_22 T).2 hT.1)
theorem convex_measure_eq_lem_2444 {O : M.Sub Unit} (hO : S.CoreArithmeticNs50 O) {n : ℕ} (h₁ : S.toCoreArithmeticNs506.suppSumProdDef n ≤ O) (h₂ : S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-n) ≤ O) :
    ∃ S' : ConvexMeasureNs906 (cont_measurable_norm_eq_lem ⊤ O le_top), S'.toCoreArithmeticNs506.ConvexMeasureCalculusNs n ∧ (∀ s, S'.mvpoly_poly_weighted_homog_le_lem_2 s = poly_coeff_mem_lem_8 ⊤ O le_top (S.mvpoly_poly_weighted_homog_le_lem_2 s)) ∧
      ∀ T, S.CoreArithmeticNs50 T → S'.CoreArithmeticNs50 (tensor_liouville_le_lem_2 ⊤ O le_top Unit T) :=
  ⟨S.coreArithmeticDef_68 hO (S.convex_measure_mem_lem_422 hO), S.toCoreArithmeticNs506.abs_eq_lem_424 hO.1 h₁ h₂, S.core_arithmetic_eq_lem_7484 hO _, fun _ => hO.coreArithmeticDef_68⟩
end ConvexMeasureNs906
end PlacedTensorLiouville.MatrixLinearNs370
