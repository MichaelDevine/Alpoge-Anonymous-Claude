module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
import Proofs.MatrixLinear.PlacedTensorLiouvilleClosed2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs950.ConvexMeasureNs2170.ConvexMeasureNs1698

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def convexMeasureDef_486 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (I : Finset CombinatoricsGraphNs16) : Sublattice (w.A.M.Sub Unit) where
  carrier := {U | CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F I) Unit U}
  supClosed' := fun _ ha _ hb => CoreArithmeticNs170.ConvexMeasureNs104.sup ha hb
  infClosed' := fun _ ha _ hb => CoreArithmeticNs170.ConvexMeasureNs104.inf ha hb

theorem convex_measure_prop_lem_1292 {𝒰 𝒰' : Set (w.A.M.Sub Unit)} (h : 𝒰 ⊆ 𝒰') {ι : Type} [Fintype ι]
    {S : w.A.M.Sub ι} (hS : CoreArithmeticNs170.ConvexMeasureNs104 𝒰 ι S) : CoreArithmeticNs170.ConvexMeasureNs104 𝒰' ι S := by
  induction hS with
  | gen hU => exact CoreArithmeticNs170.ConvexMeasureNs104.gen (h hU)
  | bot ι => exact CoreArithmeticNs170.ConvexMeasureNs104.bot ι
  | inf _ _ ih₁ ih₂ => exact CoreArithmeticNs170.ConvexMeasureNs104.inf ih₁ ih₂
  | sup _ _ ih₁ ih₂ => exact CoreArithmeticNs170.ConvexMeasureNs104.sup ih₁ ih₂
  | map t _ ih => exact CoreArithmeticNs170.ConvexMeasureNs104.map t ih
  | comap t _ ih => exact CoreArithmeticNs170.ConvexMeasureNs104.comap t ih

theorem convex_measure_subset_lem_36 {I I' : Finset CombinatoricsGraphNs16} (h : I ⊆ I') :
    convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F I ⊆ convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F I' :=
  fun _ ⟨x, a, hq, hon, hU⟩ => ⟨x, a, hq, hon.convex_measure_eq_lem_60 h, hU⟩

theorem exp_integral_eq_of_disjoint_lem {I I' : Finset CombinatoricsGraphNs16} (hd : Disjoint I I') {y z : w.A.M.F}
    (hy : ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F I) Unit (y.step a))
    (hz : ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F I') Unit (z.step a)) (s : ℝ) :
    ∫ t, Real.exp (s * t) ∂(y ⊞₂ z).schemes_curves_eq_lem_2 = (∫ t, Real.exp (s * t) ∂y.schemes_curves_eq_lem_2) * ∫ t, Real.exp (s * t) ∂z.schemes_curves_eq_lem_2 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have h2 := ConvexMeasureNs826.Indep.measurable_eq_lem_184 (ConvexMeasureNs808.mvpoly_poly_val_le_lem w.A.prod hd) (CoreArithmeticNs170.abs_eq_lem_342 _) (CoreArithmeticNs170.abs_eq_lem_342 _) hm
    hy hz hy hz
  have := FilteredRingGrading.convex_measure_ne_zero_lem_198 hm y y
  have := FilteredRingGrading.convex_measure_ne_zero_lem_198 hm z z
  have h_step_hyp_28838 : (y ⊞₂ z).schemes_curves_eq_lem_2 = ((FilteredRingGrading.complex_analytic_eq_lem_698 y y).prod (FilteredRingGrading.complex_analytic_eq_lem_698 z z)).map fun p => p.1.1 + p.2.1 := by
    rw [FilteredRingGrading.schemes_curves_eq_lem_2, h2, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have matrix_linear_eq_lem_7668 := integral_prod_mul (μ := FilteredRingGrading.complex_analytic_eq_lem_698 y y) (ν := FilteredRingGrading.complex_analytic_eq_lem_698 z z)
    (fun q : ℝ × ℝ => Real.exp (s * q.1)) (fun q : ℝ × ℝ => Real.exp (s * q.1))
  simp only at matrix_linear_eq_lem_7668
  rw [h_step_hyp_28838, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_add, Real.exp_add]
  rw [matrix_linear_eq_lem_7668]
  simp only [FilteredRingGrading.schemes_curves_eq_lem_2]
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]

theorem exp_integral_prop_of_disjoint_lem {N : ℕ} {J : Fin N → Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : Pairwise fun i j => Disjoint (J i) (J j))
    {u : Fin N → w.A.M.F} (hu : ∀ i, w.A.ConvexMeasureReductionNs2 (u i))
    (hw : ∀ i a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F (J i)) Unit ((u i).step a)) (s : ℝ) :
    ∀ l : List (Fin N), l.Nodup →
      (∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (convexMeasureDef_138 ConvexMeasureNs406.CombinatoricsGraphNs34 w.A.F (l.toFinset.biUnion J)) Unit
        (((l.map u).foldr (· ⊞₂ ·) 0).step a)) ∧
      w.A.ConvexMeasureReductionNs2 ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      ∫ t, Real.exp (s * t) ∂((l.map u).foldr (· ⊞₂ ·) 0).schemes_curves_eq_lem_2 =
        (l.map fun i => ∫ t, Real.exp (s * t) ∂(u i).schemes_curves_eq_lem_2).prod := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun a => ?_, MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, ?_⟩
    · simp only [List.map_nil, List.foldr_nil, FilteredRingGrading.convex_measure_ne_zero_lem_168]
      split_ifs
      · have h0 : (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (0 : Matrix Unit Unit ℚ) (⊥ : w.A.M.Sub Unit) : w.A.M.Sub Unit) = ⊤ :=
          CoreArithmeticNs170.Sub.matrix_abs_lt_lem _
        exact h0 ▸ CoreArithmeticNs170.ConvexMeasureNs104.comap (0 : Matrix Unit Unit ℚ) (CoreArithmeticNs170.ConvexMeasureNs104.bot Unit)
      · exact CoreArithmeticNs170.ConvexMeasureNs104.bot Unit
    · simp only [List.map_nil, List.foldr_nil, List.prod_nil]
      rw [FilteredRingGrading.schemes_curves_eq_lem_2, FilteredRingGrading.convex_measure_le_lem_2218 (convex_measure_eq_lem_2252 w.A), integral_map (by fun_prop) (by fun_prop),
        integral_dirac]
      simp
  | cons a l ih =>
    intro hnd
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ih2, ih3⟩ := ih hl
    have hd : Disjoint (J a) (l.toFinset.biUnion J) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact matrix_eq_zero_lem_168 (by rintro rfl; exact ha (List.mem_toFinset.mp hi))
    simp only [List.map_cons, List.foldr_cons, List.prod_cons, List.toFinset_cons, Finset.biUnion_insert]
    refine ⟨fun b => ?_, MatrixLinearNs110.ConvexMeasureReductionNs2.box (hu a) ih2, ?_⟩
    · exact (FilteredRingGrading.convex_measure_le_lem_1578 (fun _ => (0 : ℝ)) (convexMeasureDef_486 w (J a ∪ l.toFinset.biUnion J)) rfl
        (fun _ _ _ _ => le_rfl) (hu a).1 ih2.1
        (fun c => convex_measure_prop_lem_1292 (convex_measure_subset_lem_36 Finset.subset_union_left) (hw a c))
        (fun c => convex_measure_prop_lem_1292 (convex_measure_subset_lem_36 Finset.subset_union_right) (ih1 c))).2 b
    · rw [exp_integral_eq_of_disjoint_lem hd (hw a) ih1 s, ih3]

end ArtinDedekindLSeries.ConvexMeasureNs950.ConvexMeasureNs2170.ConvexMeasureNs1698
