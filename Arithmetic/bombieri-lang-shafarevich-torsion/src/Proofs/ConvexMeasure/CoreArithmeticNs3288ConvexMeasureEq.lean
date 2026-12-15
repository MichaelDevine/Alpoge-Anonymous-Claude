module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleContAbsIntegral
import Proofs.ConvexMeasure.ConvexMeasureNs140ContEq132
import Proofs.ConvexMeasure.ConvexMeasureNs1274IntegrableAbsIntegral
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableIntegralEq

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3288
open CoreArithmeticNs3666
universe u

theorem convex_measure_eq_lem_194 (p q r : ℝ) : (convexMeasureDef_62 p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [convexMeasureDef_62, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl

theorem integral_eq_lem_420 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} (hm : M.mass_2 = 1) (y : M.F) {y' : M.F}
    (h0 : y'.integrable_integral_eq_of_tendsto_lem = 0) (ϑ : ℝ) :
    diff_matrix_det_eq_lem (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂FilteredRingGrading.complex_analytic_eq_lem_698 y y' := by
  have snd := FilteredRingGrading.integrable_eq_lem_126 y y'
  have IsMatrixLinearLtPred32 : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (FilteredRingGrading.complex_analytic_eq_lem_698 y y') := snd.add (integrable_const ϑ)
  have matrixLinearDef_792 : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (FilteredRingGrading.complex_analytic_eq_lem_698 y y') :=
    ConvexMeasureNs1162.integrable_measurable_integral_eq_lem ((FilteredRingGrading.integrable_eq_lem_210 y y').sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [integral_eq_lem_304 hm, split]
  rw [integral_add IsMatrixLinearLtPred32 matrixLinearDef_792, integral_add snd (integrable_const ϑ), ← FilteredRingGrading.integrable_integral_eq_lem_28, h0, integral_const,
    FilteredRingGrading.measurable_eq_lem_174, ConvexMeasureNs826.sum_mem_lem_2074, hm, one_smul, zero_add]

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {Q : ConvexMeasureNs406 N → Prop}
  {F : ConvexMeasureNs406 N → M.F} (h : ConvexMeasureNs454 Q F) {I : Finset N} {x x' : ConvexMeasureNs406 N}
include h

theorem convex_measure_exists_lem_120 (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    ∃ q r, FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x') = convexMeasureDef_62 x.norm q r ∧ ConvexMeasureNs406.integralDef_16 I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have cs := ConvexMeasureNs406.combinatorics_graph_le_lem_2886 hc.1 hc.2.1
  rw [← hc.1.combinatorics_graph_eq_lem, ← hc.2.1.combinatorics_graph_eq_lem] at cs
  obtain ⟨-, h₂, h₃⟩ := ConvexMeasureNs140.convex_measure_eq_lem_3848 (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.abs_iff_lem] at h₂ h₃
  refine ⟨_, _, FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => (convex_measure_eq_lem_5330 _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.combinatorics_graph_eq_lem h₂ (h₃.trans hc.2.1.combinatorics_graph_eq_lem) a b).symm, ?_⟩
  rw [ConvexMeasureNs406.combinatorics_graph_eq_lem_4506 hc.1 hc.2.1, ← hc.1.combinatorics_graph_eq_lem, ← hc.2.1.combinatorics_graph_eq_lem]
  linear_combination 2 * h₂ - h₃

theorem convex_measure_eq_lem_124 (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    dist (F x) (F x') = ConvexMeasureNs406.integralDef_16 I x x' := by
  obtain ⟨q, r, law, sq⟩ := convex_measure_exists_lem_120 h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [FilteredRingGrading.integral_eq_lem_174, law, integral_eq_lem_18, ← sq, ConvexMeasureNs406.integralDef_16]

theorem convex_measure_eq_lem_7112 (hx : Q x) (hI : x.ConvexMeasureNs1992 I) : (F x).schemes_curves_eq_lem_2 = (gaussianReal 0 1).map fun z => x.norm * z := by
  have self := hI.combinatorics_graph_prop_lem_1300 one_pos one_pos
  rw [ConvexMeasureNs406.convex_measure_eq_lem_7410] at self
  obtain ⟨q, r, law, -⟩ := convex_measure_exists_lem_120 h hx hx self
  rw [FilteredRingGrading.schemes_curves_eq_lem_2, law, convex_measure_eq_lem_194]

theorem integral_eq_lem_234 (hx : Q x) (hI : x.ConvexMeasureNs1992 I) : (F x).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_7112 h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem witt_subspace_eq_of_matrix_zmod_lem (hx : Q x) (hI : x.ConvexMeasureNs1992 I) : norm_integral_eq_of_measurable_lem (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) x.abs_iff_lem).1 ?_
  rw [FilteredRingGrading.integral_eq_lem_364, convex_measure_eq_lem_7112 h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem convex_measure_eq_lem_6322 (hx : Q x) (hI : x.ConvexMeasureNs1992 I) (b : ℝ) : ConvexMeasureNs826.matrixLinearDef_900 ((F x).step b) = IsAbsLePred54 x.norm b := by
  rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← FilteredRingGrading.convex_measure_eq_lem_1800, convex_measure_eq_lem_7112 h hx hI, ConvexMeasureNs1274.convex_measure_ne_zero_lem_102]

theorem integral_ne_zero_lem_4 (h₀ : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20) : F ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0 :=
  convex_measure_iff_lem_82.1 ((witt_subspace_eq_of_matrix_zmod_lem h h₀ (ConvexMeasureNs406.combinatorics_graph_prop_lem_654 (I := ∅))).trans ConvexMeasureNs406.abs_eq_zero_lem_434)

theorem integral_eq_lem_164 (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') : tensorLiouvilleDef_126 (F x) (F x') = ConvexMeasureNs406.integralDef_18 I x x' := by
  rw [tensorLiouvilleDef_126, witt_subspace_eq_of_matrix_zmod_lem h hx hc.1, witt_subspace_eq_of_matrix_zmod_lem h hx' hc.2.1, convex_measure_eq_lem_124 h hx hx' hc, ConvexMeasureNs406.combinatorics_graph_eq_lem_4506 hc.1 hc.2.1, hc.1.combinatorics_graph_eq_lem,
    hc.2.1.combinatorics_graph_eq_lem]
  ring

theorem convex_measure_eq_lem_3224 (hQ : CoreArithmeticModelNs6 Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.tensorLiouvilleDef_6 ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.combinatorics_graph_prop_lem_1300 pos one_pos
  have IsMatrixLePred24 := hI.abs_eq_lem_1332 pos one_pos
  rw [ConvexMeasureNs406.convex_measure_eq_lem_7410] at chain IsMatrixLePred24
  refine ConvexMeasureNs1274.convex_measure_eq_of_abs_lem_14 ?_ ?_
  · rw [witt_subspace_eq_of_matrix_zmod_lem h (hQ.scale hx pos) (hI.tensorLiouvilleDef_6 pos), witt_subspace_eq_of_matrix_zmod_lem h hx hI, (hQ.plus hx).combinatorics_graph_eq_lem_6066 pos]
  · rw [convex_measure_eq_lem_124 h (hQ.scale hx pos) hx chain, IsMatrixLePred24, witt_subspace_eq_of_matrix_zmod_lem h hx hI]

theorem convex_measure_eq_lem_3838 (hm : M.mass_2 = 1) (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') (ϑ : ℝ) :
    convexMeasureDef_412 F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := convex_measure_exists_lem_120 h hx hx' hc
  rw [← integral_eq_lem_142 sq, ← law, ← integral_eq_lem_420 hm _ (integral_eq_lem_234 h hx' hc.2.1), convex_measure_eq_lem_5310]
  simp only [WittSubspaceNs1120.mvpoly_poly_eq_lem_28, apply_ite F]

theorem convex_measure_eq_lem_676 {w y z : ConvexMeasureNs406 N} (hw : Q w) (hy : Q y) (hz : Q z) (wittSubspaceDef_1018 : ConvexMeasureNs406.CombinatoricsGraphNs962 I w y)
    (wz : ConvexMeasureNs406.CombinatoricsGraphNs962 I w z) (yz : ConvexMeasureNs406.CombinatoricsGraphNs962 I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.ConvexMeasureNs1992 I → ConvexMeasureNs406.integralDef_18 I w u = ϱ * ConvexMeasureNs406.integralDef_18 I z u + ConvexMeasureNs406.integralDef_18 I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have ww := add w wittSubspaceDef_1018.1
  have mvpolyPolyMvpolyDef_202 := add y wittSubspaceDef_1018.2.1
  have complexAnalyticDef_58 := add z wz.2.1
  rw [ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I z w, ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I y w] at ww
  rw [ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I y z] at complexAnalyticDef_58
  have box : norm_integral_eq_of_measurable_lem ((ϱ • F z) ⊞₂ F y) ^ 2 = ConvexMeasureNs406.integralDef_18 I w w := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, mul_pow, convex_measure_eq_lem_1146, witt_subspace_eq_of_matrix_zmod_lem h hz yz.2.1, witt_subspace_eq_of_matrix_zmod_lem h hy yz.1, integral_eq_lem_164 h hz hy yz.symm,
      yz.1.combinatorics_graph_eq_lem, yz.2.1.combinatorics_graph_eq_lem, ww, mvpolyPolyMvpolyDef_202, complexAnalyticDef_58]
    ring
  refine convex_measure_eq_lem_7478 (le_of_eq ((sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 ?_)) (le_of_eq ?_)
  · rw [box, witt_subspace_eq_of_matrix_zmod_lem h hw wittSubspaceDef_1018.1, wittSubspaceDef_1018.1.combinatorics_graph_eq_lem]
  · rw [box, convex_measure_eq_lem_5064, integral_eq_lem_164 h hw hz wz, integral_eq_lem_164 h hw hy wittSubspaceDef_1018, ww]

end PlacedTensorLiouville.CoreArithmeticNs3288
