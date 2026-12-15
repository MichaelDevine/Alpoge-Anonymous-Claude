module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

variable {Γ Θ witt_fld : Type} [Fintype Γ] [Fintype Θ] [Fintype witt_fld]

private theorem convex_measure_eq_lem_886 (Z : towerBound → Γ) (c : ℝ≥0) (z : w.A.M.F) : absDef_484 Z (c • z) = c • absDef_484 Z z := by
  have hp := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 z
  have hp1 : ConvexMeasureConeNs2 Z (absDef_484 Z z) := hp.1
  have hp2 : tensorLiouvilleDef_126 z (absDef_484 Z z) = norm_integral_eq_of_measurable_lem (absDef_484 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, ConvexMeasureConeNs2 Z u → tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (absDef_484 Z z) u := fun u hu => hp.2.2.1 u hu
  refine CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 ((closed_abs_eq_lem_2 Z).1.smul c _ hp1)
    (fun v core_arithmetic_eq_lem_15176 => ?_) ?_
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_1146]
    exact mul_le_mul_of_nonneg_left (hp3 v core_arithmetic_eq_lem_15176) (NNReal.coe_nonneg c)
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_le_lem_1476, hp2]
    exact le_of_eq (by ring)

private theorem convex_measure_eq_lem_2706 {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {u : w.A.M.F} (hu : ConvexMeasureConeNs2 X u) (θ c : ℝ≥0) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (c * θ) (c • u) = c • core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ u := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have hcu : ConvexMeasureConeNs2 X (c • u) := (closed_abs_eq_lem_2 X).1.smul c _ hu
  rw [abs_le_lem_1736 hB hcu (c * θ), abs_le_lem_1736 hB hu θ, mul_smul, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, convex_measure_eq_lem_886]

private theorem convex_measure_eq_lem_3850 (θ : ℝ≥0) {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {v : w.A.M.F} (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 X v) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (v ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) = v := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have h_mem_hyp_1680 : ConvexMeasureConeNs2 X (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := (closed_abs_eq_lem_2 X).1.smul θ _ (convex_measure_eq_lem_6708 hX.1)
  have hu : ConvexMeasureConeNs2 X (v ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := (closed_abs_eq_lem_2 X).1.box _ core_arithmetic_eq_lem_15176 _ h_mem_hyp_1680
  rw [abs_le_lem_1736 hB hu θ, ← WittSubspaceNs122.Is.top (W := w.A.toConvexMeasureNs210) hB]
  have complex_analytic_eq_lem_858 : B.top w.A.toConvexMeasureNs210 ⊞₂ B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 = 0 := WittSubspaceNs122.matrix_linear_eq_lem_3368 B
  have hp : ConvexMeasureNs1122 (B.top w.A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) v :=
    ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB core_arithmetic_eq_lem_15176)
  have h1 := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 complex_analytic_eq_lem_858 hp 0 θ).2
  rw [zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h1
  rw [h1]
  exact CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 X).1 (closed_abs_eq_lem_2 X).2 core_arithmetic_eq_lem_15176 (fun v _ => le_rfl) (convex_measure_eq_zero_lem_266 _).ge

private theorem convex_measure_eq_of_inj_lem_8 {φ : Γ → Θ} {ψ : Γ → witt_fld} (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : towerBound → Γ) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => φ (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ψ (X o)) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := by
  rw [← (convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) hI).1]
  exact convex_measure_eq_lem_5488
    (fun ω ω' e => by
      show (φ (X ω), ψ (X ω)) = (φ (X ω'), ψ (X ω'))
      rw [e])
    (fun ω ω' e => hinj e)

theorem convex_measure_eq_of_inj_lem_46 (ρ : ℝ≥0) {φ : Γ → Θ} {ψ : Γ → witt_fld} (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o)))
    {x x' : w.A.M.F} (hx : ConvexMeasureConeNs2 (fun o => φ (X o)) x) (hx' : ConvexMeasureConeNs2 (fun o => ψ (X o)) x') (hm : x.integrable_integral_eq_of_tendsto_lem = 0)
    (hm' : x'.integrable_integral_eq_of_tendsto_lem = 0) (hy : y.Y X = x ⊞₂ x') : (ideal_exists_lem ρ φ ψ y).Y X = y.Y X := by
  have IsConvexMeasureExistsPred82 := hI.1
  have hZ' := hI.2.1
  have hF : ConvexMeasureConeNs2 (fun o => φ (X o)) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) :=
    (closed_abs_eq_lem_2 _).1.smul ρ _ (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82)
  have hF' : ConvexMeasureConeNs2 (fun o => ψ (X o)) (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ψ (X o)) :=
    (closed_abs_eq_lem_2 _).1.smul ρ _ (convex_measure_eq_lem_6708 hZ')
  have polynomial_rings_exists_lem_126 : ConvexMeasureConeNs14 (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) :=
    (convex_measure_mem_lem_406 w.A.prod (convex_measure_eq_zero_lem_636 _ IsConvexMeasureExistsPred82)).smul ρ
  have hnx : ConvexMeasureConeNs14 x := convex_measure_mem_lem_406 w.A.prod hm
  have h_step_hyp_7104 : ConvexMeasureConeNs14 (x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) :=
    convex_measure_mem_lem_406 w.A.prod (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hm, polynomial_rings_exists_lem_126.integrable_integral_eq_of_tendsto_lem, add_zero])
  have core_arithmetic_le_lem_1142 : ConvexMeasureConeNs14 (0 : w.A.M.F) := convex_measure_mem_lem_406 w.A.prod convex_measure_eq_zero_lem_180
  have h_step_hyp_35334 : ConvexMeasureConeNs14 ((x ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) ⊞₂ 0) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852]; exact h_step_hyp_7104
  have e1 := (convex_measure_eq_lem_7626 hI hnx polynomial_rings_exists_lem_126 h_step_hyp_7104 hx hF hx' (closed_abs_eq_lem_2 _).1.zero).2.2
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at e1
  have e2 := (convex_measure_eq_lem_7626 hI h_step_hyp_7104 core_arithmetic_le_lem_1142 h_step_hyp_35334 ((closed_abs_eq_lem_2 _).1.box _ hx _ hF) (closed_abs_eq_lem_2 _).1.zero hx'
    hF').2.2
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_2438, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at e2
  have matrix_linear_eq_lem_9940 := (convex_measure_eq_lem_7626 hI hnx polynomial_rings_exists_lem_126 h_step_hyp_7104 hx hF hx' hF').2.2
  have core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 X (x ⊞₂ x') := by rw [← hy]; exact y.fix X hX
  show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 ρ ((y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) ⊞₂
    ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ψ (X o)) = y.Y X
  rw [hy, e1, e2, ← matrix_linear_eq_lem_9940, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, convex_measure_eq_of_inj_lem_8 hinj X hI]
  exact convex_measure_eq_lem_3850 ρ hX core_arithmetic_eq_lem_15176

theorem convex_measure_eq_zero_of_inj_lem (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → witt_fld) (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    (ideal_exists_lem ρ φ ψ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)).Y X = 0 := by
  show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 ρ (((0 : w.A.M.F) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) ⊞₂
    ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ψ (X o)) = 0
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_2438, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, convex_measure_eq_of_inj_lem_8 hinj X hI]
  have h := convex_measure_eq_lem_3850 ρ hX ((closed_abs_eq_lem_2 X).1.zero : ConvexMeasureConeNs2 X (0 : w.A.M.F))
  rwa [CoreArithmeticNs3666.convex_measure_eq_lem_2438] at h

theorem convex_measure_le_of_inj_lem (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → witt_fld) (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    norm_integral_eq_of_measurable_lem ((ideal_exists_lem ρ φ ψ y).Y X) ≤ norm_integral_eq_of_measurable_lem (y.Y X) := by
  set a := ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)
  set b := ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ψ (X o)
  have hu : ConvexMeasureConeNs2 X ((y.Y X ⊞₂ a) ⊞₂ b) := (convex_measure_prop_lem_130 ρ ψ (convex_measure_prop_lem_130 ρ φ y)).fix X hX
  have hu0 : ConvexMeasureConeNs2 X (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) := (convex_measure_prop_lem_130 ρ ψ (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ))).fix X hX
  have h0 : core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 ρ (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) = 0 := convex_measure_eq_zero_of_inj_lem ρ φ ψ hinj X hX hI
  have hl := convex_measure_le_lem_2350 (W := w.A.toConvexMeasureNs210) (hu.convex_measure_eq_lem_7594 hX.1) (hu0.convex_measure_eq_lem_7594 hX.1) ρ
  rw [h0] at hl
  have core_arithmetic_eq_lem_3242 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (y.Y X ⊞₂ a) b ((0 : w.A.M.F) ⊞₂ a) b
  have has_deriv_eq_lem_62 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (y.Y X) a 0 a
  rw [dist_self, add_zero] at core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62
  exact hl.trans (core_arithmetic_eq_lem_3242.trans has_deriv_eq_lem_62)

theorem convex_measure_eq_lem_4534 (ρ c : ℝ≥0) (hc : 0 < c) (φ : Γ → Θ) (ψ : Γ → witt_fld) (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ)
    (hX : MatrixLinearNs1134 X) : (ideal_exists_lem (c * ρ) φ ψ (y.smul c)).Y X = c • (ideal_exists_lem ρ φ ψ y).Y X := by
  show core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (c * ρ) ((c • y.Y X ⊞₂ (c * ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) ⊞₂
      (c * ρ) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ψ (X o)) =
    c • core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 ρ ((y.Y X ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => φ (X o)) ⊞₂
      ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => ψ (X o))
  rw [mul_smul, mul_smul, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054]
  exact convex_measure_eq_lem_2706 hX ((convex_measure_prop_lem_130 ρ ψ (convex_measure_prop_lem_130 ρ φ y)).fix X hX) ρ c

end PolynomialRingsNs52

end ArtinDedekindLSeries
