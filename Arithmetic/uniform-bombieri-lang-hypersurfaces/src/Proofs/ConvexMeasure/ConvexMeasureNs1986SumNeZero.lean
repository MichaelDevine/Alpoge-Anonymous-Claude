import Proofs.ConvexMeasure.ConvexMeasureNs1986NcardSumMem
import Proofs.PolynomialRings.ConvexMeasureNs1986LogNormEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1986
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1}

omit [TopologicalSpace X] in
theorem sum_ne_zero_lem_24 {r : ℕ} (W : Fin r → X → ℂ) {F : Set X} (hF : F.Finite)
    (hW : ∀ x ∈ F, 0 < cont_measurable_norm_eq_lem W x) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ j, c j * W j x ≠ 0 := by
  have := hF.to_subtype
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun (x : F) (j : Fin r) => W j x)
    fun x hx => (hW x x.2).ne' ((lin_indep_iff_lem_6 _).2 hx)
  refine ⟨fun j => l fun i => if j = i then 1 else 0, fun x hx => ?_⟩
  have h := hl ⟨x, hx⟩
  rw [LinearMap.pi_apply_eq_sum_univ] at h
  simpa only [smul_eq_mul, mul_comm] using h

private theorem norm_sum_le_lem_42 {r : ℕ} (c v : Fin r → ℂ) : ‖∑ j, c j * v j‖ ^ 2 ≤ matrixNormSumDef c * matrixNormSumDef v := by
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖c j‖) fun j => ‖v j‖)
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp only [norm_mul])) 2

theorem convex_measure_le_lem_3414 (sh : IsMvpolyPolyDerivNeZeroPred) (mvpolyPolyDef_182 : IsMvpolyPolyProdExistsPred2) (hC : C.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ} (hB : C.MatrixLinearNs220 B)
    {δ : ℝ} (h : C.IsMvpolyPolyLogExistsPred16 B δ) : 0 ≤ δ := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨ξ, hξ⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hC.1
  rw [← PolynomialRingsNs84.mvpoly_poly_abs_ne_zero_lem_20 ξ] at hξ
  obtain ⟨c, hc⟩ := sum_ne_zero_lem_24 W (hC.2.2.2 fun _ => ξ 0) fun x hx => (hB x hx.1).1
  have hw : C.MatrixLinearNs1264 fun x => ∑ j, c j * W j x :=
    sum_eq_lem_1558 fun j _ => polynomial_rings_eq_lem_1782 (polynomial_rings_eq_lem_2060 _) (hW j)
  obtain ⟨IsPolyCoeffNatDegLePred6, hT⟩ := log_norm_exists_of_mvpoly_poly_lem sh mvpolyPolyDef_182 hC hw hξ hc
  refine convex_measure_le_lem_3986 sh hC IsPolyCoeffNatDegLePred6 h hT (c := Real.log (1 + matrixNormSumDef c)) fun z hz x hx => ?_
  have coeff_ne_zero_of_val_lem : ∑ j, c j * W j x ≠ 0 := fun h0 => hz ⟨x, hx, h0⟩
  obtain ⟨hpos, h_ne_zero_hyp_872⟩ := hB x hx.1
  rw [h_ne_zero_hyp_872, ← Real.log_mul hpos.ne' (cont_lt_lem_10 c).ne']
  refine Real.log_le_log (pow_pos (norm_pos_iff.2 coeff_ne_zero_of_val_lem) 2) ((norm_sum_le_lem_42 c _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpos.le

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs1986
