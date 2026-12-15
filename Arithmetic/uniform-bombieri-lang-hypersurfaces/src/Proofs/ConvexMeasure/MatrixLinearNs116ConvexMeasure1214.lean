import Proofs.PolynomialRings.MatrixLinearNs116PolynomialRingsNe

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace PolynomialRingsNs560

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X (n + 1)} {a : Space2 (n + 1)}

theorem convex_measure_prop_lem_1214 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) :
    (U.slice a).ComplexAnalyticNs154 f := by
  refine ((sh n X _ (polynomial_rings_eq_lem_936 sh hU ha)).2.2.2.2.1 f).2 fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (polynomial_rings_iff_lem_272 U a x).1 hx
  obtain ⟨r, hr, σ, hσ, e⟩ := convex_measure_exists_lem_188 sh hU hxU
  refine ⟨_, _, polynomial_rings_prop_lem_938 U a hσ, ?_, ?_, ?_⟩
  · rw [mem_preimage, hx']
    exact mem_ball_self hr
  · rw [Function.comp_apply, hx', e]
  · exact (hf _ _ hσ).comp (diff_eq_lem_8 a).differentiableOn fun _ hz => hz

theorem convex_measure_prop_lem_1424 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.MatrixLinearNs1264 f) :
    (U.slice a).MatrixLinearNs1264 f := by
  obtain ⟨b, C, hC, h⟩ := (mvpoly_poly_tot_deg_exists_lem_40 hf).exists
  obtain ⟨K, hK, hle⟩ := norm_sum_exists_lem_10 a
  refine polynomial_rings_prop_of_mvpoly_poly_lem_1110 (convex_measure_prop_lem_1214 sh hU ha hf.1) (a := b) (m := b * (U.Δ.totalDegree + 1))
    (C := C * K ^ (b * (U.Δ.totalDegree + 1))) fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (polynomial_rings_iff_lem_272 U a x).1 hx
  rw [mvpoly_poly_sum_eq_lem_36, hx', mul_assoc, ← mul_pow]
  refine (h x hxU).trans ?_
  have := hle ((U.slice a).p x)
  rw [hx'] at this
  gcongr
  exact (cont_lt_lem_10 _).le

theorem convex_measure_prop_lem_320 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (hB : U.MatrixLinearNs220 B) :
    (U.slice a).MatrixLinearNs220 B := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, W, fun i => convex_measure_prop_lem_1424 sh hU ha (hW i), fun x hx => h x hx.1⟩

omit [TopologicalSpace X] in
theorem convex_measure_eq_lem_2426 : (U.slice a).Le U.α (U.slice a).α := by
  obtain ⟨K, hK, hle⟩ := norm_sum_exists_lem_10 a
  refine ⟨Real.log K, fun x hx => ?_⟩
  have := hle ((U.slice a).p x)
  rw [((polynomial_rings_iff_lem_272 U a x).1 hx).2] at this
  rw [MatrixLinearNs626.α, MatrixLinearNs626.α, add_comm _ (Real.log K),
    ← Real.log_mul (one_pos.trans_le hK).ne' (cont_lt_lem_10 _).ne']
  exact Real.log_le_log (cont_lt_lem_10 _) this

omit [TopologicalSpace X] in
theorem convex_measure_eq_lem_3450 : (U.slice a).Le (U.slice a).α U.α := by
  refine ⟨0, fun x hx => ?_⟩
  have := polynomial_rings_exists_lem_524 a ((U.slice a).p x)
  rw [((polynomial_rings_iff_lem_272 U a x).1 hx).2] at this
  rw [add_zero]
  exact Real.log_le_log (cont_lt_lem_10 _) (by linarith)

end PolynomialRingsNs560

end Arithmetic2.MilnorWood.MatrixLinearNs116
