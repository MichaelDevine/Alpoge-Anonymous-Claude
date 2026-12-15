import Proofs.PolynomialRings.ProjectiveVarietiesExpLePred14
import Proofs.ConvexMeasure.ConvexMeasureNs2130CoreArithmeticLe
set_option autoImplicit false

open Metric Filter Topology Arithmetic2.Hyperbolic

namespace ProjectiveVarieties

theorem ConvexMeasureNs2130.convex_measure_prop_lem_1428 (z : IsAbelianHeightsExistsPred226) {n : ℕ} (m : ℕ) {Z : CombinatoricsGraphNs30 n} {W : Space2 n × ℂ → ℝ} (h : ConvexMeasureNs1540 Z W) {ε : ℝ} (hε : 0 < ε) :
    Z.IsMatrixLinearEqPred802 fun q => m * Real.log (max (W q) ε) := fun U t s => by
  have c := ConvexMeasureNs2130.cont_eq_lem_72 (h.2.2.1 U t s) m hε
  have wt : ConvexMeasureNs1542 U fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) := ⟨c.upperSemicontinuousOn, fun y hy =>
    ⟨_, (c.continuousAt (s.1.mem_nhds hy)).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  have p := h.2.2.2 ε hε U t s
  refine ⟨wt, (z.val_fld_6448 n U _ s.1 wt).2 ⟨wt, fun y v core_arithmetic_eq_lem_15176 => ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (((z.val_fld_6448 n U _ s.1 p.1).1 p.2).2 y v core_arithmetic_eq_lem_15176) m.cast_nonneg).trans_eq
    (Real.circleAverage_fun_smul (a := (m : ℝ))).symm

theorem core_arithmetic_eq_lem_9048 : IsAbelianHeightsExistsPred226 → IsNormExistsPred16 → IsTendstoNormExistsPred2 → IsLogNormExistsPred4 := fun z T M n m Z W h => by
  obtain ⟨q, hq, pos⟩ := h.2.1
  obtain ⟨a₀, ha₀⟩ := (z.IsMvpolyPolyAbsEventuallyPred n 0 0 Z Fin.elim0).2.2.exists
  obtain ⟨-, -, t, sh, e, -⟩ := ha₀ q hq
  have hy : q.1 ∈ ball q.1 (Z.abelian_heights_eq_lem_3072 a₀ q.1) := mem_ball_self (ConvexMeasureNs2130.mvpoly_poly_norm_lt_lem_6 a₀ hq.2)
  have pos' : 0 < W (q.1, t q.1) := by
    rw [e]
    exact pos
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (ConvexMeasureNs2130.low (ρ := fun ξ => W (ξ, t ξ)) sh.1 (h.2.2.1 _ t sh) hy pos')
  obtain ⟨a, ha⟩ := T n Z
  obtain ⟨C, hC⟩ := ha _ t q.1 r sh fun ξ k => (hr k).1
  obtain ⟨g, matrixLinearDef_936, g1, g2⟩ := ConvexMeasureNs2130.deriv_supp_norm_eq_zero_lem q.1 abelianHeightsDef_526
  have matrix_linear_le_lem_238 : 0 < r / 3 := by linarith
  refine ⟨a, ConvexMeasureNs2130.matrix_linear_prop_of_matrix_lem (PolynomialRingsNs1658 := Z.IsDiffOnDiffMemPred) (ComplexAnalyticNs154 := Z.IsDiffOnDiffEqPred) (P := Z.matrix_linear_nonempty_lem_12) (γ := Z.abelian_heights_eq_lem_3072 a)
    (L := fun ξ => Real.log (1 + matrixNormSumDef (ξ - q.1))) (L₀ := fun ξ => Real.log (1 + matrixNormSumDef ξ))
    (D := fun ξ => matrixNormSumDef fun j => derivDef_32 g ξ (convexMeasureDef_898 j)) (g := g) (t := t) (w := fun ε q => m * Real.log (max (W q) ε))
    (c := m * Real.log (W (q.1, t q.1) / 2)) (b := Real.log (1 + (r / 3) ^ 2)) (r := r) (C := C)
    (fun U t s => ⟨s.1, fun ξ k => ⟨s.2.2 ξ k, ConvexMeasureNs2130.mvpoly_poly_norm_lt_lem_6 a (s.2.2 ξ k).2⟩, fun ε hε => ConvexMeasureNs2130.cont_eq_lem_72 (h.2.2.1 U t s) m hε,
      fun f hf => (hf U t s).continuousOn⟩)
    (ConvexMeasureNs2130.mvpoly_poly_norm_eq_lem_6 Z.matrix_linear_eq_lem_10600 a) (ConvexMeasureNs2130.cont_norm_sum_eq_lem q.1) ConvexMeasureNs2130.mvpoly_poly_cont_eq_lem_4 (ConvexMeasureNs2130.cont_deriv_norm_eq_lem_2 matrixLinearDef_936.1 convexMeasureDef_898) sh hy
    (fun ε hε ε' k q => mul_le_mul_of_nonneg_left
      (Real.log_le_log (lt_max_of_lt_right hε) (max_le_max le_rfl k)) m.cast_nonneg)
    (fun ε ξ k => mul_le_mul_of_nonneg_left (Real.log_le_log (half_pos pos')
      (le_max_of_le_left (hr (ball_subset_closedBall k)).2)) m.cast_nonneg)
    (fun ξ => ⟨g1 ξ, fun k => image_eq_zero_of_notMem_tsupport fun u => k (matrixLinearDef_936.2.2 u)⟩)
    (Eventually.mono (ball_mem_nhds q.1 matrix_linear_le_lem_238) fun ξ k => (g2 ξ k).1) (Real.log_pos (lt_add_of_pos_right 1 (pow_pos matrix_linear_le_lem_238 2)))
    (fun ξ => ?_) ?_ (ConvexMeasureNs2130.shift q.1) (fun ε hε l hl => hC _ l g (ConvexMeasureNs2130.convex_measure_prop_lem_1428 z m h hε) hl matrixLinearDef_936) (M n Z)⟩
  · by_cases k : ξ ∈ ball q.1 (r / 3)
    · exact Or.inl (by simp [matrixNormSumDef, derivDef_32, (g2 ξ k).2])
    · exact Or.inr (ConvexMeasureNs2130.log_eventually_lem_8 matrix_linear_le_lem_238 k)
  · simp [matrixNormSumDef]

end ProjectiveVarieties
