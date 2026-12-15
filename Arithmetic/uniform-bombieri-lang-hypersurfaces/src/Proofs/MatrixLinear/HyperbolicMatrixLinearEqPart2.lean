import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ComplexAnalytic.ComplexAnalyticNs194ComplexAnalyticDiffPart2
import Proofs.MatrixLinear.MatrixLinearNs1652NormEq42
import Proofs.ConvexMeasure.ConvexMeasureNs1726ConvexMeasureMem
import Proofs.MatrixLinear.MatrixLinearNs870MatrixEq390
import Proofs.ConvexMeasure.ConvexMeasureNs2194NormLeSum
import Proofs.ConvexMeasure.ConvexMeasureNs1520MvpolyPoly1004

open Metric Set Complex Real
open scoped Matrix ComplexOrder

namespace Arithmetic2.Hyperbolic

theorem matrix_linear_eq_lem_8744 : ComplexAnalyticNs162 := by
  intro k H hH hpos
  obtain ⟨r, R, hr, hR, G, hG, hGH⟩ :=
    ConvexMeasureNs1032.ComplexAnalyticNs162.ComplexAnalyticNs194.diff_on_diff_lt_of_analytic_lem hH
  have h_lt_hyp_2122 : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (G z)).PosDef := fun z hz => by
    rw [hGH hz]; exact hpos z hz
  obtain ⟨c, hc, R', hR', h_le_hyp_8868, q, polynomial_rings_eq_lem_1442, hq, hcon⟩ :=
    ConvexMeasureNs1032.ComplexAnalyticNs162.MatrixLinearNs1652.norm_exists_of_finrank_lem hr hR hG.continuousOn h_lt_hyp_2122
  set ρ : ℝ := (1 + R') / 2 with hρ
  have h_lt_hyp_1198 : 1 < ρ := by rw [hρ]; linarith
  have h_lt_hyp_484 : ρ < R' := by rw [hρ]; linarith
  have h_le_hyp_13792 : ρ < R := lt_of_lt_of_le h_lt_hyp_484 h_le_hyp_8868
  have h_cont_hyp_238 : ContinuousOn G (sphere 0 ρ) := hG.continuousOn.mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; linarith, by rw [hz]; exact h_le_hyp_13792⟩
  have h_mem_hyp_2168 : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hcon z (by rw [hz]; linarith) (by rw [hz]; exact h_lt_hyp_484)
  have hcol : ∀ j : Fin k, ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) = 0 := by
    intro j
    choose a ha using fun N => ConvexMeasureNs1032.ComplexAnalyticNs162.ConvexMeasureNs1520.norm_sum_le_of_cont_lem_2 (by linarith) polynomial_rings_eq_lem_1442 hq h_cont_hyp_238 h_mem_hyp_2168 (Pi.single j 1) N
    exact ConvexMeasureNs1032.ComplexAnalyticNs162.ConvexMeasureNs2194.core_arithmetic_eventually_lem_4 hr h_lt_hyp_1198 h_le_hyp_13792 hG _ a (fun N => (ha N).1) (fun N => (ha N).2)
  choose CoreArithmeticNs286 h_le_hyp_12520 v core_arithmetic_eq_lem_15176 hvc using hcol
  obtain ⟨R₁, hR₁, h_le_hyp_11886⟩ : ∃ R₁ : ℝ, 1 < R₁ ∧ ∀ j, R₁ ≤ CoreArithmeticNs286 j := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨2, by norm_num, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, -, prop_fld_236⟩ := Finset.exists_min_image Finset.univ CoreArithmeticNs286 Finset.univ_nonempty
      exact ⟨CoreArithmeticNs286 j₀, h_le_hyp_12520 j₀, fun j => prop_fld_236 j (Finset.mem_univ j)⟩
  set V : ℂ → Fin k → Fin k → ℂ := fun z i j => v j z i with h_step_hyp_56340
  have h_mem_hyp_744 : DifferentiableOn ℂ V (ball 0 R₁) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_pi.1 ((core_arithmetic_eq_lem_15176 j).mono (ball_subset_ball (h_le_hyp_11886 j))) i
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < min R R₁} with hA
  have h_subset_hyp_140 : A ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have h_step_hyp_1986 : A ⊆ ball 0 R₁ := fun z hz => by
    rw [mem_ball_zero_iff]; exact hz.2.trans_le (min_le_right _ _)
  set W : ℂ → Fin k → Fin k → ℂ := fun z i j =>
    (c : ℂ) * ∑ l, G z i l * V z l j - (1 : Matrix (Fin k) (Fin k) ℂ) i j with h_eq_hyp_5796
  have h_nat_deg_eq_hyp : DifferentiableOn ℂ W A := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    refine (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun l _ => ?_) _).sub_const _
    exact (differentiableOn_pi.1 (differentiableOn_pi.1 (hG.mono h_subset_hyp_140) i) l).mul
      (differentiableOn_pi.1 (differentiableOn_pi.1 (h_mem_hyp_744.mono h_step_hyp_1986) l) j)
  have hsA : sphere (0 : ℂ) 1 ⊆ A := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; exact hr, by rw [hz]; exact lt_min hR hR₁⟩
  have coeff_ne_zero_of_val_lem : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (sphere 0 1) := fun n =>
    ((continuous_pow _).continuousOn).inv₀ fun z hz => pow_ne_zero _ (coeff_ne_zero_of_val_lem z hz)
  have h_integrable_hyp_114 : ∀ n : ℕ, CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ • W z) 0 1 := fun n =>
    ((deriv_coeff_nat_deg_le_lem_6 n).smul (h_nat_deg_eq_hyp.continuousOn.mono hsA)).circleIntegrable zero_le_one
  have h_cont_hyp_88 : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0 := by
    intro n
    ext i j
    have h_eq_hyp_5076 := congrFun (hvc j n) i
    have hL : ∀ (F : ℂ → Fin k → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i j = ∮ z in C(0, 1), F z i j := by
      intro F hF
      have := ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have h_step_hyp_62280 : ∀ (F : ℂ → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i = ∮ z in C(0, 1), F z i := by
      intro F hF
      have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have hci : CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v j z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) 0 1 := by
      refine ((deriv_coeff_nat_deg_le_lem_6 n).smul ?_).circleIntegrable zero_le_one
      have h_card_supp_le_hyp : sphere (0 : ℂ) 1 ⊆ ball 0 (CoreArithmeticNs286 j) := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact h_le_hyp_12520 j
      refine continuousOn_pi.2 fun i' => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)).sub continuousOn_const
      exact (continuousOn_pi.1 (continuousOn_pi.1 (hG.continuousOn.mono (hsA.trans h_subset_hyp_140)) i') l).mul
        (continuousOn_pi.1 ((core_arithmetic_eq_lem_15176 j).continuousOn.mono h_card_supp_le_hyp) l)
    rw [hL _ (h_integrable_hyp_114 n), Pi.zero_apply, Pi.zero_apply]
    rw [h_step_hyp_62280 _ hci, Pi.zero_apply] at h_eq_hyp_5076
    rw [← h_eq_hyp_5076]
    congr 1
    funext z
    simp only [h_eq_hyp_5796, h_step_hyp_56340, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  obtain ⟨R₂, hR₂, Y, hY, h_mem_hyp_2608, hWY⟩ :=
    ConvexMeasureNs1032.ComplexAnalyticNs162.ConvexMeasureNs1726.diff_on_diff_matrix_eq_zero_lem (W := W) hr (lt_min hR hR₁) h_nat_deg_eq_hyp h_cont_hyp_88
  refine ConvexMeasureNs1032.ComplexAnalyticNs162.MatrixLinearNs870.analytic_matrix_mem_of_diff_on_diff_lem (lt_min hR₁ hR₂) hc hpos
    (h_mem_hyp_744.mono (ball_subset_ball (min_le_left _ _))) (hY.mono (ball_subset_ball (min_le_right _ _)))
    h_mem_hyp_2608 fun z hz => ?_
  ext i j
  have h2 := congrFun (congrFun (hWY z hz) i) j
  simp only [Matrix.of_apply] at h2
  rw [Matrix.add_apply, ← h2]
  simp [h_eq_hyp_5796, Matrix.mul_apply, hGH hz, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

end Arithmetic2.Hyperbolic
