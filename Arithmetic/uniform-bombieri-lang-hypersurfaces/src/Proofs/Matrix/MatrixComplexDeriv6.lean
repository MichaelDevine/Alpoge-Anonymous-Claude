import Proofs.General.AuxLemmas407
import Proofs.Convex.ConvexComplexAnalytic2
import Proofs.Matrix.MatrixComplexContinuousEq
import Proofs.Integration.IntegralMatrixComplexEq
import Proofs.Matrix.MatrixDetComplexEq20
import Proofs.Calculus.ComplexDerivTendstoLe2
import Proofs.Integration.IntegralLinearMapComplex2

open Metric Set Complex Real
open scoped Matrix ComplexOrder

namespace aux_sym_5167.AuxNs5459

theorem aux_lem_20535 : AuxNs5704 := by
  intro k H hH hpos
  obtain ⟨r, R, hr, hR, G, hG, hGH⟩ :=
    AuxNs3344.AuxNs5704.ConvexComplexNs.complex_deriv_lt_lem_4 hH
  have h_step_51548 : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (G z)).PosDef := fun z hz => by
    rw [hGH hz]; exact hpos z hz
  obtain ⟨c, hc, R', hR', h_step_31787, q, aux_sym_2439, hq, hcon⟩ :=
    AuxNs3344.AuxNs5704.MatrixComplexNs11.aux_lem_20688 hr hR hG.continuousOn h_step_51548
  set ρ : ℝ := (1 + R') / 2 with hρ
  have h_step_29275 : 1 < ρ := by rw [hρ]; linarith
  have h_step_12773 : ρ < R' := by rw [hρ]; linarith
  have h_step_49983 : ρ < R := lt_of_lt_of_le h_step_12773 h_step_31787
  have h_step_47290 : ContinuousOn G (sphere 0 ρ) := hG.continuousOn.mono fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; linarith, by rw [hz]; exact h_step_49983⟩
  have h_step_28060 : ∀ z ∈ sphere (0 : ℂ) ρ, ∀ ξ : Fin k → ℂ,
      ∑ i, ‖ξ i - ∑ j, (c : ℂ) * G z i j * ξ j‖ ^ 2 ≤ q ^ 2 * ∑ i, ‖ξ i‖ ^ 2 := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact hcon z (by rw [hz]; linarith) (by rw [hz]; exact h_step_12773)
  have hcol : ∀ j : Fin k, ∃ R₁ : ℝ, 1 < R₁ ∧ ∃ v : ℂ → Fin k → ℂ, DifferentiableOn ℂ v (ball 0 R₁) ∧
      ∀ m : ℕ, (∮ z in C(0, 1), (z ^ (m + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) = 0 := by
    intro j
    choose a ha using fun N => AuxNs3344.AuxNs5704.IntegralLinearMapNs.complex_norm_eq_zero_of_continuous_lem (by linarith) aux_sym_2439 hq h_step_47290 h_step_28060 (Pi.single j 1) N
    exact AuxNs3344.AuxNs5704.ComplexDerivNs23.aux_lem_376 hr h_step_29275 h_step_49983 hG _ a (fun N => (ha N).1) (fun N => (ha N).2)
  choose aux_sym_491 h_step_44942 v aux_sym_6589 hvc using hcol
  obtain ⟨R₁, hR₁, h_step_42648⟩ : ∃ R₁ : ℝ, 1 < R₁ ∧ ∀ j, R₁ ≤ aux_sym_491 j := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨2, by norm_num, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, -, aux_sym_1391⟩ := Finset.exists_min_image Finset.univ aux_sym_491 Finset.univ_nonempty
      exact ⟨aux_sym_491 j₀, h_step_44942 j₀, fun j => aux_sym_1391 j (Finset.mem_univ j)⟩
  set V : ℂ → Fin k → Fin k → ℂ := fun z i j => v j z i with h_step_49860
  have h_step_9243 : DifferentiableOn ℂ V (ball 0 R₁) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact differentiableOn_pi.1 ((aux_sym_6589 j).mono (ball_subset_ball (h_step_42648 j))) i
  set A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < min R R₁} with hA
  have h_step_26352 : A ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := fun z hz => ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have h_step_1720 : A ⊆ ball 0 R₁ := fun z hz => by
    rw [mem_ball_zero_iff]; exact hz.2.trans_le (min_le_right _ _)
  set W : ℂ → Fin k → Fin k → ℂ := fun z i j =>
    (c : ℂ) * ∑ l, G z i l * V z l j - (1 : Matrix (Fin k) (Fin k) ℂ) i j with h_step_33335
  have h_step_2235 : DifferentiableOn ℂ W A := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    refine (DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun l _ => ?_) _).sub_const _
    exact (differentiableOn_pi.1 (differentiableOn_pi.1 (hG.mono h_step_26352) i) l).mul
      (differentiableOn_pi.1 (differentiableOn_pi.1 (h_step_9243.mono h_step_1720) l) j)
  have hsA : sphere (0 : ℂ) 1 ⊆ A := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by rw [hz]; exact hr, by rw [hz]; exact lt_min hR hR₁⟩
  have aux_sym_8036 : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
  have aux_sym_5406 : ∀ n : ℕ, ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹) (sphere 0 1) := fun n =>
    ((continuous_pow _).continuousOn).inv₀ fun z hz => pow_ne_zero _ (aux_sym_8036 z hz)
  have h_step_34015 : ∀ n : ℕ, CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ • W z) 0 1 := fun n =>
    ((aux_sym_5406 n).smul (h_step_2235.continuousOn.mono hsA)).circleIntegrable zero_le_one
  have h_step_16388 : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0 := by
    intro n
    ext i j
    have h_step_29475 := congrFun (hvc j n) i
    have hL : ∀ (F : ℂ → Fin k → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i j = ∮ z in C(0, 1), F z i j := by
      intro F hF
      have := ((ContinuousLinearMap.proj j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have h_step_55136 : ∀ (F : ℂ → Fin k → ℂ), CircleIntegrable F 0 1 →
        (∮ z in C(0, 1), F z) i = ∮ z in C(0, 1), F z i := by
      intro F hF
      have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).intervalIntegral_comp_comm
          hF.out
      simpa [circleIntegral] using this.symm
    have hci : CircleIntegrable (fun z => (z ^ (n + 1))⁻¹ •
        (fun i => (c : ℂ) * ∑ l, G z i l * v j z l - (Pi.single j (1 : ℂ) : Fin k → ℂ) i)) 0 1 := by
      refine ((aux_sym_5406 n).smul ?_).circleIntegrable zero_le_one
      have h_step_7101 : sphere (0 : ℂ) 1 ⊆ ball 0 (aux_sym_491 j) := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff, hz]; exact h_step_44942 j
      refine continuousOn_pi.2 fun i' => ?_
      refine (continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)).sub continuousOn_const
      exact (continuousOn_pi.1 (continuousOn_pi.1 (hG.continuousOn.mono (hsA.trans h_step_26352)) i') l).mul
        (continuousOn_pi.1 ((aux_sym_6589 j).continuousOn.mono h_step_7101) l)
    rw [hL _ (h_step_34015 n), Pi.zero_apply, Pi.zero_apply]
    rw [h_step_55136 _ hci, Pi.zero_apply] at h_step_29475
    rw [← h_step_29475]
    congr 1
    funext z
    simp only [h_step_33335, h_step_49860, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
  obtain ⟨R₂, hR₂, Y, hY, h_step_33655, hWY⟩ :=
    AuxNs3344.AuxNs5704.IntegralMatrixNs2.matrix_complex_eq_zero_of_norm_lem (W := W) hr (lt_min hR hR₁) h_step_2235 h_step_16388
  refine AuxNs3344.AuxNs5704.MatrixDetNs17.matrix_det_ne_zero_of_deriv_lem (lt_min hR₁ hR₂) hc hpos
    (h_step_9243.mono (ball_subset_ball (min_le_left _ _))) (hY.mono (ball_subset_ball (min_le_right _ _)))
    h_step_33655 fun z hz => ?_
  ext i j
  have h2 := congrFun (congrFun (hWY z hz) i) j
  simp only [Matrix.of_apply] at h2
  rw [Matrix.add_apply, ← h2]
  simp [h_step_33335, Matrix.mul_apply, hGH hz, Finset.mul_sum, mul_comm, mul_left_comm]

end aux_sym_5167.AuxNs5459
