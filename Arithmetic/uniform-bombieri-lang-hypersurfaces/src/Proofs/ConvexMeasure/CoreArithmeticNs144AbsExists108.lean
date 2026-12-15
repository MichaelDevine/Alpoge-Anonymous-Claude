import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs2148

open MeasureTheory Set Filter Topology
open Hyperbolic (Space2)
open scoped ContDiff

theorem abs_exists_lem_108 (coreArithmeticDef_926 : CoreArithmeticStruct212) (IsMatrixLinearExistsPred212 : IsIntegrableExpIntegralLePred) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (φ : Y → ℝ) (t : Space2 n → ℝ) (α : Y → Space2 n)
    (b : Y → ℂ) (O : Set (Space2 n)) (hC : C.CoreArithmeticNs3170) (hφ : C.Smooth2 φ) (hO : IsOpen O)
    (h_step_hyp_61662 : Convex ℝ O) (h_mem_hyp_3058 : O ⊆ C.base) (ht : IsCombinatoricsGraphEqPred20 O t) (hα : MemLp α 2 C.μ)
    (hb : MemLp b 2 C.μ) (polynomial_rings_eq_lem_148 : C.Closed2 α)
    (log_height_le_lem_26 : C.IsConvexMeasureEqPred162 (fun x => Real.exp (-φ x) • α x) b) :
    Integrable (fun x => defect t (φ ∘ C.sec x) (C.p x) (α x) (b x)) C.μ ∧
      ∫ x, defect t (φ ∘ C.sec x) (C.p x) (α x) (b x) ∂C.μ ≤ 0 := by
  have := hC.borel
  have hG := coreArithmeticDef_926.germ n Y C hC
  have hM := coreArithmeticDef_926.mass n Y C hC
  set G : Y → ℝ := fun x => defect t (φ ∘ C.sec x) (C.p x) (α x) (b x) with h_step_hyp_17858
  obtain ⟨d, σ, hsplit⟩ := hC.split O hO h_step_hyp_61662 h_mem_hyp_3058
  have h_exists_hyp_148 : ∀ j, Integrable G (C.μ.restrict (σ j '' O)) ∧
      ∫ x in σ j '' O, G x ∂C.μ ≤ 0 := by
    intro j
    have hS : C.IsDiffOnDiffMemPred O (σ j) := hsplit.1 j
    have heq : EqOn (fun ξ => defect t (φ ∘ σ j) ξ (α (σ j ξ)) (b (σ j ξ)))
        (fun ξ => G (σ j ξ)) O := by
      intro ξ hξ
      simp only [h_step_hyp_17858]
      rw [hS.2.2.2 ξ hξ]
      exact ((coreArithmeticDef_926.second.prop_fld_568 n t t _ _ ξ _ _).1 EventuallyEq.rfl
        (((hG.deriv_sum_eq_of_analytic_lem O (σ j) hS).2 ξ hξ).fun_comp φ)).symm
    have h_step_hyp_32750 : ContDiffOn ℝ ∞ (φ ∘ σ j) O := (hG.smooth ℝ φ hφ).2 O (σ j) hS
    have h_step_hyp_2708 : MemLp (α ∘ σ j) 2 (volume.restrict O) :=
      ((hM.deriv_sum_eq_of_analytic_lem (Space2 n) O (σ j) α hS).2 2).1 (hα.restrict _)
    have h_le_hyp_6578 : MemLp (b ∘ σ j) 2 (volume.restrict O) :=
      ((hM.deriv_sum_eq_of_analytic_lem ℂ O (σ j) b hS).2 2).1 (hb.restrict _)
    obtain ⟨hint, hle⟩ := IsMatrixLinearExistsPred212 n O (φ ∘ σ j) t (α ∘ σ j) (b ∘ σ j) hO h_step_hyp_32750 ht h_step_hyp_2708 h_le_hyp_6578
      (polynomial_rings_eq_lem_148 O (σ j) hS) (log_height_le_lem_26 O (σ j) hS)
    have hint' : IntegrableOn (fun ξ => G (σ j ξ)) O := hint.congr_fun heq hO.measurableSet
    refine ⟨?_, ?_⟩
    · rw [← memLp_one_iff_integrable, (hM.deriv_sum_eq_of_analytic_lem ℝ O (σ j) G hS).2 1, memLp_one_iff_integrable]
      exact hint'
    · rw [(hM.deriv_sum_eq_of_analytic_lem ℝ O (σ j) G hS).1, ← setIntegral_congr_fun hO.measurableSet heq]
      exact hle
  have witt_subspace_eq_zero_lem_174 : ∀ x, x ∉ C.p ⁻¹' O → G x = 0 := fun x hx =>
    (coreArithmeticDef_926.second.prop_fld_568 n t t _ (φ ∘ C.sec x) (C.p x) (α x) (b x)).2
      (fun h => hx (ht.2.2.1 h))
  have h_eq_hyp_3226 := hM.split O d σ hO hsplit
  have h_integrable_hyp_18 : IntegrableOn G (C.p ⁻¹' O) C.μ := by
    rw [IntegrableOn, h_eq_hyp_3226, integrable_finsetSum_measure]
    exact fun j _ => (h_exists_hyp_148 j).1
  have hsupp : Function.support G ⊆ C.p ⁻¹' O := fun x hx => by
    by_contra h
    exact hx (witt_subspace_eq_zero_lem_174 x h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).1 h_integrable_hyp_18, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero witt_subspace_eq_zero_lem_174, h_eq_hyp_3226,
    integral_finsetSum_measure fun j _ => (h_exists_hyp_148 j).1]
  exact Finset.sum_nonpos fun j _ => (h_exists_hyp_148 j).2

end ConvexMeasureNs2148

theorem ConvexMeasureNs2148 : IsCoreArithmeticEqPred1488 := by
  intro coreArithmeticDef_926 part IsMatrixLinearExistsPred212 n Y _ _ C φ τ α b hC hφ hτ hα hb polynomial_rings_eq_lem_148 log_height_le_lem_26
  obtain ⟨k, O, t, hO, rfl⟩ := part n C.base τ hC.isOpen hτ
  have hp := fun i => Arithmetic2.MilnorWood.CoreArithmeticNs144.ConvexMeasureNs2148.abs_exists_lem_108 coreArithmeticDef_926 IsMatrixLinearExistsPred212 C φ (t i) α b (O i) hC
    hφ (hO i).1 (hO i).2.1 (hO i).2.2.1 (hO i).2.2.2 hα hb polynomial_rings_eq_lem_148 log_height_le_lem_26
  have hsum : (fun x => defect (∑ i, t i) (φ ∘ C.sec x) (C.p x) (α x) (b x)) =
      fun x => ∑ i, defect (t i) (φ ∘ C.sec x) (C.p x) (α x) (b x) := by
    funext x
    exact coreArithmeticDef_926.second.sum_mem_lem_1642 n k t _ _ _ _ fun i =>
      ((hO i).2.2.2.1.contDiffAt).of_le (by simp)
  rw [hsum]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun i _ => (hp i).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hp i).1]
  exact Finset.sum_nonpos fun i _ => (hp i).2

end Arithmetic2.MilnorWood.CoreArithmeticNs144
