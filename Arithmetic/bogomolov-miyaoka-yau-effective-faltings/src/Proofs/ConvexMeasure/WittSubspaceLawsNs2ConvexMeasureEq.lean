import Proofs.MatrixLinear.MatrixLinearNs2144NormEq188

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2
open Hyperbolic (Space2)

open MatrixLinearNs2144 in
theorem convex_measure_eq_lem_3432 : IsCoreArithmeticEqPred1314 := by
  intro L E A γ ψ a ψ' a' D D' ω hA hc hψ hψ' hr hr'
  obtain ⟨k, φ, b, U, x, hφ, hb, H⟩ := polynomial_rings_exists_lem_694 E hA hc
  have hU := H.core_arithmetic_prop_lem_162
  obtain ⟨σ, hσ⟩ : ∃ σ, IsDerivNormExistsPred8 U σ := by
    choose! r hr σ hσ using fun z hz => MatrixLinearNs116.convex_measure_exists_lem_188 (x := z) L.deriv_sum_eq_of_analytic_lem hU.1 hz
    exact ⟨σ, fun z hz => ⟨_, (hσ z hz).1, Metric.mem_ball_self (hr z hz), (hσ z hz).2⟩⟩
  obtain ⟨P, hP, matrix_linear_exists_lem_288⟩ := has_deriv_eventually_lem_2 hb hφ hψ hψ' hr hr'
  rw [H.deriv_norm_eq_lem_10 L hσ hψ a hr.1, H.deriv_norm_eq_lem_10 L hσ hψ' a' hr'.1]
  refine MatrixLinearNs116.convex_measure_eq_lem_6958 (((H.deriv_abs_eq_zero_lem _ (H.matrix_linear_prop_of_norm_lem_16 P) (H.exists_ne_zero P hP)).image _).measure_zero _)
    fun z hz => ?_
  obtain ⟨O, hO, h_mem_hyp_2126, h_step_hyp_19298⟩ := hσ z hz.1
  have hpz : (fun _ => U.p z 0) = U.p z := funext fun i => by rw [Subsingleton.elim i 0]
  have h_eq_hyp_2418 : DifferentiableAt ℂ (fun (s : ℂ) (_ : Fin 1) => s) (U.p z 0) :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hn : O ∈ 𝓝 fun _ => U.p z 0 := hO.1.mem_nhds (hpz ▸ h_mem_hyp_2126)
  have hd : ∀ y : A, DifferentiableAt ℂ (fun s => x (σ z fun _ => s) y) (U.p z 0) := fun y =>
    DifferentiableAt.comp (g := fun ξ => x (σ z ξ) y) (U.p z 0) (((H.matrix_linear_prop_of_norm_lem_16 y).1 O _ hO).differentiableAt hn) h_eq_hyp_2418
  have key := matrix_linear_exists_lem_288 (fun s => x (σ z fun _ => s)) (U.p z 0) _ _ ?_ (hd ψ).hasDerivAt (hd ψ').hasDerivAt ?_
  · rw [hpz, h_step_hyp_19298] at key
    exact congrArg (‖·‖ₑ ^ 2) key
  · filter_upwards [h_eq_hyp_2418.continuousAt hn] with s hs
    exact (H.proj _ (hO.2.2 _ hs).1).trans (congrFun (hO.2.2 _ hs).2 0)
  · rw [hpz, h_step_hyp_19298]
    exact fun h => hz.2 ⟨hz.1, h⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
