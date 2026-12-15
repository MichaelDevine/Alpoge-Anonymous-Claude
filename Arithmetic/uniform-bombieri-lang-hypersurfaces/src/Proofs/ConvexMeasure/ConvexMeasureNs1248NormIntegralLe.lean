import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1248
open Arithmetic2.Hyperbolic
variable {n : ℕ}

theorem norm_integral_le_of_diff_on_diff_lem (hHL : ConvexMeasureNs814) {Ω : Set (Space2 (n + 1))} (h_step_hyp_61992 : IsOpen Ω)
    {H : Space2 (n + 1) → ℂ} (hH : DifferentiableOn ℂ H Ω) (ξ : Space2 n) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ s ∈ ball c ρ, (Fin.cons s ξ : Space2 (n + 1)) ∈ Ω) :
    ENNReal.ofReal (ρ ^ 2 * ‖H (Fin.cons c ξ)‖ ^ 2) * NNReal.pi ≤
      ∫⁻ s in ball c ρ, ENNReal.ofReal (‖H (Fin.cons s ξ)‖ ^ 2) := by
  set e := MeasurableEquiv.funUnique (Fin 1) ℂ with he
  have hep : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℂ
  have hd : Differentiable ℂ fun s : Space2 1 => (Fin.cons (s 0) ξ : Space2 (n + 1)) := by
    rw [differentiable_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using differentiable_apply (𝕜 := ℂ) (0 : Fin 1)
    · simp
  set Ω₁ : Set (Space2 1) := {s | (Fin.cons (s 0) ξ : Space2 (n + 1)) ∈ Ω} with h_step_hyp_23754
  have h_step_hyp_33844 : IsOpen Ω₁ := h_step_hyp_61992.preimage hd.continuous
  have hH₁ : DifferentiableOn ℂ (fun s : Space2 1 => H (Fin.cons (s 0) ξ)) Ω₁ :=
    hH.comp hd.differentiableOn (fun s hs => hs)
  have hball : ball (fun _ => c : Space2 1) ρ = e ⁻¹' ball c ρ := by
    ext s
    simp only [mem_ball, mem_preimage, he, MeasurableEquiv.funUnique_apply, dist_pi_lt_iff hρ,
      Fin.forall_fin_one]
    rfl
  have hsub₁ : ball (fun _ => c : Space2 1) ρ ⊆ Ω₁ := by
    rw [hball]
    intro s hs
    exact hsub _ hs
  have key := ((hHL 1 Ω₁ h_step_hyp_33844).1 _ hH₁).2 (fun _ => c) ρ hρ hsub₁
  have hint : ∫⁻ z in e ⁻¹' ball c ρ, ENNReal.ofReal (‖H (Fin.cons (z 0) ξ)‖ ^ 2) =
      ∫⁻ s in ball c ρ, ENNReal.ofReal (‖H (Fin.cons s ξ)‖ ^ 2) :=
    hep.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun s => ENNReal.ofReal (‖H (Fin.cons s ξ)‖ ^ 2)) (ball c ρ)
  rw [hball, hep.measure_preimage measurableSet_ball.nullMeasurableSet, Complex.volume_ball, hint] at key
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hρ.le]
  calc ENNReal.ofReal ρ ^ 2 * ENNReal.ofReal (‖H (Fin.cons c ξ)‖ ^ 2) * NNReal.pi
      = ENNReal.ofReal (‖H (Fin.cons c ξ)‖ ^ 2) * (ENNReal.ofReal ρ ^ 2 * NNReal.pi) := by ring
    _ ≤ _ := key

end Arithmetic2.Hyperbolic.ConvexMeasureNs1248
