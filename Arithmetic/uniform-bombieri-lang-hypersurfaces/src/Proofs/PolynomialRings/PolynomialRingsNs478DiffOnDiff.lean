import Proofs.PolynomialRings.PolynomialRingsNs84MvpolyPolyNorm
import Proofs.ConvexMeasure.PolynomialRingsNs478ConvexMeasureDiff

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs478
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ}
  {σ : Fin k → ℂ → X} {r : ℝ}

theorem diff_on_diff_prop_lem_24 (sh : IsMvpolyPolyDerivNeZeroPred) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (h : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ}
    (hf : C.ComplexAnalyticNs154 f) (i : Fin k) : DifferentiableOn ℂ (f ∘ σ i) (IsNormAbsNeZeroPred2 (e i) r) := by
  intro s₀ hs₀
  obtain ⟨-, -, hσ, hmem⟩ := h.2.2.1 i
  have hD := (PolynomialRingsNs84.norm_abs_ne_zero_lem_4 (e i) r).mem_nhds hs₀
  obtain ⟨ρ, hρ, τ, hτ, h_step_hyp_2630⟩ := convex_measure_exists_lem_188 sh hC (hmem s₀ hs₀).1
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := (sh 1 X C hC).2.2.2.1 _ τ hτ _ (mem_ball_self hρ)
  rw [h_step_hyp_2630] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have ht : Tendsto (σ i) (𝓝 s₀) (𝓝[C.Ω] (σ i s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ.continuousAt hD, mem_of_superset hD fun s hs => (hmem s hs).1⟩
  have heq : f ∘ σ i =ᶠ[𝓝 s₀] (f ∘ τ) ∘ fun s (_ : Fin 1) => convexMeasureDef_864 (β i) (e i) s := by
    filter_upwards [ht.eventually matrix_linear_eq_of_mvpoly_poly_lem_12, hD] with s hs h_eq_hyp_5872
    simp only [Function.comp_apply]
    rw [← PolynomialRingsNs84.convex_measure_eq_lem_422 h i h_eq_hyp_5872, hs]
  have h_step_hyp_3828 : DifferentiableAt ℂ (f ∘ τ) fun _ => convexMeasureDef_864 (β i) (e i) s₀ := by
    rw [← PolynomialRingsNs84.convex_measure_eq_lem_422 h i hs₀]
    exact (hf _ τ hτ).differentiableAt (ball_mem_nhds _ hρ)
  have hp : DifferentiableAt ℂ (fun s (_ : Fin 1) => convexMeasureDef_864 (β i) (e i) s) s₀ :=
    differentiableAt_pi.2 fun _ => PolynomialRingsNs84.diff_prop_lem_36 _ _ hs₀.1
  exact ((h_step_hyp_3828.comp s₀ hp).congr_of_eventuallyEq heq).differentiableWithinAt

theorem norm_eventually_lem_32 (b : Option ℂ) (e : ℕ) :
    ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ (2 * e) * (1 + ‖convexMeasureDef_864 b e s‖ ^ 2) ≤ c := by
  have h₁ : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (mem_of_superset (closedBall_mem_nhds 0 one_pos) fun s hs => by simpa using hs)
  cases b with
  | none =>
    refine ⟨2, ?_⟩
    filter_upwards [h₁, self_mem_nhdsWithin] with s hs hs₀
    have hn : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs₀
    have hp : ‖s‖ ^ (2 * e) ≤ 1 := pow_le_one₀ (norm_nonneg _) hs
    have : ‖s‖ ^ (2 * e) * ‖convexMeasureDef_864 none e s‖ ^ 2 = 1 := by
      simp only [convexMeasureDef_864, Option.elim, norm_inv, norm_pow]
      rw [mul_comm 2 e, pow_mul, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ hn), one_pow]
    linarith
  | some b =>
    refine ⟨1 * (1 + (‖b‖ + 1) ^ 2), ?_⟩
    filter_upwards [h₁] with s hs
    have : ‖convexMeasureDef_864 (some b) e s‖ ≤ ‖b‖ + 1 := by
      refine (norm_add_le b (s ^ e)).trans ?_
      rw [norm_pow]
      gcongr
      exact pow_le_one₀ (norm_nonneg _) hs
    gcongr
    exact pow_le_one₀ (norm_nonneg _) hs

theorem polynomial_rings_prop_lem_56 (sh : IsMvpolyPolyDerivNeZeroPred) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (h : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ}
    (hf : C.MatrixLinearNs1264 f) (i : Fin k) : MeromorphicAt (f ∘ σ i) 0 := by
  obtain ⟨he, -, -, hmem⟩ := h.2.2.1 i
  have hD := PolynomialRingsNs84.norm_eventually_lem_4 he h.1
  obtain ⟨a, K, hK, hb⟩ := (mvpoly_poly_tot_deg_exists_lem_40 hf).exists
  obtain ⟨c, hc⟩ := norm_eventually_lem_32 (β i) (e i)
  set D : ℂ → ℂ := fun s => MvPolynomial.eval (fun _ => convexMeasureDef_864 (β i) (e i) s) C.Δ with h_step_hyp_8568
  have h_eq_hyp_8532 : MeromorphicAt D 0 := PolynomialRingsNs84.mvpoly_poly_eq_lem_738 _ _ _
  have hg : MeromorphicAt (fun s => D s ^ a * f (σ i s)) 0 := by
    refine convex_measure_prop_of_diff_norm_lem_2 (N := 2 * e i * (a * (C.Δ.totalDegree + 1)))
      (c := K * c ^ (a * (C.Δ.totalDegree + 1))) ?_ ?_
    · filter_upwards [hD] with s hs
      refine DifferentiableAt.mul (DifferentiableAt.pow ?_ a)
        ((diff_on_diff_prop_lem_24 sh hC h hf.1 i).differentiableAt ((PolynomialRingsNs84.norm_abs_ne_zero_lem_4 _ _).mem_nhds hs))
      exact ((mvpoly_poly_eq_lem_712 C.Δ) _).comp s
        (differentiableAt_pi.2 fun _ => PolynomialRingsNs84.diff_prop_lem_36 _ _ hs.1)
    · filter_upwards [hD, hc] with s hs hcs
      have hx := hb _ (hmem s hs).1
      rw [PolynomialRingsNs84.euclid_norm_eq_lem_4, PolynomialRingsNs84.convex_measure_eq_lem_422 h i hs] at hx
      calc _ ≤ ‖s‖ ^ (2 * e i * (a * (C.Δ.totalDegree + 1))) *
            (K * (1 + ‖convexMeasureDef_864 (β i) (e i) s‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by
            rw [norm_mul, norm_pow]; gcongr
        _ = K * (‖s‖ ^ (2 * e i) * (1 + ‖convexMeasureDef_864 (β i) (e i) s‖ ^ 2)) ^ (a * (C.Δ.totalDegree + 1)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ _ := by gcongr
  refine (hg.div (h_eq_hyp_8532.pow a)).congr ?_
  filter_upwards [hD] with s hs
  have coeff_ne_zero_of_val_lem : D s ≠ 0 := by
    have := hC.2.1 _ (hmem s hs).1
    rwa [PolynomialRingsNs84.convex_measure_eq_lem_422 h i hs] at this
  simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ coeff_ne_zero_of_val_lem)

end Arithmetic2.MilnorWood.MatrixLinearNs116.PolynomialRingsNs478
