import Proofs.ComplexAnalytic.MatrixLinearNs116LengthPolynomialRingsLe

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1610

private theorem norm_sum_le_lem_126 {r : ℕ} (f : Fin r → ℂ → ℂ) (z s : ℂ) :
    ‖∑ i, f i z * (starRingEnd ℂ) (f i s)‖ ^ 2 ≤ cont_measurable_norm_eq_lem f s * cont_measurable_norm_eq_lem f z := by
  rw [mul_comm]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i z‖) fun i => ‖f i s‖)
  gcongr
  simpa using norm_sum_le Finset.univ fun i => f i z * (starRingEnd ℂ) (f i s)

private theorem norm_sum_eq_lem_12 {r : ℕ} (f : Fin r → ℂ → ℂ) (s : ℂ) :
    ‖∑ i, f i s * (starRingEnd ℂ) (f i s)‖ = cont_measurable_norm_eq_lem f s := by
  have h : ∑ i, f i s * (starRingEnd ℂ) (f i s) = (cont_measurable_norm_eq_lem f s : ℝ) := by
    simp [cont_measurable_norm_eq_lem, matrixNormSumDef, Complex.mul_conj']
  rw [h, Complex.norm_real]
  exact Real.norm_of_nonneg (polynomial_rings_le_lem_1180 _)

theorem convex_measure_eventually_of_norm_lem {r k : ℕ} {f : Fin r → ℂ → ℂ} {g : ℂ → ℂ} {v : ℂ → ℝ} {s : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) s) (hg : AnalyticAt ℂ g s) (core_arithmetic_eq_lem_15176 : ∀ᶠ z in 𝓝 s, v z = cont_measurable_norm_eq_lem f z ^ k * ‖g z‖ ^ 2)
    (hpos : 0 < v s) (hmax : IsLocalMax v s) : ∀ᶠ z in 𝓝 s, v z = v s := by
  set G : ℂ → ℂ := fun z => (∑ i, f i z * (starRingEnd ℂ) (f i s)) ^ k * g z with hG
  have hs := core_arithmetic_eq_lem_15176.self_of_nhds
  have hA : 0 < cont_measurable_norm_eq_lem f s ^ k := pos_of_mul_pos_left (hs ▸ hpos) (sq_nonneg _)
  have hle : ∀ᶠ z in 𝓝 s, ‖G z‖ ^ 2 ≤ cont_measurable_norm_eq_lem f s ^ k * v z := by
    filter_upwards [core_arithmetic_eq_lem_15176] with z hz
    rw [hz, hG, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul, ← mul_assoc, ← mul_pow]
    gcongr
    exact norm_sum_le_lem_126 f z s
  have heq : ‖G s‖ ^ 2 = cont_measurable_norm_eq_lem f s ^ k * v s := by
    rw [hs, hG, norm_mul, norm_pow, norm_sum_eq_lem_12]
    ring
  have h_le_hyp_4510 : AnalyticAt ℂ G s :=
    ((Finset.analyticAt_fun_sum _ fun i _ => (hf i).mul analyticAt_const).pow k).mul hg
  have h_measurable_hyp_90 : IsLocalMax (norm ∘ G) s := by
    filter_upwards [hle, hmax] with z h1 h2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    exact h1.trans (heq ▸ mul_le_mul_of_nonneg_left h2 hA.le)
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax
    (h_le_hyp_4510.eventually_analyticAt.mono fun z hz => hz.differentiableAt) h_measurable_hyp_90, hle, hmax] with z h1 h2 h3
  rw [h1, heq] at h2
  exact le_antisymm h3 (le_of_mul_le_mul_left h2 hA)

end ConvexMeasureNs1610

end Arithmetic2.MilnorWood.MatrixLinearNs116
