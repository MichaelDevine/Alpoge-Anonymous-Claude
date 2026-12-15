import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureLe
import Proofs.ConvexMeasure.MatrixLinearNs116NormSumLe
import Proofs.ConvexMeasure.MatrixLinearNs116CardProd2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1610

variable {T : Finset ℂ} {u : ℂ → ℝ}

private theorem cont_prop_lem_20 {k : ℕ} {f : Fin k → ℂ → ℂ} {s : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) s) :
    ContinuousAt (cont_measurable_norm_eq_lem f) s :=
  tendsto_finsetSum Finset.univ fun i _ => ((hf i).continuousAt.norm).tendsto.pow 2

private theorem norm_prod_le_lem_16 {N : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖cardProdDef_2 T N z‖ ^ 2 ≤ (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  rw [cardProdDef_2, norm_div, norm_pow, hz, one_pow, div_one, norm_prod]
  gcongr with t ht
  exact (norm_sub_le _ _).trans (by rw [hz])

private theorem norm_prod_le_lem_12 {m : ℕ} {b C : ℝ} (hT : ∀ s ∈ T, 1 < ‖s‖)
    (hloc : ∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = cont_measurable_norm_eq_lem f z)
    (hnn : ∀ s ∉ T, 0 ≤ u s) (hC : ∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) (polynomial_rings_eq_lem_496 : 0 ≤ b)
    (hb : ∀ s, ‖s‖ = 1 → u s ≤ b) (k : ℕ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    u s ^ k * ‖cardProdDef_2 T (m * k) s‖ ^ 2 ≤ b ^ k * (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  have hcont : ∀ z ∉ T, ContinuousAt (fun z => u z ^ k) z := fun z hz => by
    obtain ⟨r, f, hf, he⟩ := hloc z hz
    exact ((cont_prop_lem_20 hf).congr (he.mono fun _ h => h.symm)).pow k
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ z ∉ T, |u z ^ k| ≤ C ^ k * (1 + ‖z‖ ^ 2) ^ (m * k) := fun z hz => by
    rw [abs_of_nonneg (pow_nonneg (hnn z hz) k), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (hnn z hz) (hC z hz) k
  refine convex_measure_le_of_cont_tendsto_lem (v := fun z => u z ^ k * ‖cardProdDef_2 T (m * k) z‖ ^ 2) (by positivity)
    (cont_norm_abs_le_lem hcont supp_coeff_le_of_mvpoly_poly_lem_80) (tendsto_norm_eq_of_abs_lem supp_coeff_le_of_mvpoly_poly_lem_80) ?_ ?_ hs
  · intro z hz hpos hmax
    have h_eq_hyp_6356 : z ∉ T := fun h => by
      simp [cardProdDef_2, Finset.prod_eq_zero h (sub_self z)] at hpos
    obtain ⟨r, f, hf, he⟩ := hloc z h_eq_hyp_6356
    have h_step_hyp_21172 : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz
      exact absurd hz (by norm_num)
    exact convex_measure_eventually_of_norm_lem (k := k) hf (prod_mem_lem_32 h_step_hyp_21172) (he.mono fun y hy => by rw [hy]) hpos hmax
  · intro z hz
    have h_eq_hyp_6356 : z ∉ T := fun h => (hT z h).ne' hz
    exact mul_le_mul (pow_le_pow_left₀ (hnn z h_eq_hyp_6356) (hb z hz) k) (norm_prod_le_lem_16 hz) (by positivity)
      (by positivity)

end ConvexMeasureNs1610

open ConvexMeasureNs1610 in
theorem convex_measure_le_lem_2926 : IsNormEventuallyPred2 := by
  intro T u m b C hT hloc hC hb s hs h1
  have hnn : ∀ z ∉ T, 0 ≤ u z := fun z hz => by
    obtain ⟨r, f, -, he⟩ := hloc z hz
    rw [he.self_of_nhds]
    exact polynomial_rings_le_lem_1180 _
  have polynomial_rings_eq_lem_496 : 0 ≤ b := (hnn 1 fun h => by simpa using hT 1 h).trans (hb 1 norm_one)
  have hP : 0 < ‖∏ t ∈ T, (s - t)‖ :=
    norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 fun h => hs (h ▸ ht))
  have hs0 : 0 < ‖s‖ := one_pos.trans_le h1
  refine convex_measure_le_lem_1674 (K := (∏ t ∈ T, (1 + ‖t‖)) ^ 2 * (‖s‖ ^ (T.card + 1)) ^ 2 / ‖∏ t ∈ T, (s - t)‖ ^ 2)
    (by positivity) fun k => ?_
  have h := norm_prod_le_lem_12 hT hloc hnn hC polynomial_rings_eq_lem_496 hb k h1
  rw [cardProdDef_2, norm_div, norm_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine h.trans_eq ?_
  ring

end Arithmetic2.MilnorWood.MatrixLinearNs116
