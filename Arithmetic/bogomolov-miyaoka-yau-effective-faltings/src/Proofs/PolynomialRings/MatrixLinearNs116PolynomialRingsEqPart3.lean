import Proofs.PolynomialRings.MatrixLinearNs116MvpolyPolyAbs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

theorem polynomial_rings_eq_lem_1204 : IsPolynomialRingsEqPred876 := by
  intro sh lm n X _ U ι _ f m h_poly_hyp_58 r b hU hf hr hb ξ
  have h₀ := hb h_poly_hyp_58 (mem_closedBall_self hr.le)
  have hb₀ : 0 ≤ b := le_trans (finsum_nonneg fun x => finsum_nonneg fun _ => polynomial_rings_le_lem_1180 _) h₀.2
  by_cases hξ : MvPolynomial.eval ξ U.Δ = 0
  · rw [mvpoly_poly_exists_lem_96 hU hξ, finsum_mem_empty]
    positivity
  rcases le_or_gt ‖ξ - h_poly_hyp_58‖ r with hle | hlt
  · exact (hb ξ (mem_closedBall_iff_norm.2 hle)).2.trans (le_mul_of_one_le_right hb₀ (one_le_pow₀ (le_max_left _ _)))
  set t := ‖ξ - h_poly_hyp_58‖ / r with ht
  have ht₁ : 1 ≤ t := (one_le_div hr).2 hlt.le
  have ht₀ : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans_le ht₁).ne'
  have core_arithmetic_eq_lem_4152 : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg (zero_le_one.trans ht₁)
  set v := (t : ℂ)⁻¹ • (ξ - h_poly_hyp_58) with core_arithmetic_eq_lem_15176
  have h_eq_hyp_8526 : ‖v‖ = r := by
    have := (hr.trans hlt).ne'
    rw [core_arithmetic_eq_lem_15176, norm_smul, norm_inv, core_arithmetic_eq_lem_4152, ht]
    field_simp
  have core_arithmetic_prop_lem_2620 : ∀ s : ℂ, ‖s‖ ≤ 1 → h_poly_hyp_58 + s • v ∈ closedBall h_poly_hyp_58 r := fun s hs => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, h_eq_hyp_8526]
    exact mul_le_of_le_one_left hr.le hs
  have he : h_poly_hyp_58 + (t : ℂ) • v = ξ := by rw [core_arithmetic_eq_lem_15176, smul_inv_smul₀ ht₀, add_sub_cancel]
  have hT := PolynomialRingsNs1138.mvpoly_poly_abs_eq_zero_lem_16 h₀.1 v
  obtain ⟨C, hC⟩ := PolynomialRingsNs1138.norm_sum_le_lem_150 sh hU hf h_poly_hyp_58 v
  have key := lm hT.toFinset (fun s => ∑ᶠ x ∈ U.abs_le_lem_6 (h_poly_hyp_58 + s • v), cont_measurable_norm_eq_lem f x) m b C
    (fun s hs => not_le.1 fun h => (hb _ (core_arithmetic_prop_lem_2620 s h)).1 (hT.mem_toFinset.1 hs))
    (fun s hs => PolynomialRingsNs1138.sum_eventually_of_mvpoly_poly_lem sh hU (fun i => (hf i).1) h_poly_hyp_58 v fun h => hs (hT.mem_toFinset.2 h))
    (fun s _ => hC s) (fun s hs => (hb _ (core_arithmetic_prop_lem_2620 s hs.le)).2) t
    (fun h => hξ (he ▸ hT.mem_toFinset.1 h)) (core_arithmetic_eq_lem_4152.symm ▸ ht₁)
  rwa [he, core_arithmetic_eq_lem_4152, ← max_eq_right ht₁] at key

end Arithmetic2.MilnorWood.MatrixLinearNs116
