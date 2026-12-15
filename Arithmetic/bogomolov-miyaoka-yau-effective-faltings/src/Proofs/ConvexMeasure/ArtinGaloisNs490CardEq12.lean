import Proofs.WittSubspace.ArtinGaloisNs490FinrankEq

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace ConvexMeasureNs414

def card_eq_lem_12 (w : ℂ) : ℝ := ‖w‖⁻¹ * ((1 + ‖w‖) ^ 2)⁻¹

lemma measurable_le_lem_36 (w : ℂ) : 0 ≤ card_eq_lem_12 w := by unfold card_eq_lem_12; positivity

lemma integrable_measurable_eq_lem_12 : Measurable card_eq_lem_12 := by unfold card_eq_lem_12; fun_prop

lemma integrable_measurable_eq_lem_10 : Integrable card_eq_lem_12 := by
  have hm : AEStronglyMeasurable card_eq_lem_12 volume := integrable_measurable_eq_lem_12.aestronglyMeasurable
  have hball : IntegrableOn card_eq_lem_12 (Metric.ball (0 : ℂ) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1) (by simp)
      (by simp) ?_ hm
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (measurable_le_lem_36 w), Real.rpow_neg_one, one_mul]
    unfold card_eq_lem_12
    refine mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) (inv_le_one_of_one_le₀ ?_)
    exact one_le_pow₀ (by linarith [norm_nonneg w])
  have hout : IntegrableOn card_eq_lem_12 (Metric.ball (0 : ℂ) 1)ᶜ := by
    have hi := ((integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3)
      (by simp; norm_num)).const_mul 2).integrableOn (s := (Metric.ball (0 : ℂ) 1)ᶜ)
    refine Integrable.mono' hi hm.restrict ?_
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet.compl fun w hw => ?_
    have h1 : 1 ≤ ‖w‖ := by simpa using hw
    have h3 : (1 + ‖w‖) ^ (-(3 : ℝ)) = 1 / (1 + ‖w‖) ^ 3 := by
      rw [Real.rpow_neg (by positivity), one_div]; norm_cast
    rw [Real.norm_of_nonneg (measurable_le_lem_36 w), h3]
    unfold card_eq_lem_12
    rw [← mul_inv, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (1 + ‖w‖)) (sub_nonneg.2 h1)]
  have := hball.union hout
  rwa [Set.union_compl_self, integrableOn_univ] at this

lemma card_norm_sum_le_lem_12 (s : Finset ℂ) (hs : 3 ≤ s.card) (δ : ℝ) (prop_fld_1244 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * δ ≤ ‖a - b‖) (z : ℂ) (hz : ∀ a ∈ s, z ≠ a) :
    (∏ a ∈ s, ‖z - a‖)⁻¹ ≤ (δ / 2)⁻¹ ^ (s.card - 1) * ∑ a ∈ s, card_eq_lem_12 (z - a) := by
  obtain ⟨i, hi, artin_galois_exists_of_submodule_matrix_lem⟩ := s.exists_min_image (fun a => ‖z - a‖) (Finset.card_pos.1 (by omega))
  set r := ‖z - i‖ with h_step_hyp_7974
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (hz i hi))
  have h_norm_le_hyp_172 : ∀ a ∈ s.erase i, δ * (1 + r) / 2 ≤ ‖z - a‖ := by
    intro a ha
    obtain ⟨hai, convex_measure_prop_lem_1812⟩ := Finset.mem_erase.1 ha
    have h1 : r ≤ ‖z - a‖ := artin_galois_exists_of_submodule_matrix_lem a convex_measure_prop_lem_1812
    have h2 : 2 * δ ≤ ‖a - i‖ := hsep a convex_measure_prop_lem_1812 i hi hai
    have h3 : ‖a - i‖ ≤ r + ‖z - a‖ := by
      calc ‖a - i‖ = ‖(z - i) - (z - a)‖ := by ring_nf
        _ ≤ ‖z - i‖ + ‖z - a‖ := norm_sub_le _ _
    nlinarith [mul_le_mul_of_nonneg_right hδ1 hr.le]
  set m := s.card - 1 with hm
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by omega
  have mvpoly_poly_tot_deg_le_lem_206 : (δ * (1 + r) / 2) ^ m ≤ ∏ a ∈ s.erase i, ‖z - a‖ := by
    rw [hm, ← Finset.card_erase_of_mem hi, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) h_norm_le_hyp_172
  have deriv_coeff_nat_deg_le_lem_6 : (δ / 2) ^ m * (1 + r) ^ 2 ≤ (δ * (1 + r) / 2) ^ m := by
    rw [show δ * (1 + r) / 2 = δ / 2 * (1 + r) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) matrix_linear_eq_zero_lem_508) (by positivity)
  have hsplit : ∏ a ∈ s, ‖z - a‖ = r * ∏ a ∈ s.erase i, ‖z - a‖ :=
    (Finset.mul_prod_erase s (fun a => ‖z - a‖) hi).symm
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (δ / 2) ^ m * (r * (1 + r) ^ 2) ≤ ∏ a ∈ s, ‖z - a‖ := by
    rw [hsplit]
    calc (δ / 2) ^ m * (r * (1 + r) ^ 2) = r * ((δ / 2) ^ m * (1 + r) ^ 2) := by ring
      _ ≤ r * ∏ a ∈ s.erase i, ‖z - a‖ :=
        mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6.trans mvpoly_poly_tot_deg_le_lem_206) hr.le
  calc (∏ a ∈ s, ‖z - a‖)⁻¹ ≤ ((δ / 2) ^ m * (r * (1 + r) ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) polynomial_rings_le_of_mvpoly_poly_lem_152
    _ = (δ / 2)⁻¹ ^ m * card_eq_lem_12 (z - i) := by
        unfold card_eq_lem_12; rw [← h_step_hyp_7974, mul_inv, mul_inv, inv_pow]
    _ ≤ (δ / 2)⁻¹ ^ m * ∑ a ∈ s, card_eq_lem_12 (z - a) :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun a => card_eq_lem_12 (z - a)) (fun a _ => measurable_le_lem_36 _) hi)
          (by positivity)

lemma card_dvd_lem (s : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * δ ≤ ‖a - b‖ := by
  rcases s.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun a ha b hb hab => ?_⟩
    have : (a, b) ∈ s.offDiag := Finset.mem_offDiag.2 ⟨ha, hb, hab⟩
    simp [h] at this
  · obtain ⟨p, hp, h_le_hyp_4142⟩ := s.offDiag.exists_min_image (fun p => ‖p.1 - p.2‖) h
    obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.1 hp
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    refine ⟨min 1 (‖p.1 - p.2‖ / 2), by positivity, min_le_left _ _, fun a ha b hb hab => ?_⟩
    have := h_le_hyp_4142 (a, b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)
    have := min_le_right 1 (‖p.1 - p.2‖ / 2)
    simp only at *
    linarith

end ConvexMeasureNs414

theorem convex_measure_ne_zero_lem_88 : ConvexMeasureNs414 := by
  refine ⟨fun c p G _ => ?_, fun G hG IsPolyCoeffNatDegLePred6 => ?_⟩
  · unfold mass_2
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun z => ?_
    simp only [eval_mul, eval_C, enorm_mul, mul_pow]
    exact mul_div_assoc _ _ _
  · have h_ne_zero_hyp_1506 : G ≠ 0 := by rintro rfl; simp at IsPolyCoeffNatDegLePred6
    set s := G.roots.toFinset   with h_step_hyp_21154
    have hnd : G.roots.Nodup    := nodup_roots hG
    have zmodDef_48 : s.val = G.roots := by rw [h_step_hyp_21154, Multiset.toFinset_val, hnd.dedup]
    have hcard : s.card = G.natDegree := by
      rw [← IsAlgClosed.card_roots_eq_natDegree, ← zmodDef_48]; rfl
    have heval : ∀ z, G.eval z = G.leadingCoeff * ∏ a ∈ s, (z - a) := by
      intro z
      conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G)
        IsAlgClosed.card_roots_eq_natDegree]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod,
        zmodDef_48]
      simp
    have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_ne_zero_hyp_1506
    obtain ⟨δ, prop_fld_1244, hδ1, hsep⟩ := ConvexMeasureNs414.card_dvd_lem s
    set K := ‖G.leadingCoeff‖⁻¹ * (δ / 2)⁻¹ ^ (s.card - 1)
    have hint : Integrable (fun z => K * ∑ a ∈ s, ConvexMeasureNs414.card_eq_lem_12 (z - a)) :=
      (integrable_finsetSum s fun a _ => ConvexMeasureNs414.integrable_measurable_eq_lem_10.comp_sub_right a).const_mul K
    have h_step_hyp_34084 : ∀ᵐ z : ℂ, z ∉ (s : Set ℂ) := by
      rw [ae_iff]; simpa using (s.finite_toSet.measure_zero volume)
    unfold mass_2
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
    filter_upwards [h_step_hyp_34084] with z hz
    have hz' : ∀ a ∈ s, z ≠ a := fun a ha h => hz (h ▸ ha)
    have coeff_ne_zero_of_val_lem : ∏ a ∈ s, ‖z - a‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a ha => norm_ne_zero_iff.2 (sub_ne_zero.2 (hz' a ha))
    have h_step_hyp_8710 : ‖G.eval z‖ = ‖G.leadingCoeff‖ * ∏ a ∈ s, ‖z - a‖ := by
      rw [heval, norm_mul, norm_prod]
    have hpos : 0 < ‖G.eval z‖ := by
      rw [h_step_hyp_8710]; exact mul_pos (norm_pos_iff.2 hlc) (lt_of_le_of_ne (by positivity) coeff_ne_zero_of_val_lem.symm)
    rw [eval_one, enorm_one, one_pow, one_div, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h_step_hyp_8710, mul_inv]
    have := ConvexMeasureNs414.card_norm_sum_le_lem_12 s (by omega) δ prop_fld_1244 hδ1 hsep z hz'
    calc ‖G.leadingCoeff‖⁻¹ * (∏ a ∈ s, ‖z - a‖)⁻¹
        ≤ ‖G.leadingCoeff‖⁻¹ * ((δ / 2)⁻¹ ^ (s.card - 1) * ∑ a ∈ s, ConvexMeasureNs414.card_eq_lem_12 (z - a)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K * ∑ a ∈ s, ConvexMeasureNs414.card_eq_lem_12 (z - a) := by ring

end Arithmetic2.MilnorWood.ArtinGaloisNs490
