import Proofs.Measure.MeasurableMeasureIntegral46

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs1254

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open aux_sym_5167.aux_sym_7962.Field aux_sym_5167.aux_sym_7962.AuxNs3968

namespace AuxNs1467

def aux_decl_255 (w : ℂ) : ℝ := ‖w‖⁻¹ * ((1 + ‖w‖) ^ 2)⁻¹

lemma le_of_complex_lem_75 (w : ℂ) : 0 ≤ aux_decl_255 w := by unfold aux_decl_255; positivity

lemma measurable_lem_119 : Measurable aux_decl_255 := by unfold aux_decl_255; fun_prop

lemma integrable_lem_63 : Integrable aux_decl_255 := by
  have hm : AEStronglyMeasurable aux_decl_255 volume := measurable_lem_119.aestronglyMeasurable
  have hball : IntegrableOn aux_decl_255 (Metric.ball (0 : ℂ) 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1) (by simp)
      (by simp) ?_ hm
    refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (le_of_complex_lem_75 w), Real.rpow_neg_one, one_mul]
    unfold aux_decl_255
    refine mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) (inv_le_one_of_one_le₀ ?_)
    exact one_le_pow₀ (by linarith [norm_nonneg w])
  have hout : IntegrableOn aux_decl_255 (Metric.ball (0 : ℂ) 1)ᶜ := by
    have hi := ((integrable_one_add_norm (E := ℂ) (μ := volume) (r := 3)
      (by simp; norm_num)).const_mul 2).integrableOn (s := (Metric.ball (0 : ℂ) 1)ᶜ)
    refine Integrable.mono' hi hm.restrict ?_
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet.compl fun w hw => ?_
    have h1 : 1 ≤ ‖w‖ := by simpa using hw
    have h3 : (1 + ‖w‖) ^ (-(3 : ℝ)) = 1 / (1 + ‖w‖) ^ 3 := by
      rw [Real.rpow_neg (by positivity), one_div]; norm_cast
    rw [Real.norm_of_nonneg (le_of_complex_lem_75 w), h3]
    unfold aux_decl_255
    rw [← mul_inv, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (1 + ‖w‖)) (sub_nonneg.2 h1)]
  have := hball.union hout
  rwa [Set.union_compl_self, integrableOn_univ] at this

lemma norm_card_le_of_complex_lem_30 (s : Finset ℂ) (hs : 3 ≤ s.card) (δ : ℝ) (aux_sym_6035 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * δ ≤ ‖a - b‖) (z : ℂ) (hz : ∀ a ∈ s, z ≠ a) :
    (∏ a ∈ s, ‖z - a‖)⁻¹ ≤ (δ / 2)⁻¹ ^ (s.card - 1) * ∑ a ∈ s, aux_decl_255 (z - a) := by
  obtain ⟨i, hi, aux_sym_2099⟩ := s.exists_min_image (fun a => ‖z - a‖) (Finset.card_pos.1 (by omega))
  set r := ‖z - i‖ with h_step_7004
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 (hz i hi))
  have h_step_54295 : ∀ a ∈ s.erase i, δ * (1 + r) / 2 ≤ ‖z - a‖ := by
    intro a ha
    obtain ⟨hai, aux_sym_10975⟩ := Finset.mem_erase.1 ha
    have h1 : r ≤ ‖z - a‖ := aux_sym_2099 a aux_sym_10975
    have h2 : 2 * δ ≤ ‖a - i‖ := hsep a aux_sym_10975 i hi hai
    have h3 : ‖a - i‖ ≤ r + ‖z - a‖ := by
      calc ‖a - i‖ = ‖(z - i) - (z - a)‖ := by ring_nf
        _ ≤ ‖z - i‖ + ‖z - a‖ := norm_sub_le _ _
    nlinarith [mul_le_mul_of_nonneg_right hδ1 hr.le]
  set m := s.card - 1 with hm
  have aux_sym_3668 : 2 ≤ m := by omega
  have aux_sym_8200 : (δ * (1 + r) / 2) ^ m ≤ ∏ a ∈ s.erase i, ‖z - a‖ := by
    rw [hm, ← Finset.card_erase_of_mem hi, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) h_step_54295
  have aux_sym_5406 : (δ / 2) ^ m * (1 + r) ^ 2 ≤ (δ * (1 + r) / 2) ^ m := by
    rw [show δ * (1 + r) / 2 = δ / 2 * (1 + r) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) aux_sym_3668) (by positivity)
  have hsplit : ∏ a ∈ s, ‖z - a‖ = r * ∏ a ∈ s.erase i, ‖z - a‖ :=
    (Finset.mul_prod_erase s (fun a => ‖z - a‖) hi).symm
  have aux_sym_8976 : (δ / 2) ^ m * (r * (1 + r) ^ 2) ≤ ∏ a ∈ s, ‖z - a‖ := by
    rw [hsplit]
    calc (δ / 2) ^ m * (r * (1 + r) ^ 2) = r * ((δ / 2) ^ m * (1 + r) ^ 2) := by ring
      _ ≤ r * ∏ a ∈ s.erase i, ‖z - a‖ :=
        mul_le_mul_of_nonneg_left (aux_sym_5406.trans aux_sym_8200) hr.le
  calc (∏ a ∈ s, ‖z - a‖)⁻¹ ≤ ((δ / 2) ^ m * (r * (1 + r) ^ 2))⁻¹ :=
        inv_anti₀ (by positivity) aux_sym_8976
    _ = (δ / 2)⁻¹ ^ m * aux_decl_255 (z - i) := by
        unfold aux_decl_255; rw [← h_step_7004, mul_inv, mul_inv, inv_pow]
    _ ≤ (δ / 2)⁻¹ ^ m * ∑ a ∈ s, aux_decl_255 (z - a) :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun a => aux_decl_255 (z - a)) (fun a _ => le_of_complex_lem_75 _) hi)
          (by positivity)

lemma aux_lem_1681 (s : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 * δ ≤ ‖a - b‖ := by
  rcases s.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun a ha b hb hab => ?_⟩
    have : (a, b) ∈ s.offDiag := Finset.mem_offDiag.2 ⟨ha, hb, hab⟩
    simp [h] at this
  · obtain ⟨p, hp, h_step_15087⟩ := s.offDiag.exists_min_image (fun p => ‖p.1 - p.2‖) h
    obtain ⟨-, -, hp⟩ := Finset.mem_offDiag.1 hp
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    refine ⟨min 1 (‖p.1 - p.2‖ / 2), by positivity, min_le_left _ _, fun a ha b hb hab => ?_⟩
    have := h_step_15087 (a, b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)
    have := min_le_right 1 (‖p.1 - p.2‖ / 2)
    simp only at *
    linarith

end AuxNs1467

theorem aux_lem_15414 : AuxNs1467 := by
  refine ⟨fun c p G _ => ?_, fun G hG aux_sym_8921 => ?_⟩
  · unfold aux_sym_127
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun z => ?_
    simp only [eval_mul, eval_C, enorm_mul, mul_pow]
    exact mul_div_assoc _ _ _
  · have h_step_41509 : G ≠ 0 := by rintro rfl; simp at aux_sym_8921
    set s := G.roots.toFinset   with h_step_18713
    have hnd : G.roots.Nodup    := nodup_roots hG
    have aux_sym_1515 : s.val = G.roots := by rw [h_step_18713, Multiset.toFinset_val, hnd.dedup]
    have hcard : s.card = G.natDegree := by
      rw [← IsAlgClosed.card_roots_eq_natDegree, ← aux_sym_1515]; rfl
    have heval : ∀ z, G.eval z = G.leadingCoeff * ∏ a ∈ s, (z - a) := by
      intro z
      conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G)
        IsAlgClosed.card_roots_eq_natDegree]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod,
        aux_sym_1515]
      simp
    have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h_step_41509
    obtain ⟨δ, aux_sym_6035, hδ1, hsep⟩ := AuxNs1467.aux_lem_1681 s
    set K := ‖G.leadingCoeff‖⁻¹ * (δ / 2)⁻¹ ^ (s.card - 1)
    have hint : Integrable (fun z => K * ∑ a ∈ s, AuxNs1467.aux_decl_255 (z - a)) :=
      (integrable_finsetSum s fun a _ => AuxNs1467.integrable_lem_63.comp_sub_right a).const_mul K
    have h_step_30039 : ∀ᵐ z : ℂ, z ∉ (s : Set ℂ) := by
      rw [ae_iff]; simpa using (s.finite_toSet.measure_zero volume)
    unfold aux_sym_127
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
    filter_upwards [h_step_30039] with z hz
    have hz' : ∀ a ∈ s, z ≠ a := fun a ha h => hz (h ▸ ha)
    have aux_sym_8036 : ∏ a ∈ s, ‖z - a‖ ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun a ha => norm_ne_zero_iff.2 (sub_ne_zero.2 (hz' a ha))
    have h_step_7652 : ‖G.eval z‖ = ‖G.leadingCoeff‖ * ∏ a ∈ s, ‖z - a‖ := by
      rw [heval, norm_mul, norm_prod]
    have hpos : 0 < ‖G.eval z‖ := by
      rw [h_step_7652]; exact mul_pos (norm_pos_iff.2 hlc) (lt_of_le_of_ne (by positivity) aux_sym_8036.symm)
    rw [eval_one, enorm_one, one_pow, one_div, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h_step_7652, mul_inv]
    have := AuxNs1467.norm_card_le_of_complex_lem_30 s (by omega) δ aux_sym_6035 hδ1 hsep z hz'
    calc ‖G.leadingCoeff‖⁻¹ * (∏ a ∈ s, ‖z - a‖)⁻¹
        ≤ ‖G.leadingCoeff‖⁻¹ * ((δ / 2)⁻¹ ^ (s.card - 1) * ∑ a ∈ s, AuxNs1467.aux_decl_255 (z - a)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = K * ∑ a ∈ s, AuxNs1467.aux_decl_255 (z - a) := by ring

end aux_sym_5167.aux_sym_7962.AuxNs1254
