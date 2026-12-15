import Proofs.MatrixLinear.AllDegreesFormNormExistsLinPart2
import Proofs.MatrixLinear.AllDegreesFormInfPlaceNorm

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical

variable {F : Type} [Field F] [NumberField F]

private def IsInfPlaceNormInfPlaceLePred (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)

private lemma norm_le_of_inf_place_lem_6 {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w) (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖IsInfPlaceNormInfPlaceLePred N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(IsInfPlaceNormInfPlaceLePred N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [IsInfPlaceNormInfPlaceLePred, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(IsInfPlaceNormInfPlaceLePred N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖IsInfPlaceNormInfPlaceLePred N x‖ := WithLp.norm_fst_le (x := IsInfPlaceNormInfPlaceLePred N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(IsInfPlaceNormInfPlaceLePred N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [IsInfPlaceNormInfPlaceLePred, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(IsInfPlaceNormInfPlaceLePred N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖IsInfPlaceNormInfPlaceLePred N x‖ := WithLp.norm_snd_le (x := IsInfPlaceNormInfPlaceLePred N x)

private lemma finrank_card_eq_of_ideal_lem_2 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F :=
  (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm

private def IsIdealDiscrFinrankLePred (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (finrank_card_eq_of_ideal_lem_2 I))

private lemma discr_finrank_exp_le_lem_2 {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-discrFinrankLogDef_4 F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-discrFinrankLogDef_4 F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, discrFinrankLogDef_4]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP

private theorem ideal_exists_of_inf_place_ideal_norm_lem (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w,
      normAtPlace w (x - mixedEmbedding F u) ≤ finrankExpDef_4 F * N w := by
  set d := finrank ℚ F
  set l := discrFinrankLogDef_4 F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ infPlaceNormSumDef F N (IsIdealDiscrFinrankLePred I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have artin_galois_eq_lem_3870 : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b :=
    lin_indep_eq_of_inf_place_lem_2 F N (fun w ↦ (hN w).ne') _ (IsIdealDiscrFinrankLePred I).linearIndependent
  have h_mem_hyp_2074 : span ℤ (Set.range b) =
      (span ℤ (Set.range (IsIdealDiscrFinrankLePred I))).map (infPlaceNormSumDef F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : infPlaceNormSumDef F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [h_mem_hyp_2074]
    refine mem_map_of_mem ?_
    rw [IsIdealDiscrFinrankLePred, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → IsSubmoduleExistsPred112 (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖ := by
    intro y _ hy0 h_step_hyp_37684
    have h_step_hyp_46560 : IsSubmoduleExistsPred112 (span ℤ (infPlaceNormSumDef F N '' (I : Set F))) y :=
      fun z hz ↦ h_step_hyp_37684 z (span_le.mpr hsub hz)
    have key := ideal_norm_ideal_le_of_inf_place_lem_2 F I (Units.ne_zero I) N hN y hy0 h_step_hyp_46560
    have matrix_linear_eq_lem_5150 := discr_finrank_exp_le_lem_2 (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 artin_galois_eq_lem_3870.le
  have hx : IsInfPlaceNormInfPlaceLePred N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, core_arithmetic_eq_lem_15176, hxv⟩ := norm_exists_of_lin_indep_lem _ hli ρ hρ _ hx
  rw [h_mem_hyp_2074] at core_arithmetic_eq_lem_15176
  obtain ⟨z, hz, rfl⟩ := core_arithmetic_eq_lem_15176
  rw [IsIdealDiscrFinrankLePred, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have h_norm_hyp_114 : ‖IsInfPlaceNormInfPlaceLePred N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ finrankExpDef_4 F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [finrankExpDef_4]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖IsInfPlaceNormInfPlaceLePred N (x - mixedEmbedding F z)‖ :=
        norm_le_of_inf_place_lem_6 hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left h_norm_hyp_114 hw.le
    _ ≤ finrankExpDef_4 F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le

theorem matrix_linear_eq_lem_11342 : InfPlaceIdealNormIdealStruct10 := by
  intro F _ _ I N hI hN hnorm x
  exact ideal_exists_of_inf_place_ideal_norm_lem (Units.mk0 I hI) hN hnorm x

end Arithmetic2.AllDegreesForm
