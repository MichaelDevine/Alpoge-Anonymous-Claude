import Proofs.Submodule.SubmoduleLinIndepInnerProdLe
import Proofs.NumberField.NumberFieldPlaceTrace

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical

variable {F : Type} [Field F] [NumberField F]

private def linearMapComplexDef_16 (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)

private lemma norm_le_of_place_lem_3 {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w) (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖linearMapComplexDef_16 N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(linearMapComplexDef_16 N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [linearMapComplexDef_16, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(linearMapComplexDef_16 N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖linearMapComplexDef_16 N x‖ := WithLp.norm_fst_le (x := linearMapComplexDef_16 N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(linearMapComplexDef_16 N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [linearMapComplexDef_16, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(linearMapComplexDef_16 N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖linearMapComplexDef_16 N x‖ := WithLp.norm_snd_le (x := linearMapComplexDef_16 N x)

private lemma finrank_card_eq_lem_6 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F :=
  (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm

private def aux_sym_9340 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (finrank_card_eq_lem_6 I))

private lemma finrank_exp_le_lem_3 {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-numberFieldFinrankLogDef_102 F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-numberFieldFinrankLogDef_102 F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, numberFieldFinrankLogDef_102]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP

private theorem le_of_place_prod_lem (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w,
      normAtPlace w (x - mixedEmbedding F u) ≤ finrankExpDef F * N w := by
  set d := finrank ℚ F
  set l := numberFieldFinrankLogDef_102 F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ aux_sym_2115 F N (aux_sym_9340 I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have aux_sym_4289 : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b :=
    lin_indep_of_place_lem F N (fun w ↦ (hN w).ne') _ (aux_sym_9340 I).linearIndependent
  have h_step_26873 : span ℤ (Set.range b) =
      (span ℤ (Set.range (aux_sym_9340 I))).map (aux_sym_2115 F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : aux_sym_2115 F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [h_step_26873]
    refine mem_map_of_mem ?_
    rw [aux_sym_9340, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → submoduleInnerProdNormDef_2 (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖ := by
    intro y _ hy0 h_step_33282
    have h_step_41133 : submoduleInnerProdNormDef_2 (span ℤ (aux_sym_2115 F N '' (I : Set F))) y :=
      fun z hz ↦ h_step_33282 z (span_le.mpr hsub hz)
    have key := finrank_norm_le_of_place_lem_2 F I (Units.ne_zero I) N hN y hy0 h_step_41133
    have aux_sym_4200 := finrank_exp_le_lem_3 (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left aux_sym_4200 aux_sym_4289.le
  have hx : linearMapComplexDef_16 N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, aux_sym_6589, hxv⟩ := norm_le_of_lin_indep_lem _ hli ρ hρ _ hx
  rw [h_step_26873] at aux_sym_6589
  obtain ⟨z, hz, rfl⟩ := aux_sym_6589
  rw [aux_sym_9340, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have h_step_38898 : ‖linearMapComplexDef_16 N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ finrankExpDef F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [finrankExpDef]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖linearMapComplexDef_16 N (x - mixedEmbedding F z)‖ :=
        norm_le_of_place_lem_3 hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left h_step_38898 hw.le
    _ ≤ finrankExpDef F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le

theorem aux_lem_26868 : numberFieldPlaceProdDef_2 := by
  intro F _ _ I N hI hN hnorm x
  exact le_of_place_prod_lem (Units.mk0 I hI) hN hnorm x

end aux_sym_5167.aux_sym_10058
