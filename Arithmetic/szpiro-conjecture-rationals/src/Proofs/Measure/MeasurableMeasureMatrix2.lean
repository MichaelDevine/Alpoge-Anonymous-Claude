module
public import Proofs.Measure.MeasurableMeasureIntegralEq34
public import Proofs.Measure.MeasurableMeasureMatrixEqZero
public import Proofs.Measure.MeasureEnnrealIUnionEq
public import Proofs.Measure.MeasurableMeasureIntegralLe24

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private lemma continuous_lem_16 (δ : SL(2, ℤ)) : Continuous fun τ : ℍ => δ • τ := by
  simp_rw [ModularGroup.sl_moeb]
  exact continuous_const_smul _

private lemma measurable_lem_98 (δ : SL(2, ℤ)) :
    MeasurableSet ((fun τ : ℍ => δ • τ) '' fd) := by
  have : (fun τ : ℍ => δ • τ) '' fd = (fun τ : ℍ => δ⁻¹ • τ) ⁻¹' fd := by
    ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [smul_smul] using hw
    · intro hτ
      exact ⟨δ⁻¹ • τ, hτ, by simp [smul_smul]⟩
  rw [this]
  exact (continuous_lem_16 δ⁻¹).measurable isClosed_fd.measurableSet

private lemma measurable_lem_38 (h Y : ℝ) : MeasurableSet (aux_sym_314 h Y) := by
  have aux_sym_8919 : Measurable fun τ : ℍ => τ.re := UpperHalfPlane.continuous_re.measurable
  have aux_sym_6739 : Measurable fun τ : ℍ => τ.im := UpperHalfPlane.continuous_im.measurable
  exact (measurableSet_le measurable_const aux_sym_8919).inter
    ((measurableSet_lt aux_sym_8919 measurable_const).inter (measurableSet_le measurable_const aux_sym_6739))

private instance h_step_30851 : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable

private lemma aux_sym_9290 (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : aux_sym_6545 g s ≤ aux_sym_6545 g t :=
  lintegral_mono_set (Set.image_mono h)

private lemma i_union_sum_le_of_complex_lem (g : ℍ → ℂ) (A : ℤ → Set ℍ) :
    aux_sym_6545 g (⋃ n, A n) ≤ ∑' n, aux_sym_6545 g (A n) := by
  unfold aux_sym_6545
  rw [Set.image_iUnion]
  exact lintegral_iUnion_le _ _

private lemma aux_le_lem_9644 (γ : SL(2, ℤ)) (Y : ℝ) (n : ℤ) :
    (fun τ : ℍ => T ^ (-n) • τ) ''
        ((fun τ : ℍ => γ • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩ {τ | ⌊τ.re⌋ = n}) ⊆
      (fun τ : ℍ => (T ^ (-n) * γ) • τ) '' fd ∩ aux_sym_314 1 Y := by
  rintro _ ⟨_, ⟨⟨⟨w, hw, rfl⟩, hY⟩, hn⟩, rfl⟩
  replace hY : Y ≤ (γ • w).im := hY
  replace hn : ⌊(γ • w).re⌋ = n := hn
  refine ⟨⟨w, hw, by simp [mul_smul]⟩, ?_, ?_, ?_⟩
  · rw [re_T_zpow_smul]
    have := Int.floor_le (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [re_T_zpow_smul]
    have := Int.lt_floor_add_one (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [im_T_zpow_smul]
    exact hY

theorem aux_lem_21815 : auxDef_9232 := by
  intro aux_sym_3059 g Y s hg hT hs
  set C : s × ℤ → Set ℍ := fun p =>
    (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd ∩ aux_sym_314 1 Y with h_step_29206
  have h_step_12338 : ∀ γ : s, aux_sym_6545 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
      (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ ∑' n : ℤ, aux_sym_6545 g (C (γ, n)) := by
    intro γ
    have hclosed : IsClosed (fd ∩ {τ : ℍ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) :=
      isClosed_fd.inter (isClosed_le continuous_const
        (UpperHalfPlane.continuous_im.comp (continuous_lem_16 _)))
    rw [aux_sym_3059 g γ _ (measurableEmbedding_coe.measurableSet_image.mpr hclosed.measurableSet)]
    have hcover : (fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ⊆
        ⋃ n : ℤ, ((fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩
          {τ | ⌊τ.re⌋ = n}) := by
      rintro _ ⟨w, ⟨hw, hY⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⌊((γ : SL(2, ℤ)) • w).re⌋, ⟨⟨w, hw, rfl⟩, hY⟩, rfl⟩
    refine (aux_sym_9290 g hcover).trans ((i_union_sum_le_of_complex_lem g _).trans (ENNReal.tsum_le_tsum ?_))
    intro n
    rw [← eq_of_complex_lem_351 g hT (-n)]
    exact aux_sym_9290 g (aux_le_lem_9644 _ Y n)
  set ν : Measure ℍ := volume.comap UpperHalfPlane.coe
  have hf : AEMeasurable (fun τ : ℍ => ‖g τ‖ₑ ^ 2) ν :=
    (hg.measurable.enorm.pow_const 2).aemeasurable
  have aux_sym_10051 : ∀ p, MeasurableSet (C p) := fun p =>
    (measurable_lem_98 _).inter (measurable_lem_38 1 Y)
  have hCS : ∀ p, C p ⊆ aux_sym_314 1 Y := fun p => Set.inter_subset_right
  have hae : ∀ᵐ τ ∂ν, {p | τ ∈ C p}.encard ≤ (2 : ℕ) := by
    have h0 := measure_comap_eq_zero_lem_2
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with τ hτ
    refine (Set.encard_le_encard fun p hp => hp.1).trans ?_
    exact_mod_cast le_of_i_union_lem_5 s hs τ hτ
  have aux_sym_3171 := integral_sum_le_of_measurable_lem_3 hf (measurable_lem_38 1 Y) aux_sym_10051 hCS 2 hae
  calc ∑' γ : s, aux_sym_6545 (g ∣[(2 : ℤ)] (γ : SL(2, ℤ))) (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im})
      ≤ ∑' γ : s, ∑' n : ℤ, aux_sym_6545 g (C (γ, n)) := ENNReal.tsum_le_tsum h_step_12338
    _ = ∑' p : s × ℤ, aux_sym_6545 g (C p) := ENNReal.tsum_prod.symm
    _ ≤ 2 * aux_sym_6545 g (aux_sym_314 1 Y) := by
      simp only [measure_integral_eq_of_complex_lem]
      exact_mod_cast aux_sym_3171

end AuxNs3019
