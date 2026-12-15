module
public import Proofs.ConvexMeasure.CorollariesNormIntegralEq
public import Proofs.ConvexMeasure.CorollariesAbsEqZeroPart2
public import Proofs.ConvexMeasure.CorollariesConvexMeasureMem
public import Proofs.ConvexMeasure.CorollariesSumIntegralLe

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private lemma measurable_eq_of_cont_lem (δ : SL(2, ℤ)) : Continuous fun τ : ℍ => δ • τ := by
  simp_rw [ModularGroup.sl_moeb]
  exact continuous_const_smul _

private lemma measurable_eq_lem_140 (δ : SL(2, ℤ)) :
    MeasurableSet ((fun τ : ℍ => δ • τ) '' fd) := by
  have : (fun τ : ℍ => δ • τ) '' fd = (fun τ : ℍ => δ⁻¹ • τ) ⁻¹' fd := by
    ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [smul_smul] using hw
    · intro hτ
      exact ⟨δ⁻¹ • τ, hτ, by simp [smul_smul]⟩
  rw [this]
  exact (measurable_eq_of_cont_lem δ⁻¹).measurable isClosed_fd.measurableSet

private lemma measurable_eq_lem_58 (h Y : ℝ) : MeasurableSet (ideal_exists_lem h Y) := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : Measurable fun τ : ℍ => τ.re := UpperHalfPlane.continuous_re.measurable
  have core_arithmetic_eq_of_has_deriv_lem : Measurable fun τ : ℍ => τ.im := UpperHalfPlane.continuous_im.measurable
  exact (measurableSet_le measurable_const core_arithmetic_eq_of_has_deriv_lem_2).inter
    ((measurableSet_lt core_arithmetic_eq_of_has_deriv_lem_2 measurable_const).inter (measurableSet_le measurable_const core_arithmetic_eq_of_has_deriv_lem))

private instance h_step_hyp_34988 : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable

private lemma sum_le_lem_1300 (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : normIntegralDef g s ≤ normIntegralDef g t :=
  lintegral_mono_set (Set.image_mono h)

private lemma sum_le_lem_814 (g : ℍ → ℂ) (A : ℤ → Set ℍ) :
    normIntegralDef g (⋃ n, A n) ≤ ∑' n, normIntegralDef g (A n) := by
  unfold normIntegralDef
  rw [Set.image_iUnion]
  exact lintegral_iUnion_le _ _

private lemma abs_le_lem_2222 (γ : SL(2, ℤ)) (Y : ℝ) (n : ℤ) :
    (fun τ : ℍ => T ^ (-n) • τ) ''
        ((fun τ : ℍ => γ • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩ {τ | ⌊τ.re⌋ = n}) ⊆
      (fun τ : ℍ => (T ^ (-n) * γ) • τ) '' fd ∩ ideal_exists_lem 1 Y := by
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

theorem convex_measure_eq_lem_4914 : IsConvexMeasureEqPred170 := by
  intro val_fld_1746 g Y s hg hT hs
  set C : s × ℤ → Set ℍ := fun p =>
    (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd ∩ ideal_exists_lem 1 Y with h_step_hyp_33144
  have h_abs_hyp_36 : ∀ γ : s, normIntegralDef (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
      (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ ∑' n : ℤ, normIntegralDef g (C (γ, n)) := by
    intro γ
    have hclosed : IsClosed (fd ∩ {τ : ℍ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) :=
      isClosed_fd.inter (isClosed_le continuous_const
        (UpperHalfPlane.continuous_im.comp (measurable_eq_of_cont_lem _)))
    rw [val_fld_1746 g γ _ (measurableEmbedding_coe.measurableSet_image.mpr hclosed.measurableSet)]
    have hcover : (fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ⊆
        ⋃ n : ℤ, ((fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩
          {τ | ⌊τ.re⌋ = n}) := by
      rintro _ ⟨w, ⟨hw, hY⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⌊((γ : SL(2, ℤ)) • w).re⌋, ⟨⟨w, hw, rfl⟩, hY⟩, rfl⟩
    refine (sum_le_lem_1300 g hcover).trans ((sum_le_lem_814 g _).trans (ENNReal.tsum_le_tsum ?_))
    intro n
    rw [← convex_measure_eq_lem_2492 g hT (-n)]
    exact sum_le_lem_1300 g (abs_le_lem_2222 _ Y n)
  set ν : Measure ℍ := volume.comap UpperHalfPlane.coe
  have hf : AEMeasurable (fun τ : ℍ => ‖g τ‖ₑ ^ 2) ν :=
    (hg.measurable.enorm.pow_const 2).aemeasurable
  have prop_fld_2190 : ∀ p, MeasurableSet (C p) := fun p =>
    (measurable_eq_lem_140 _).inter (measurable_eq_lem_58 1 Y)
  have hCS : ∀ p, C p ⊆ ideal_exists_lem 1 Y := fun p => Set.inter_subset_right
  have hae : ∀ᵐ τ ∂ν, {p | τ ∈ C p}.encard ≤ (2 : ℕ) := by
    have h0 := convex_measure_eq_zero_lem_1028
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with τ hτ
    refine (Set.encard_le_encard fun p hp => hp.1).trans ?_
    exact_mod_cast ncard_abs_le_lem_40 s hs τ hτ
  have val_fld_1804 := sum_integral_le_of_measurable_ncard_lem hf (measurable_eq_lem_58 1 Y) prop_fld_2190 hCS 2 hae
  calc ∑' γ : s, normIntegralDef (g ∣[(2 : ℤ)] (γ : SL(2, ℤ))) (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im})
      ≤ ∑' γ : s, ∑' n : ℤ, normIntegralDef g (C (γ, n)) := ENNReal.tsum_le_tsum h_abs_hyp_36
    _ = ∑' p : s × ℤ, normIntegralDef g (C p) := ENNReal.tsum_prod.symm
    _ ≤ 2 * normIntegralDef g (ideal_exists_lem 1 Y) := by
      simp only [norm_integral_eq_lem_4]
      exact_mod_cast val_fld_1804

end Corollaries
