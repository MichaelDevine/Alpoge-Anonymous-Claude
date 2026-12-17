module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma complex_lt_lem_33 (p : ℂ → Prop) :
    ((↑) : ℍ → ℂ) '' {τ : ℍ | p τ} = {z : ℂ | 0 < z.im ∧ p z} := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.im_pos, hτ⟩
  · rintro ⟨hz, hp⟩
    exact ⟨⟨z, hz⟩, hp, rfl⟩

theorem measurable_complex_lem_3 (h Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' aux_sym_314 h Y) := by
  have e := complex_lt_lem_33 (fun z : ℂ ↦ 0 ≤ z.re ∧ z.re < h ∧ Y ≤ z.im)
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at e
  rw [aux_sym_314, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

theorem measurable_complex_lem_2 : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  have e := complex_lt_lem_33 (fun z : ℂ ↦ 1 ≤ Complex.normSq z ∧ |z.re| ≤ 1 / 2)
  simp only [UpperHalfPlane.coe_re] at e
  rw [ModularGroup.fd, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_normSq.measurable).inter
      (measurableSet_le (continuous_abs.comp Complex.continuous_re).measurable measurable_const))

theorem aux_sym_9290 (g : ℍ → ℂ) {s t : Set ℍ} (hst : s ⊆ t) : aux_sym_6545 g s ≤ aux_sym_6545 g t :=
  lintegral_mono_set (Set.image_mono hst)

theorem aux_sym_4400 (g : ℍ → ℂ) (s t : Set ℍ) :
    aux_sym_6545 g (s ∪ t) ≤ aux_sym_6545 g s + aux_sym_6545 g t := by
  unfold aux_sym_6545
  rw [Set.image_union]
  exact lintegral_union_le _ _ _

theorem aux_le_lem_1256 (Y : ℝ) :
    ModularGroup.fd ∩ {τ | Y ≤ τ.im} ⊆
      aux_sym_314 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' aux_sym_314 1 Y := by
  rintro τ ⟨⟨-, aux_sym_8919⟩, (hY : Y ≤ τ.im)⟩
  rw [abs_le] at aux_sym_8919
  rcases le_or_gt 0 τ.re with h0 | h0
  · exact Or.inl ⟨h0, by linarith, hY⟩
  · refine Or.inr ⟨ModularGroup.T • τ, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [ModularGroup.re_T_smul, ModularGroup.im_T_smul] <;> linarith
    · simp only [inv_smul_smul]

theorem aux_sym_5074 : ModularGroup.fd ⊆ {τ | 1 / 2 ≤ τ.im} := by
  intro τ hτ
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  show 1 / 2 ≤ τ.im
  nlinarith

theorem aux_subset_lem_179 : aux_sym_314 1 1 ⊆ ModularGroup.fd ∪ (fun τ ↦ ModularGroup.T • τ) '' ModularGroup.fd := by
  rintro τ ⟨h0, h1, aux_sym_6739⟩
  rcases le_or_gt τ.re (1 / 2) with hh | hh
  · refine Or.inl ⟨?_, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      nlinarith
    · rw [abs_le]
      constructor <;> linarith
  · refine Or.inr ⟨ModularGroup.T⁻¹ • τ, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
        ModularGroup.re_T_inv_smul, ModularGroup.im_T_inv_smul]
      nlinarith
    · rw [ModularGroup.re_T_inv_smul, abs_le]
      constructor <;> linarith
    · simp only [smul_inv_smul]

end AuxNs3019
