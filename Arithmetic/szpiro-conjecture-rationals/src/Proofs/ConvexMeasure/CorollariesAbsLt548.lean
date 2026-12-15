module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma abs_lt_lem_548 (p : ℂ → Prop) :
    ((↑) : ℍ → ℂ) '' {τ : ℍ | p τ} = {z : ℂ | 0 < z.im ∧ p z} := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.im_pos, hτ⟩
  · rintro ⟨hz, hp⟩
    exact ⟨⟨z, hz⟩, hp, rfl⟩

theorem measurable_prop_lem_28 (h Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' ideal_exists_lem h Y) := by
  have e := abs_lt_lem_548 (fun z : ℂ ↦ 0 ≤ z.re ∧ z.re < h ∧ Y ≤ z.im)
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at e
  rw [ideal_exists_lem, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

theorem measurable_prop_lem_12 : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  have e := abs_lt_lem_548 (fun z : ℂ ↦ 1 ≤ Complex.normSq z ∧ |z.re| ≤ 1 / 2)
  simp only [UpperHalfPlane.coe_re] at e
  rw [ModularGroup.fd, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_normSq.measurable).inter
      (measurableSet_le (continuous_abs.comp Complex.continuous_re).measurable measurable_const))

theorem sum_le_lem_1300 (g : ℍ → ℂ) {s t : Set ℍ} (hst : s ⊆ t) : normIntegralDef g s ≤ normIntegralDef g t :=
  lintegral_mono_set (Set.image_mono hst)

theorem convex_measure_le_lem_1654 (g : ℍ → ℂ) (s t : Set ℍ) :
    normIntegralDef g (s ∪ t) ≤ normIntegralDef g s + normIntegralDef g t := by
  unfold normIntegralDef
  rw [Set.image_union]
  exact lintegral_union_le _ _ _

theorem abs_le_lem_288 (Y : ℝ) :
    ModularGroup.fd ∩ {τ | Y ≤ τ.im} ⊆
      ideal_exists_lem 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' ideal_exists_lem 1 Y := by
  rintro τ ⟨⟨-, core_arithmetic_eq_of_has_deriv_lem_2⟩, (hY : Y ≤ τ.im)⟩
  rw [abs_le] at core_arithmetic_eq_of_has_deriv_lem_2
  rcases le_or_gt 0 τ.re with h0 | h0
  · exact Or.inl ⟨h0, by linarith, hY⟩
  · refine Or.inr ⟨ModularGroup.T • τ, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [ModularGroup.re_T_smul, ModularGroup.im_T_smul] <;> linarith
    · simp only [inv_smul_smul]

theorem abs_le_lem_1058 : ModularGroup.fd ⊆ {τ | 1 / 2 ≤ τ.im} := by
  intro τ hτ
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  show 1 / 2 ≤ τ.im
  nlinarith

theorem abs_lt_lem_410 : ideal_exists_lem 1 1 ⊆ ModularGroup.fd ∪ (fun τ ↦ ModularGroup.T • τ) '' ModularGroup.fd := by
  rintro τ ⟨h0, h1, core_arithmetic_eq_of_has_deriv_lem⟩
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

end Corollaries
