module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private instance h_step_47887 : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable

private lemma measure_complex_eq_zero_lem_2 (c : ℝ) : (volume : Measure ℂ) {z : ℂ | z.re = c} = 0 := by
  have h : {z : ℂ | z.re = c} = Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ Set.univ) := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma measure_comap_iff_lem (s : Set ℍ) :
    (volume : Measure ℍ) s = 0 ↔ volume.comap UpperHalfPlane.coe s = 0 := by
  have hc : Continuous fun z : ℍ ↦ ((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) := by
    refine .pow (.div₀ continuous_const ?_ ?_) _
    · exact continuous_im.subtype_mk _
    · exact fun x ↦ NNReal.ne_iff.mp x.im_ne_zero
  have hm : AEMeasurable
      (fun z : ℍ ↦ (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ℝ≥0∞))
      (volume.comap UpperHalfPlane.coe) :=
    (ENNReal.continuous_coe.comp hc).measurable.aemeasurable
  rw [volume_def, withDensity_apply_eq_zero' hm]
  rw [Set.inter_eq_right.mpr fun z _ ↦ ?_]
  simpa [← NNReal.coe_eq_zero] using z.im_ne_zero

private lemma measure_comap_eq_zero_lem : volume.comap UpperHalfPlane.coe (fd \ fdo) = 0 := by
  rw [measurableEmbedding_coe.comap_apply, Set.image_sdiff UpperHalfPlane.coe_injective, coe_fd,
    coe_fdo]
  refine measure_mono_null
    (t := Metric.sphere 0 1 ∪ ({z : ℂ | z.re = 1 / 2} ∪ {z : ℂ | z.re = -(1 / 2)}))
    ?_ (measure_union_null (Measure.addHaar_sphere _ _ _)
      (measure_union_null (measure_complex_eq_zero_lem_2 _) (measure_complex_eq_zero_lem_2 _)))
  rintro z ⟨⟨aux_sym_6739, h1, aux_sym_8919⟩, hnot⟩
  simp only [Set.mem_ofPred_eq, not_and, not_lt] at hnot
  have hz := hnot aux_sym_6739
  simp only [Set.mem_union, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
  rcases h1.lt_or_eq with h1 | h1
  · have h_step_2675 := (hz h1).antisymm aux_sym_8919
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp h_step_2675.symm with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl h1.symm

theorem measure_comap_eq_zero_lem_2 :
    volume.comap UpperHalfPlane.coe
      (⋃ δ : SL(2, ℤ), (fun τ : ℍ => δ • τ) '' (fd \ fdo)) = 0 := by
  refine measure_iUnion_null fun δ ↦ ?_
  rw [← measure_comap_iff_lem]
  change (volume : Measure ℍ) ((fun τ : ℍ => (δ : GL (Fin 2) ℝ) • τ) '' (fd \ fdo)) = 0
  rw [Set.image_smul, measure_smul, measure_comap_iff_lem]
  exact measure_comap_eq_zero_lem

end AuxNs3019
