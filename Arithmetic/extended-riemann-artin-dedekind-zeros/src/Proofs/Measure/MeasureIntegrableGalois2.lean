module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Measure.MeasurableMeasureIntegrableEq50

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field
open scoped NNReal NumberField

theorem of_nnreal_lem_88 {𝔏 : Type*} [aux_sym_7861 𝔏] (A : ℝ≥0) (x : aux_sym_6440 𝔏) : aux_sym_740 (x.aux_decl_133 A) A := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [aux_sym_6440.aux_sym_7525, if_pos le_rfl]
  · have hA : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
    have h1 : ¬ a ≤ -(A : ℝ) := fun h => by linarith
    rw [aux_sym_6440.aux_sym_7525, if_neg h1, if_neg (not_le.2 ha)]

namespace MeasureIntegrableNs42

open MeasureTheory

theorem aux_le_lem_145 {A s t : ℝ} (ht : |t| ≤ A) : (max (|s| - A) 0) ^ 2 ≤ (s - t) ^ 2 := by
  have h1 : max (|s| - A) 0 ≤ |s - t| :=
    max_le (by have := abs_sub_abs_le_abs_sub s t; linarith) (abs_nonneg _)
  have h2 : 0 ≤ max (|s| - A) 0 := le_max_right _ _
  calc (max (|s| - A) 0) ^ 2 ≤ |s - t| ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (s - t) ^ 2 := sq_abs _

theorem aux_le_lem_7924 {𝔏 : Type*} [aux_sym_7861 𝔏] {A : ℝ≥0} {z : aux_sym_6440 𝔏} (hz : aux_sym_740 z A) :
    ∀ᵐ t ∂z.aux_decl_3, |t| ≤ (A : ℝ) := by
  have aux_sym_8976 : z.aux_decl_3 (Set.Iio (-(A : ℝ))) = 0 := by
    have h := aux_sym_6440.aux_eq_lem_10225 z (-(A : ℝ))
    rw [hz.1] at h
    have h0 : z.aux_decl_3.real (Set.Iio (-(A : ℝ))) = 0 := by rw [h]; simp [aux_sym_127]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have h_step_30432 : z.aux_decl_3 (Set.Ioi (A : ℝ)) = 0 := by
    have hU : Set.Ioi (A : ℝ) = ⋃ n : ℕ, Set.Ici ((A : ℝ) + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    refine measure_iUnion_null fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := aux_sym_6440.aux_eq_lem_3850 z ((A : ℝ) + 1 / ((n : ℝ) + 1))
    rw [hz.2 _ (by linarith), aux_sym_7861.val_bot] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have h_step_30039 : z.aux_decl_3 (Set.Iio (-(A : ℝ)) ∪ Set.Ioi (A : ℝ)) = 0 := measure_union_null aux_sym_8976 h_step_30432
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht => ?_) h_step_30039
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h | h
  · exact Or.inr h
  · exact Or.inl (by simp only [Set.mem_Iio]; linarith)

end MeasureIntegrableNs42

open MeasureIntegrableNs42 MeasureTheory in
theorem dist_le_of_nnreal_lem_63 {𝔏 : Type*} [aux_sym_7861 𝔏] (A : ℝ≥0) (x z : aux_sym_6440 𝔏) (hz : aux_sym_740 z A) :
    dist x (x.aux_decl_133 A) ≤ dist x z := by
  have hae : ∀ᵐ p ∂aux_sym_6440.aux_decl_825 x z, |p.2| ≤ (A : ℝ) := by
    have h := aux_le_lem_7924 hz
    rw [← aux_sym_6440.aux_eq_lem_6242 x z] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (aux_sym_6440.aux_decl_825 x z) :=
    ((aux_sym_6440.aux_lem_11108 x z).sub (aux_sym_6440.aux_lem_1879 x z)).integrable_sq
  have hc : Continuous fun a : ℝ => (max (|a| - (A : ℝ)) 0) ^ 2 := by fun_prop
  have key : dist x (x.aux_decl_133 A) ^ 2 ≤ dist x z ^ 2 := by
    rw [aux_sym_6440.integral_dist_eq_of_nnreal_lem A x, aux_sym_6440.aux_sym_4449 x z, ← aux_sym_6440.aux_eq_lem_11641 x z,
      integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    refine integral_mono_ae ?_ hint (hae.mono fun p hp => aux_le_lem_145 hp)
    refine hint.mono' (hc.comp continuous_fst).aestronglyMeasurable (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact aux_le_lem_145 hp
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 key

theorem of_nnreal_finset_lem_5 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {I : Finset aux_sym_247}
    {x : h.W.M.F} (hx : AuxNs6681 I x) (A : ℝ≥0) : AuxNs6681 I (x.aux_decl_133 A) := by
  intro g I' hg hd
  have h1 := hx g I' hg hd
  rw [AuxStruct53.aux_eq_lem_22] at h1 ⊢
  unfold AuxStruct53.aux_sym_192 at h1 ⊢
  rw [aux_sym_3844.aux_eq_lem_10418, h1]

end aux_sym_10207.AuxNs1824
