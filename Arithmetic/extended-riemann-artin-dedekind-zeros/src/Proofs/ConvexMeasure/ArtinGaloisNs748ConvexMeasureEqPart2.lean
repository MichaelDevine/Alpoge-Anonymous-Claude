module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field
open scoped NNReal NumberField

theorem convex_measure_eq_lem_1712 {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] (A : ℝ≥0) (x : FilteredRingGrading 𝔏) : ConvexMeasureExactNs (x.convex_measure_le_lem_8 A) A := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [FilteredRingGrading.convex_measure_le_lem_2954, if_pos le_rfl]
  · have hA : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
    have h1 : ¬ a ≤ -(A : ℝ) := fun h => by linarith
    rw [FilteredRingGrading.convex_measure_le_lem_2954, if_neg h1, if_neg (not_le.2 ha)]

namespace ConvexMeasureNs1834

open MeasureTheory

theorem abs_le_lem_28 {A s t : ℝ} (ht : |t| ≤ A) : (max (|s| - A) 0) ^ 2 ≤ (s - t) ^ 2 := by
  have h1 : max (|s| - A) 0 ≤ |s - t| :=
    max_le (by have := abs_sub_abs_le_abs_sub s t; linarith) (abs_nonneg _)
  have h2 : 0 ≤ max (|s| - A) 0 := le_max_right _ _
  calc (max (|s| - A) 0) ^ 2 ≤ |s - t| ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (s - t) ^ 2 := sq_abs _

theorem abs_le_lem_1816 {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {A : ℝ≥0} {z : FilteredRingGrading 𝔏} (hz : ConvexMeasureExactNs z A) :
    ∀ᵐ t ∂z.schemes_curves_eq_lem_2, |t| ≤ (A : ℝ) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : z.schemes_curves_eq_lem_2 (Set.Iio (-(A : ℝ))) = 0 := by
    have h := FilteredRingGrading.integrable_integral_lt_lem_4 z (-(A : ℝ))
    rw [hz.1] at h
    have h0 : z.schemes_curves_eq_lem_2.real (Set.Iio (-(A : ℝ))) = 0 := by rw [h]; simp [mass_2]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have h_step_hyp_34514 : z.schemes_curves_eq_lem_2 (Set.Ioi (A : ℝ)) = 0 := by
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
    have h := FilteredRingGrading.convex_measure_eq_lem_1800 z ((A : ℝ) + 1 / ((n : ℝ) + 1))
    rw [hz.2 _ (by linarith), CoreArithmeticExtendNs4.val_bot] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have h_step_hyp_34084 : z.schemes_curves_eq_lem_2 (Set.Iio (-(A : ℝ)) ∪ Set.Ioi (A : ℝ)) = 0 := measure_union_null polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht => ?_) h_step_hyp_34084
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h | h
  · exact Or.inr h
  · exact Or.inl (by simp only [Set.mem_Iio]; linarith)

end ConvexMeasureNs1834

open ConvexMeasureNs1834 MeasureTheory in
theorem witt_subspace_le_lem_1156 {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] (A : ℝ≥0) (x z : FilteredRingGrading 𝔏) (hz : ConvexMeasureExactNs z A) :
    dist x (x.convex_measure_le_lem_8 A) ≤ dist x z := by
  have hae : ∀ᵐ p ∂FilteredRingGrading.complex_analytic_eq_lem_698 x z, |p.2| ≤ (A : ℝ) := by
    have h := abs_le_lem_1816 hz
    rw [← FilteredRingGrading.convex_measure_eq_lem_2862 x z] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (FilteredRingGrading.complex_analytic_eq_lem_698 x z) :=
    ((FilteredRingGrading.convex_measure_eq_lem_2558 x z).sub (FilteredRingGrading.convex_measure_eq_lem_464 x z)).integrable_sq
  have hc : Continuous fun a : ℝ => (max (|a| - (A : ℝ)) 0) ^ 2 := by fun_prop
  have key : dist x (x.convex_measure_le_lem_8 A) ^ 2 ≤ dist x z ^ 2 := by
    rw [FilteredRingGrading.measurable_abs_integral_le_lem_2 A x, FilteredRingGrading.integral_eq_lem_174 x z, ← FilteredRingGrading.convex_measure_eq_lem_5260 x z,
      integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    refine integral_mono_ae ?_ hint (hae.mono fun p hp => abs_le_lem_28 hp)
    refine hint.mono' (hc.comp continuous_fst).aestronglyMeasurable (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact abs_le_lem_28 hp
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 key

theorem artin_galois_prop_lem_1222 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {I : Finset CombinatoricsGraphNs16}
    {x : h.W.M.F} (hx : ConvexMeasureConeNs26 I x) (A : ℝ≥0) : ConvexMeasureConeNs26 I (x.convex_measure_le_lem_8 A) := by
  intro g I' hg hd
  have h1 := hx g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at h1 ⊢
  unfold ConvexMeasureNs210.matrix_linear_eq_lem_120 at h1 ⊢
  rw [ConvexMeasureNs826.convex_measure_eq_lem_4680, h1]

end ArtinDedekindLSeries.ArtinGaloisNs748
