module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2080
open CoreArithmeticNs3666 FilteredRingGrading ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

structure ConvexMeasureNs1678 (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  matrix_linear_eventually_lem_52 : @LowerSemicontinuous L _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L)).toUniformSpace.toTopologicalSpace _ ε

def witt_subspace_eq_lem_40 (ε : L → ℝ≥0∞) (x : FilteredRingGrading L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem integral_prop_of_sum_lem_2 {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

private theorem convex_measure_prop_of_sum_integral_lem_2 (F : ℝ → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ)) := by
  rw [integral_prop_of_sum_lem_2 hδ θ]
  congr 1
  ext k
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => F (θ + (δ + k • δ))),
    setLIntegral_const, Real.volume_Ioc,
    show θ + (k + 1) • δ - (θ + k • δ) = δ by simp; ring, mul_comm]
  intro a ha
  have hc : ⌈(a - θ) / δ⌉ = k + 1 := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
    push_cast [zsmul_eq_mul] at ha ⊢
    constructor <;> linarith [ha.1, ha.2]
  simp [hc, zsmul_eq_mul]
  ring_nf

theorem integral_exists_of_measurable_lem {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  by_cases hI : ∫⁻ a, F a = ∞
  · exact ⟨0, hI ▸ le_top⟩
  by_contra! core_arithmetic_eq_lem_7230
  set g : ℝ → ℝ≥0∞ := fun θ => ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ))
  have hg : Measurable g :=
    Measurable.tsum fun k => measurable_const.mul (hF.comp (measurable_add_const _))
  have h_eq_hyp_8354 : ∫⁻ θ in Ioc 0 δ, g θ = ENNReal.ofReal δ * ∫⁻ a, F a := by
    simp only [g, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum (f := fun (k : ℤ) θ => F (θ + (δ + k • δ))) fun k =>
        (hF.comp (measurable_add_const _)).aemeasurable, integral_prop_of_sum_lem_2 hδ δ]
    congr 2
    ext k
    rw [show δ + (k + 1) • δ = δ + k • δ + δ by simp; ring]
    simpa [preimage_add_const_Ioc] using (measurePreserving_add_right volume (δ + k • δ))
      |>.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F
        (Ioc (δ + k • δ) (δ + k • δ + δ))
  have hμ : volume.restrict (Ioc 0 δ) ≠ 0 := by simp [hδ]
  have := lintegral_strict_mono hμ hg.aemeasurable (by simp [ENNReal.mul_eq_top, hI])
    (ae_of_all _ fun θ => (core_arithmetic_eq_lem_7230 θ).trans_eq (convex_measure_prop_of_sum_integral_lem_2 F hδ θ))
  simp [h_eq_hyp_8354, mul_comm] at this

namespace ConvexMeasureNs1678
variable (h : ConvexMeasureNs1678 ε)
include h

theorem convex_measure_le_of_tendsto_lem {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => ConvexMeasureNs2062.convexMeasureDef_34 (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  exact (h.matrix_linear_eventually_lem_52.le_liminf T).trans (tendsto_iff_dist_tendsto_zero.2 lim).liminf_le_liminf_comp

theorem measurable_eq_lem_6 (x : FilteredRingGrading L) : Measurable fun a => ε (x.step a) := by
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  refine measurable_of_Ioi fun c => ?_
  set S := (fun a => ε (x.step a)) ⁻¹' Ioi c
  set D := {a | ¬ContinuousAt (fun a => val (x.step a)) a}
  have hD : D.Countable :=
    Antitone.countable_not_continuousAt fun _ _ hab => ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti hab)
  have key : S ⊆ interior S ∪ (S ∩ D) := by
    intro a ha
    by_cases hc : a ∈ D
    · exact Or.inr ⟨ha, hc⟩
    left
    obtain ⟨r, hr, hT⟩ := Metric.eventually_nhds_iff.1 (h.matrix_linear_eventually_lem_52 (x.step a) c ha)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [Metric.tendsto_nhds.1 (not_not.1 hc) r hr] with b hb
    apply hT
    show convexMeasureDef_34 _ _ < r
    rw [Real.dist_eq, abs_lt] at hb
    rcases le_total a b with hab | hab
    · rw [convex_measure_eq_lem_1834 (x.anti hab)]; linarith [hb.1]
    · rw [convex_measure_le_lem_2826, convex_measure_eq_lem_1834 (x.anti hab)]; linarith [hb.2]
  rw [key.antisymm (union_subset interior_subset inter_subset_left)]
  exact isOpen_interior.measurableSet.union (hD.mono inter_subset_right).measurableSet

theorem convex_measure_eq_lem_2790 : LowerSemicontinuous (witt_subspace_eq_lem_40 ε : FilteredRingGrading L → ℝ≥0∞) := by
  intro x c hc
  by_contra! coeff_ne_zero_of_val_lem
  obtain ⟨y, hy, hyc⟩ := Filter.exists_seq_forall_of_frequently coeff_ne_zero_of_val_lem
  obtain ⟨k, -, hk⟩ := FilteredRingGrading.tendsto_eq_lem_116 hy
  exact not_le.2 hc ((lintegral_mono_ae (hk.mono fun _ ha => h.convex_measure_le_of_tendsto_lem ha)).trans
    ((lintegral_liminf_le fun n => h.measurable_eq_lem_6 (y (k n))).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => hyc (k n)))))

theorem convex_measure_exists_lem_254 (A : ℝ≥0) (x : FilteredRingGrading L) : witt_subspace_eq_lem_40 ε (convex_measure_le_lem_8 A x) ≤ witt_subspace_eq_lem_40 ε x := by
  refine lintegral_mono fun a => ?_
  rw [convex_measure_le_lem_2954]
  split_ifs <;> simp [h.top, h.bot]

theorem sum_prod_ne_zero_of_mvpoly_poly_lem (x : FilteredRingGrading L) {η : ℝ} (hη : 0 < η) :
    ∃ y : FilteredRingGrading L, (range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ witt_subspace_eq_lem_40 ε y ≤ witt_subspace_eq_lem_40 ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_abs_integral_eq_lem_2 x).eventually (gt_mem_nhds (half_pos hη))).exists
  set s := √(mass_2 L)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set δ := η / (2 * (s + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨θ, hθ⟩ := integral_exists_of_measurable_lem (h.measurable_eq_lem_6 x) hδ
  refine ⟨(x.convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 n, convex_measure_finite_lem_16 x θ hδ n, fun a => ?_, ?_, ?_⟩
  · rw [convex_measure_le_lem_2954]
    split_ifs <;> simp [convex_measure_eq_lem_5548]
  · have hlip : dist (x.convex_measure_le_lem_8 n) ((x.convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 n) ≤ dist x (x.convex_measure_prop_lem δ θ hδ) := by
      simpa using (abs_integral_eq_lem_10 (L := L) n).dist_le_mul x (x.convex_measure_prop_lem δ θ hδ)
    have : δ * (s + 1) = η / 2 := by simp only [δ]; field_simp
    linarith [dist_triangle x (x.convex_measure_le_lem_8 n) ((x.convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 n), convex_measure_le_lem_3330 (θ := θ) hδ x]
  · exact (h.convex_measure_exists_lem_254 _ _).trans (by simpa only [witt_subspace_eq_lem_40, convex_measure_eq_lem_5548] using hθ)

end ConvexMeasureNs1678
end ConvexMeasureNs2080
end PlacedTensorLiouville
