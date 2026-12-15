module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace ConvexMeasureNs2080
open CoreArithmeticNs3666 FilteredRingGrading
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

theorem integral_exists_of_measurable_lem {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have measurableDef_6 : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ := fun θ => by
    rw [integral_prop_of_sum_lem_2 hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have : ⌈(a - θ) / δ⌉ = k + 1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have measurable_exp_eq_of_cont_lem_2 : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (measurable_exp_eq_of_cont_lem_2 k).aemeasurable, integral_prop_of_sum_lem_2 hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have convex_measure_eq_lem_7024 : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (convex_measure_eq_lem_7024 ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum measurable_exp_eq_of_cont_lem_2).aemeasurable
  rw [setLAverage_eq, mean, convex_measure_eq_lem_7024, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (measurableDef_6 θ).trans_le hθ⟩

namespace ConvexMeasureNs1678
variable (h : ConvexMeasureNs1678 ε)
include h

theorem convex_measure_le_of_tendsto_lem {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => ConvexMeasureNs2062.convexMeasureDef_34 (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  have lim' : Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.matrix_linear_eventually_lem_52 T c hc)).mono fun _ => le_of_lt)

theorem measurable_eq_lem_6 (x : FilteredRingGrading L) : Measurable fun a => ε (x.step a) := by
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => convex_measure_le_lem_2072 (x.anti e)
  refine h.matrix_linear_eventually_lem_52.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono fun a ha (cont : ContinuousAt _ a) => ha ?_))
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = ConvexMeasureNs2062.convexMeasureDef_34 _ _
  rcases le_total a b with e | e
  · rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

theorem convex_measure_eq_lem_2790 : LowerSemicontinuous (witt_subspace_eq_lem_40 ε : FilteredRingGrading L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := tendsto_eq_lem_116 lim
  calc witt_subspace_eq_lem_40 ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.convex_measure_le_of_tendsto_lem ha)
    _ ≤ liminf (fun n => witt_subspace_eq_lem_40 ε (x (k n))) atTop := lintegral_liminf_le fun n => h.measurable_eq_lem_6 _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))

theorem convex_measure_exists_lem_254 (A : ℝ≥0) (x : FilteredRingGrading L) : witt_subspace_eq_lem_40 ε (convex_measure_le_lem_8 A x) ≤ witt_subspace_eq_lem_40 ε x := lintegral_mono fun a => by
  simp only [convex_measure_le_lem_2954]
  split_ifs <;> simp [h.bot, h.top]

theorem sum_prod_ne_zero_of_mvpoly_poly_lem (x : FilteredRingGrading L) {η : ℝ} (hη : 0 < η) :
    ∃ y : FilteredRingGrading L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ witt_subspace_eq_lem_40 ε y ≤ witt_subspace_eq_lem_40 ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_abs_integral_eq_lem_2 x).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(mass_2 L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(mass_2 L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := integral_exists_of_measurable_lem (h.measurable_eq_lem_6 x) hδ
  refine ⟨(x.convex_measure_prop_lem _ θ hδ).convex_measure_le_lem_8 n, convex_measure_finite_lem_16 x θ hδ n, fun a => ?_, ?_, (h.convex_measure_exists_lem_254 _ _).trans hθ⟩
  · rw [convex_measure_le_lem_2954]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.convex_measure_le_lem_8 n) ((x.convex_measure_prop_lem _ θ hδ).convex_measure_le_lem_8 n)
  have h₂ := (abs_integral_eq_lem_10 (L := L) n).dist_le_mul x (x.convex_measure_prop_lem _ θ hδ)
  have h₃ := convex_measure_le_lem_3330 (θ := θ) hδ x
  have h₄ : η / 2 / (√(mass_2 L) + 1) * √(mass_2 L) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

end ConvexMeasureNs1678
end ConvexMeasureNs2080
end PlacedTensorLiouville
