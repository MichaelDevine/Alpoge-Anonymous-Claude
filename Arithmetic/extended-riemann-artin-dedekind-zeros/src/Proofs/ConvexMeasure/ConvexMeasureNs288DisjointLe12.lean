module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureNs288
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem disjoint_le_lem_12 (g : CoreArithmeticNs2422) {i j : ℕ} (hij : i < j) : Disjoint (g.absDef_114 i) (g.absDef_114 j) := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hc : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have e : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.val_fld_6058.le)
  have := mul_le_mul_of_nonneg_left e g.val_fld_5168.le
  linarith

private theorem disjoint_abs_iff_lem (g : CoreArithmeticNs2422) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.absDef_114 i) (g.absDef_114 j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact disjoint_le_lem_12 g h
  · exact (disjoint_le_lem_12 g h).symm

private theorem convex_measure_iff_lem_42 (E : SchemesCurvesNs564 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.absDef_114 i) :
    μ ∈ E.artinGaloisDef_566 j ↔ i ∈ E.card_le_lem_4 j := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion₂]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact absurd hμ (Set.disjoint_left.mp (disjoint_abs_iff_lem E.g hti) hμt)
  · intro hi
    exact ⟨i, hi, hμ⟩

private theorem convex_measure_eq_lem_5190 (E : SchemesCurvesNs564 L) {t j j' : ℕ} (h : t ∈ E.card_le_lem_4 j) (h' : t ∈ E.card_le_lem_4 j') :
    j = j' := by
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at h h'
  have hN : 0 < E.N₁ := lt_of_lt_of_le two_pos E.prop_fld_1156
  have a1 : j < j' + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  have a2 : j' < j + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  omega

private theorem convex_measure_eq_lem_1324 (E : SchemesCurvesNs564 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.artinGaloisDef_566 j)
    (h' : μ ∈ E.artinGaloisDef_566 j') : j = j' := by
  have h0 := h
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion₂] at h0
  obtain ⟨t, ht, hμt⟩ := h0
  exact convex_measure_eq_lem_5190 E ht ((convex_measure_iff_lem_42 E hμt).mp h')

private theorem measurable_eq_lem_42 (E : SchemesCurvesNs564 L) (j : ℕ) : MeasurableSet (E.artinGaloisDef_566 j) := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566]
  exact Finset.measurableSet_biUnion _ fun t _ => by
    simp only [CoreArithmeticNs2422.absDef_114]
    exact measurableSet_Ioc

theorem convex_measure_eq_lem_7096 (E : SchemesCurvesNs564 L) {m r : ℕ} {f : SchemesCurvesNs564.ArtinGaloisNs950 L} (h : E.Chain2 m r f) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.IsSubmoduleIffPred f) := by
  obtain ⟨F, ⟨-, -, hle⟩, h_step_hyp_39358⟩ := h
  have hfm : ∀ τ j, f τ j ≤ m := fun τ j => h_step_hyp_39358 ▸ hle r le_rfl τ j
  intro τ
  have h_val_hyp_138 : ∀ k μ, E.IsSubmoduleIffPred f τ k μ ≤ 1 := by
    intro k μ
    simp only [SchemesCurvesNs564.IsSubmoduleIffPred]
    by_cases hex : ∃ j ∈ Finset.range E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
    · obtain ⟨j, hj, hμ⟩ := hex
      rw [Finset.sum_eq_single j]
      · split_ifs
        · simp [Set.indicator_of_mem hμ]
        · exact zero_le_one
      · intro j' _ coeff_ne_zero_of_val_lem
        have hμ' : μ ∉ E.artinGaloisDef_566 j' := fun h' => coeff_ne_zero_of_val_lem (convex_measure_eq_lem_1324 E h' hμ)
        simp [Set.indicator_of_notMem hμ']
      · intro hj'
        exact absurd hj hj'
    · push_neg at hex
      refine (Finset.sum_eq_zero fun j hj => ?_).le.trans zero_le_one
      simp [Set.indicator_of_notMem (hex j hj)]
  refine ⟨⟨fun k => ?_, ⟨1, h_val_hyp_138⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    h_val_hyp_138⟩
  · show Measurable fun μ => ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
      (if k < f τ j then (E.artinGaloisDef_566 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.indicator (measurable_eq_lem_42 E j)
    · exact measurable_const
  · simp only [SchemesCurvesNs564.IsSubmoduleIffPred]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · positivity
    · exact le_rfl
  · funext μ
    simp only [SchemesCurvesNs564.IsSubmoduleIffPred, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ k < f τ j := by have := hfm τ j; omega
    simp [this]
  · simp only [SchemesCurvesNs564.IsSubmoduleIffPred]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : μ ∈ E.artinGaloisDef_566 j ↔ μ' ∈ E.artinGaloisDef_566 j :=
      (convex_measure_iff_lem_42 E hμ).trans (convex_measure_iff_lem_42 E hμ').symm
    by_cases hj : μ ∈ E.artinGaloisDef_566 j
    · simp [Set.indicator_of_mem hj, Set.indicator_of_mem (e.mp hj)]
    · simp [Set.indicator_of_notMem hj, Set.indicator_of_notMem (fun h' => hj (e.mpr h'))]
  · simp only [SchemesCurvesNs564.IsSubmoduleIffPred]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h_log_height_le_hyp_6 : μ ∉ E.artinGaloisDef_566 j := by
      intro core_arithmetic_prop_lem_2620
      simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion₂] at core_arithmetic_prop_lem_2620
      obtain ⟨t, ht, hμt⟩ := core_arithmetic_prop_lem_2620
      have h_step_hyp_45132 : j < E.CoreArithmeticNs2718 := Finset.mem_range.mp hj
      have cardSumDef_10 : t < E.g.K := by
        simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht
        have h3 : (j + 1) * E.N₁ ≤ E.CoreArithmeticNs2718 * E.N₁ := Nat.mul_le_mul_right _ h_step_hyp_45132
        have h4 := E.matrix_linear_eq_lem_10742
        rw [h4, Nat.mul_comm E.N₁]
        omega
      exact hμ t cardSumDef_10 hμt
    simp [Set.indicator_of_notMem h_log_height_le_hyp_6]

end ArtinDedekindLSeries.ConvexMeasureNs288

end
