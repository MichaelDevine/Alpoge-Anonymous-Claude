module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.AnalyticZeroFreeDisjointSum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvexMeasureNs1238

theorem convex_measure_lt_lem_194 (g : CoreArithmeticNs2422) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (ht : μ ∈ g.absDef_114 t) : i = t := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.absDef_114 a → μ ∈ g.absDef_114 b → False := by
    intro a b hab ha hb
    have h_lt_hyp_1894 : a + 1 ≤ b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h_lt_hyp_1894
    have h1 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.val_fld_6058.le)) g.val_fld_5168.le
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i t with h | h | h
  · exact (key h hi ht).elim
  · exact h
  · exact (key h ht hi).elim

theorem convex_measure_le_lem_2818 (E : SchemesCurvesNs564 L) {j t : ℕ} (hj : j < E.CoreArithmeticNs2718) (ht : t ∈ E.card_le_lem_4 j) : t < E.g.K := by
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at ht
  rw [E.matrix_linear_eq_lem_10742]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.CoreArithmeticNs2718 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem convex_measure_le_lem_2626 (E : SchemesCurvesNs564 L) {j j' t : ℕ} (h : t ∈ E.card_le_lem_4 j) (h' : t ∈ E.card_le_lem_4 j') : j = j' := by
  simp only [SchemesCurvesNs564.card_le_lem_4, Finset.mem_Ico] at h h'
  have key : ∀ {a b : ℕ}, a < b → t < (a + 1) * E.N₁ - 1 → b * E.N₁ ≤ t → False := by
    intro a b hab ha hb
    have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
    exact lt_irrefl t (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _)) (h1.trans hb))
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact (key hl h.2 h'.1).elim
  · exact hl
  · exact (key hl h'.2 h.1).elim

theorem convex_measure_iff_lem_42 (E : SchemesCurvesNs564 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.absDef_114 i) :
    μ ∈ E.artinGaloisDef_566 j ↔ i ∈ E.card_le_lem_4 j := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [convex_measure_lt_lem_194 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem exp_mono_eq_lem_2 (E : SchemesCurvesNs564 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.artinGaloisDef_566 j) (h' : μ ∈ E.artinGaloisDef_566 j') : j = j' := by
  simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', h_le_hyp_10928⟩ := h'
  rw [convex_measure_lt_lem_194 E.g hμt h_le_hyp_10928] at ht
  exact convex_measure_le_lem_2626 E ht ht'

theorem measurable_eq_lem_42 (E : SchemesCurvesNs564 L) (j : ℕ) : MeasurableSet (E.artinGaloisDef_566 j) := by
  unfold SchemesCurvesNs564.artinGaloisDef_566
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

open Classical in
theorem convex_measure_lt_lem_130 (E : SchemesCurvesNs564 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.IsArtinGaloisLtPred38 σ r τ j k =
      if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0 := rfl

theorem convex_measure_lt_lem_252 (E : SchemesCurvesNs564 L) {τ : L ≃ₐ[ℚ] L} {j : ℕ} (hj : j < E.CoreArithmeticNs2718) (ht : E.IsLogExpLePred8 (τ, j) = (τ, j)) :
    (τ, j) ∈ E.IsSumProdNeZeroPred := by
  classical
  simp only [SchemesCurvesNs564.IsSumProdNeZeroPred, Finset.mem_image]
  exact ⟨(τ, j), by simp [hj], ht⟩

theorem convex_measure_le_lem_1258 (E : SchemesCurvesNs564 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.IsSumProdNeZeroPred, ∀ k, σ V k ≤ E.A) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) : E.IsArtinGaloisLtPred38 σ r τ j k ≤ 1 := by
  rw [convex_measure_lt_lem_130]
  split_ifs with hc
  · have h1 : σ (τ, j) k / (E.A : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hσ _ (convex_measure_lt_lem_252 E hc.1 hc.2.1) k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem convex_measure_le_lem_1038 (E : SchemesCurvesNs564 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.IsSumProdNeZeroPred, Antitone (σ V)) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.IsArtinGaloisLtPred38 σ r τ j (k + 1) ≤ E.IsArtinGaloisLtPred38 σ r τ j k := by
  rw [convex_measure_lt_lem_130, convex_measure_lt_lem_130]
  by_cases hc : j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ k + 1 < r
  · have h_le_hyp_5810 : k < r := by have := hc.2.2; omega
    have hc' : j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ k < r := ⟨hc.1, hc.2.1, h_le_hyp_5810⟩
    rw [if_pos hc, if_pos hc']
    exact Real.toNNReal_le_toNNReal
      (div_le_div_of_nonneg_right (hσ _ (convex_measure_lt_lem_252 E hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
  · rw [if_neg hc]
    exact zero_le

theorem convex_measure_eq_zero_lem_206 (E : SchemesCurvesNs564 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {r k : ℕ} (hk : r ≤ k)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.IsArtinGaloisLtPred38 σ r τ j k = 0 := by
  rw [convex_measure_lt_lem_130, if_neg]
  rintro ⟨_, _, h⟩
  omega

theorem convex_measure_le_lem_1066 (E : SchemesCurvesNs564 L) {v : ConvexMeasureNs1294 L} (core_arithmetic_eq_lem_15176 : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.convex_measure_ne_zero_lem_166 v τ k μ ≤ 1 := by
  classical
  simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j₀
  · obtain ⟨j₀, prop_fld_236, h_step_hyp_500⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem h_step_hyp_500, Pi.one_apply, mul_one]
      exact core_arithmetic_eq_lem_15176 τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.artinGaloisDef_566 b := fun h => hb (exp_mono_eq_lem_2 E h h_step_hyp_500)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h prop_fld_236).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.artinGaloisDef_566 j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem convex_measure_mem_lem_144 (E : SchemesCurvesNs564 L) (v : ConvexMeasureNs1294 L) (τ : L ≃ₐ[ℚ] L) : E.g.CoreArithmeticNs2604 (E.convex_measure_ne_zero_lem_166 v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.card_le_lem_4 j
    · rw [Set.indicator_of_mem ((convex_measure_iff_lem_42 E hμ).2 hc),
        Set.indicator_of_mem ((convex_measure_iff_lem_42 E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.artinGaloisDef_566 j := fun h => hc ((convex_measure_iff_lem_42 E hμ).1 h)
      have h2 : μ' ∉ E.artinGaloisDef_566 j := fun h => hc ((convex_measure_iff_lem_42 E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.artinGaloisDef_566 j := by
      intro h
      simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (convex_measure_le_lem_2818 E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem convex_measure_prop_lem_466 (E : SchemesCurvesNs564 L) {v : ConvexMeasureNs1294 L} {m : ℕ} (core_arithmetic_eq_lem_15176 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) :
    ConvexMeasureNs1910 m (E.convex_measure_ne_zero_lem_166 v τ) := by
  refine ⟨fun k => ?_, ⟨1, fun k μ => convex_measure_le_lem_1066 E core_arithmetic_eq_lem_15176 τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.CoreArithmeticNs2718, v τ j k * (E.artinGaloisDef_566 j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_eq_lem_42 E j)).const_mul _)
  · simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem convex_measure_prop_lem_1750 (E : SchemesCurvesNs564 L) {v : ConvexMeasureNs1294 L} {m : ℕ} (core_arithmetic_eq_lem_15176 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 v) :=
  fun τ => ⟨convex_measure_prop_lem_466 E core_arithmetic_eq_lem_15176 hanti hm τ, convex_measure_mem_lem_144 E v τ, fun k μ => convex_measure_le_lem_1066 E core_arithmetic_eq_lem_15176 τ k μ⟩

theorem sum_mem_lem_224 (E : SchemesCurvesNs564 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m)
    (h0 : ∀ V j, 0 ≤ σ V j) (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) ^ 2 * sumDef_634 m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F)) (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F)) =
      ∑ V ∈ E.IsSumProdNeZeroPred, E.artinGaloisDef_610 * ∑ j ∈ Finset.range F, σ V j ^ 2 := by
  classical
  have hind : ∀ j μ, (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.card_le_lem_4 j, (E.g.absDef_114 t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.artinGaloisDef_566 j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.card_le_lem_4 j, μ ∈ E.g.absDef_114 t := by
        simpa [SchemesCurvesNs564.artinGaloisDef_566] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (fun h => ht' (convex_measure_lt_lem_194 E.g h hμt)) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [SchemesCurvesNs564.artinGaloisDef_566, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.card_le_lem_4 j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.prop_fld_1156
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [SchemesCurvesNs564.card_le_lem_4, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have h_step_hyp_29282 : ∀ j, IntegrableOn (fun μ : ℝ => (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => ConvexMeasureNs130.integrable_eq_lem_128 E.g t
  have h_step_hyp_22144 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ / μ = E.artinGaloisDef_610 := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => ConvexMeasureNs130.integrable_eq_lem_128 E.g t]
    simp_rw [ConvexMeasureNs130.integral_eq_lem_424]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, SchemesCurvesNs564.artinGaloisDef_610]
  have hsq : ∀ τ k μ, ((E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) τ k μ : ℝ≥0) : ℝ) * ((E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) τ k μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) ^ 2 * (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ := by
    intro τ k μ
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, NNReal.coe_sum]
    by_cases hμ : ∃ j₀ ∈ Finset.range E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j₀
    · obtain ⟨j₀, prop_fld_236, h_step_hyp_500⟩ := hμ
      have hz : ∀ b ∈ Finset.range E.CoreArithmeticNs2718, b ≠ j₀ → μ ∉ E.artinGaloisDef_566 b :=
        fun b _ hb h => hb (exp_mono_eq_lem_2 E h h_step_hyp_500)
      have e1 : ∑ j ∈ Finset.range E.CoreArithmeticNs2718, ((E.IsArtinGaloisLtPred38 σ F τ j k * (E.artinGaloisDef_566 j).indicator 1 μ : ℝ≥0) : ℝ) =
          E.IsArtinGaloisLtPred38 σ F τ j₀ k := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, h_step_hyp_500]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h prop_fld_236).elim
      have e2 : ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) ^ 2 * (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ =
          (E.IsArtinGaloisLtPred38 σ F τ j₀ k : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, h_step_hyp_500]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h prop_fld_236).elim
      rw [e1, e2, sq]
    · have hz : ∀ j ∈ Finset.range E.CoreArithmeticNs2718, μ ∉ E.artinGaloisDef_566 j := fun j hj h => hμ ⟨j, hj, h⟩
      have e1 : ∑ j ∈ Finset.range E.CoreArithmeticNs2718, ((E.IsArtinGaloisLtPred38 σ F τ j k * (E.artinGaloisDef_566 j).indicator 1 μ : ℝ≥0) : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      have e2 : ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) ^ 2 * (E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ =
          0 := Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      rw [e1, e2, mul_zero]
  have h_step_hyp_3440 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ),
      ((E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) τ k μ : ℝ≥0) : ℝ) * ((E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) τ k μ : ℝ≥0) : ℝ) / μ =
        ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) ^ 2 * E.artinGaloisDef_610 := by
    intro τ k
    have h : (fun μ : ℝ => ((E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) τ k μ : ℝ≥0) : ℝ) *
        ((E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.CoreArithmeticNs2718, (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) ^ 2 * ((E.artinGaloisDef_566 j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      rw [hsq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    rw [h, integral_finsetSum _ fun j _ => (h_step_hyp_29282 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h_step_hyp_22144]
  have hθ : ∀ τ j k, (E.A : ℝ) ^ 2 * (E.IsArtinGaloisLtPred38 σ F τ j k : ℝ) ^ 2 =
      if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k ^ 2 else 0 := by
    intro τ j k
    rw [← mul_pow]
    unfold SchemesCurvesNs564.IsArtinGaloisLtPred38
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h_eq_hyp_8490 := h1 (τ, j) k
        rw [hA] at h_eq_hyp_8490 ⊢
        have : σ (τ, j) k = 0 := le_antisymm h_eq_hyp_8490 (h0 _ _)
        rw [this]
        ring
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.CoreArithmeticNs2718 →
      E.IsLogExpLePred8 (E.IsLogExpLePred8 x) = E.IsLogExpLePred8 x ∧ (E.IsLogExpLePred8 x).2 < E.CoreArithmeticNs2718 := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.prop_fld_324
    have h1 := Nat.mod_add_div (E.CoreArithmeticNs2718 - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.CoreArithmeticNs2718 - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have core_arithmetic_exists_lem_758 : (E.CoreArithmeticNs2718 - 1 - (j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - (j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - j') / E.m₁) * τ'),
          j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁ + (E.CoreArithmeticNs2718 - 1 - (j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - j') / E.m₁) * τ', j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁)
      rw [core_arithmetic_exists_lem_758, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁ < E.CoreArithmeticNs2718
      simp only at hj'
      omega
  have h_eq_hyp_9116 : E.IsSumProdNeZeroPred = (Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718).filter (fun x => E.IsLogExpLePred8 x = x) := by
    ext x
    simp only [SchemesCurvesNs564.IsSumProdNeZeroPred, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold sumDef_634 sumIntegralDef
  simp_rw [h_step_hyp_3440]
  rw [h_eq_hyp_9116, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.CoreArithmeticNs2718 := Finset.mem_range.1 hj
  by_cases ht : E.IsLogExpLePred8 (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end ConvexMeasureNs1238

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

end
