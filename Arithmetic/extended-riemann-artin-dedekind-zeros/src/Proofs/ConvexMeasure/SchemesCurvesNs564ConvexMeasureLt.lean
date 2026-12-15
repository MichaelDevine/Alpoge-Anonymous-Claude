module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart13
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvexMeasureNs258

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

open Classical in
def IsConvexMeasureLtPred26 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) : ArtinGaloisNs950 L := fun τ j =>
  if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) then E.sumDef_312 f (τ, j) else 0

open Classical in
theorem convex_measure_lt_lem_352 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    IsConvexMeasureLtPred26 E f τ j = if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) then E.sumDef_312 f (τ, j) else 0 := rfl

theorem convex_measure_le_lem_2058 (E : SchemesCurvesNs564 L) {f : ArtinGaloisNs950 L} {F : ℕ} (hF : ∀ V, E.sumDef_312 f V ≤ F) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    IsConvexMeasureLtPred26 E f τ j ≤ F := by
  rw [convex_measure_lt_lem_352]
  split_ifs
  · exact hF _
  · exact Nat.zero_le _

theorem convex_measure_eq_lem_1316 (E : SchemesCurvesNs564 L) (f : ArtinGaloisNs950 L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.sumDef_312 (IsConvexMeasureLtPred26 E f) V = IsConvexMeasureLtPred26 E f V.1 V.2 := by
  classical
  unfold SchemesCurvesNs564.sumDef_312
  refine Finset.sum_eq_single V (fun b hb coeff_ne_zero_of_val_lem => ?_) (fun hV => ?_)
  · rw [Finset.mem_filter] at hb
    rw [convex_measure_lt_lem_352, if_neg]
    rintro ⟨_, ht⟩
    have ht' : E.IsLogExpLePred8 b = b := ht
    exact coeff_ne_zero_of_val_lem (ht'.symm.trans hb.2)
  · rw [convex_measure_lt_lem_352, if_neg]
    rintro ⟨hj, ht⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩, ht⟩)

theorem convex_measure_le_lem_122 (E : SchemesCurvesNs564 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} {f : ArtinGaloisNs950 L} (r : ℕ)
    (hσ1 : ∀ V ∈ E.IsSumProdNeZeroPred, ∀ k, σ V k ≤ E.A) (h_le_hyp_11494 : ∀ V ∈ E.IsSumProdNeZeroPred, ∀ k, E.sumDef_312 f V ≤ k → σ V k = 0)
    (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 σ r) τ k μ ≤ E.IsSubmoduleIffPred (IsConvexMeasureLtPred26 E f) τ k μ := by
  classical
  simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.IsSubmoduleIffPred]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < IsConvexMeasureLtPred26 E f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (convex_measure_le_lem_1258 E r hσ1 τ j k)
  · rw [if_neg hk]
    have h0 : E.IsArtinGaloisLtPred38 σ r τ j k = 0 := by
      rw [convex_measure_lt_lem_130]
      split_ifs with hc
      · rw [convex_measure_lt_lem_352, if_pos ⟨hc.1, hc.2.1⟩, not_lt] at hk
        rw [h_le_hyp_11494 _ (convex_measure_lt_lem_252 E hc.1 hc.2.1) k hk, zero_div, Real.toNNReal_zero]
      · rfl
    rw [h0, zero_mul]

end ConvexMeasureNs258

open ConvexMeasureNs258 in
theorem convex_measure_prop_lem_28 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ArtinGaloisNs950 L) (n m F : ℕ) (Λ : ℝ), E.ArtinGaloisStruct502 f n m F Λ →
      ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F)) ∧
        E.ArtinGaloisNs1166 m F (E.Z ^ k)⁻¹ (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F)) := by
  intro k
  obtain ⟨c, hc⟩ := artin_galois_le_lem_806 hH k
  refine ⟨c, fun E hE ι _ _ f n m F Λ h => ?_⟩
  have h_step_hyp_31414 : ∀ V ∈ E.IsSumProdNeZeroPred, ∀ j, E.artinGaloisDef_1282 (sumDef_508 f) V j ≤ E.A := fun V hV j =>
    (E.artin_galois_le_lem_390 h hV j).trans h.prop_fld_646
  have h_mem_hyp_1454 : ∀ V ∈ E.IsSumProdNeZeroPred, Antitone (E.artinGaloisDef_1282 (sumDef_508 f) V) := fun V hV =>
    (E.artin_galois_le_lem_1994 (sumDef_508 f) hV).1
  have h_le_hyp_11494 : ∀ V ∈ E.IsSumProdNeZeroPred, ∀ j, E.sumDef_312 (sumDef_508 f) V ≤ j → E.artinGaloisDef_1282 (sumDef_508 f) V j = 0 :=
    fun V hV j hj => E.artin_galois_eq_zero_lem_712 (sumDef_508 f) hV hj
  have hon : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (E.artinGaloisDef_1282 (sumDef_508 f)) F)) :=
    convex_measure_prop_lem_1750 E (convex_measure_le_lem_1258 E F h_step_hyp_31414) (convex_measure_le_lem_1038 E F h_mem_hyp_1454)
      (fun τ j k' hk' => convex_measure_eq_zero_lem_206 E _ (h.prop_fld_1832.trans hk') τ j)
  refine ⟨hon, ?_⟩
  have hm1 : 1 ≤ m := h.core_arithmetic_le_lem_838.trans h.n_le_m
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have val_fld_6084 : (F : ℝ) ≤ E.Z ^ 3 := by
    calc (F : ℝ) ≤ m := by exact_mod_cast h.prop_fld_1832
      _ ≤ E.Z := h.prop_fld_72
      _ ≤ E.Z ^ 3 := le_self_pow₀ val_fld_588 (by norm_num)
  refine hc E hE m F _ (IsConvexMeasureLtPred26 E (sumDef_508 f)) hm1 h.prop_fld_72 h.combinatorics_graph_le_lem_680 val_fld_6084 (fun τ j => ?_) hon
    (fun τ k' μ => convex_measure_le_lem_122 E F h_step_hyp_31414 h_le_hyp_11494 τ k' μ) (fun V => ?_)
  · exact (convex_measure_le_lem_2058 E h.sum_le_of_log_lem τ j).trans h.prop_fld_1832
  · rw [convex_measure_eq_lem_1316]
    exact convex_measure_le_lem_2058 E h.sum_le_of_log_lem V.1 V.2

end ArtinDedekindLSeries.SchemesCurvesNs564

end
