module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

def CoreArithmeticNs2422.convexMeasureDef_346 (g : CoreArithmeticNs2422) (i₀ i₁ : ℕ) : WittSubspaceNs8 g where
  φ := fun _ => 1
  f := fun i => if i₀ ≤ i ∧ i < i₁ then 1 else 0
  prop_fld_1072 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def TowerConstants.convexMeasureDef_840 {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) (iA : ℕ) : WittSubspaceNs8 g where
  φ := fun _ => 1
  f := fun i => if i < iA then t.card_le_lem_910 i else 0
  prop_fld_1072 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem CoreArithmeticNs2422.disjoint_le_lem_10 (g : CoreArithmeticNs2422) {i j : ℕ} (h : i ≠ j) : Disjoint (g.absDef_114 i) (g.absDef_114 j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hx hx'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    apply mul_le_mul_of_nonneg_right _ g.val_fld_6058.le
    exact_mod_cast hij
  have : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.val_fld_5168.le
  linarith [hx.2, hx'.1]

theorem CoreArithmeticNs2422.sum_mem_lem_2188 (g : CoreArithmeticNs2422) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {i₀ : ℕ}
    (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i₀) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.absDef_114 i).indicator 1 μ else 0) = if p i₀ then c i₀ else 0 := by
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro b _ hb
    have : μ ∉ g.absDef_114 b := fun h' => Set.disjoint_left.mp (g.disjoint_le_lem_10 hb) h' hμ
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

theorem CoreArithmeticNs2422.sum_eq_zero_lem_80 (g : CoreArithmeticNs2422) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i < g.K, μ ∉ g.absDef_114 i) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.absDef_114 i).indicator 1 μ else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi))]

theorem CoreArithmeticNs2422.convex_measure_eq_lem_6636 (g : CoreArithmeticNs2422) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (g.convexMeasureDef_346 i₀ i₁).convex_measure_eq_lem_2594 = g.sumDef_520 i₀ i₁ := by
  funext m μ
  simp only [WittSubspaceNs8.convex_measure_eq_lem_2594, CoreArithmeticNs2422.sumDef_520, CoreArithmeticNs2422.convexMeasureDef_346, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h'⟩
      by_contra hc
      rw [if_neg hc] at h'
      exact lt_irrefl 0 h'
    · rintro ⟨h₀, h₁⟩
      exact ⟨lt_of_lt_of_le h₁ h, by rw [if_pos ⟨h₀, h₁⟩]; exact Nat.one_pos⟩
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

theorem TowerConstants.convex_measure_eq_lem_3608 {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) {iA : ℕ} (h : iA ≤ g.K) :
    (t.convexMeasureDef_840 iA).convex_measure_eq_lem_2594 = t.IsSumLtPred4 iA := by
  funext m μ
  simp only [WittSubspaceNs8.convex_measure_eq_lem_2594, TowerConstants.IsSumLtPred4, TowerConstants.convexMeasureDef_840, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Finset.Ico iA g.K, (if m < (if i < iA then t.card_le_lem_910 i else 0) then
      (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]

theorem WittSubspaceNs8.convex_measure_le_lem_3280 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) : g.CoreArithmeticNs2604 S.convex_measure_eq_lem_2594 := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · exact (g.sum_mem_lem_2188 (fun i => m < S.f i) S.φ hi hμ).trans
      (g.sum_mem_lem_2188 (fun i => m < S.f i) S.φ hi hμ').symm
  · exact g.sum_eq_zero_lem_80 (fun i => m < S.f i) S.φ hμ

theorem WittSubspaceNs8.convex_measure_le_lem_1214 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (m : ℕ) (μ : ℝ) : S.convex_measure_eq_lem_2594 m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, hi, hμ⟩ := h
    calc S.convex_measure_eq_lem_2594 m μ = (if m < S.f i then S.φ i else 0) :=
          g.sum_mem_lem_2188 (fun i => m < S.f i) S.φ hi hμ
      _ ≤ 1 := by
          split_ifs
          · exact S.prop_fld_1072 i
          · exact zero_le_one
  · push_neg at h
    calc S.convex_measure_eq_lem_2594 m μ = 0 := g.sum_eq_zero_lem_80 (fun i => m < S.f i) S.φ h
      _ ≤ 1 := zero_le_one

theorem WittSubspaceNs8.measurable_lt_lem_22 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {n : ℕ} (h : ∀ i, S.f i ≤ n) : ConvexMeasureNs1910 n S.convex_measure_eq_lem_2594 := by
  refine ⟨fun m => ?_, ⟨1, S.convex_measure_le_lem_1214⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    apply Finset.measurable_sum
    intro i _
    by_cases hc : m < S.f i
    · simp only [hc, if_true]
      exact (Measurable.indicator measurable_const measurableSet_Ioc).const_mul _
    · simp only [hc, if_false]
      exact measurable_const
  · unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    all_goals first | exact le_rfl | positivity | omega
  · funext μ
    unfold WittSubspaceNs8.convex_measure_eq_lem_2594
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by have := h i; omega)]

theorem convex_measure_eq_lem_4688 {g : CoreArithmeticNs2422} {L : ℕ} (t : TowerConstants g L) {iA artinGaloisDef_970 : ℕ} (hK : g.K ≤ 2 * L)
    (hL : L ≤ iA) (h_step_hyp_3272 : iA ≤ artinGaloisDef_970) (htA : artinGaloisDef_970 ≤ g.K) (h1 : ∀ i, iA ≤ i → i < artinGaloisDef_970 → t.scheme_eq_lem_284 i = 1)
    (h0 : ∀ i, artinGaloisDef_970 ≤ i → t.scheme_eq_lem_284 i = 0) : g.sumDef_520 iA artinGaloisDef_970 + t.IsSumLtPred4 iA = t.IsSumLtPred4 g.K := by
  funext m μ
  simp only [Pi.add_apply, TowerConstants.IsSumLtPred4, CoreArithmeticNs2422.sumDef_520]
  rw [← Finset.sum_range_add_sum_Ico _ (h_step_hyp_3272.trans htA), add_comm]
  congr 1
  have h_card_eq_hyp_52 : ∀ i ∈ Finset.Ico iA g.K, t.card_le_lem_910 i = if i < artinGaloisDef_970 then 1 else 0 := by
    intro i hi
    obtain ⟨hi1, norm_le_lem_352⟩ := Finset.mem_Ico.mp hi
    have hz : t.scheme_eq_lem_284 (i + L) = 0 := t.zero _ (by omega)
    simp only [TowerConstants.card_le_lem_910, hz, Nat.sub_zero]
    split_ifs with hc
    · exact h1 i hi1 hc
    · exact h0 i (not_lt.mp hc)
  have hsum : ∑ i ∈ Finset.Ico iA g.K, (if m < t.card_le_lem_910 i then (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ else 0) =
      ∑ i ∈ Finset.Ico iA g.K,
        (if m < (if i < artinGaloisDef_970 then 1 else 0) then (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [h_card_eq_hyp_52 i hi]
  rw [hsum, ← Finset.sum_Ico_consecutive _ h_step_hyp_3272 htA]
  have h_step_hyp_34514 : ∑ i ∈ Finset.Ico artinGaloisDef_970 g.K,
      (if m < (if i < artinGaloisDef_970 then 1 else 0) then (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt, if_neg (Nat.not_lt_zero m)]
  rw [h_step_hyp_34514, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_Ico.mp hi).2, if_pos Nat.one_pos]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

end AnalyticZeroFree
