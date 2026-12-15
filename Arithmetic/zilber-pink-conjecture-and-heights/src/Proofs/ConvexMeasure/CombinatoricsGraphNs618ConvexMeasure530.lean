module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794.ConvexMeasureNs1234
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176
open AnalyticZeroFree.Cone.ConvexMeasureNs2132

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def convexMeasureDef_530 (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => a i μ - IsPrimeZmodLtPred4 n (fun _ : ℝ => r) i μ

theorem abs_lt_lem_156 (n : ℕ) (r : ℝ≥0) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 n (fun _ : ℝ => r)) := by
  refine ⟨fun i => ?_, ⟨r, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact le_rfl
    · exact zero_le
  · unfold IsPrimeZmodLtPred4; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold IsPrimeZmodLtPred4; rw [if_neg (by omega)]

theorem convex_measure_eq_lem_1700 {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : IsPrimeZmodLtPred4 n (fun _ : ℝ => r) i μ = r := by
  simp only [IsPrimeZmodLtPred4, if_pos hi]

theorem convex_measure_eq_lem_4932 (ha : ConvexMeasureNs1910 n a) (r : ℝ≥0) : ConvexMeasureNs1910 n (convexMeasureDef_530 n r a) := by
  have hβ := abs_lt_lem_156 n r
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (hβ.1 i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, fun i μ => ?_,
    fun i hi => ?_⟩
  · unfold convexMeasureDef_530
    by_cases h : i + 1 < n
    · rw [convex_measure_eq_lem_1700 h, convex_measure_eq_lem_1700 (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      exact zero_le
  · funext μ
    simp [convexMeasureDef_530, ha.2.2.2 i hi]

theorem convex_measure_mem_lem_254 (ha : ConvexMeasureNs1910 n a) {r : ℝ≥0} (hra : ∀ μ ∈ matrix_linear_eq_lem_80 p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ matrix_linear_eq_lem_80 p, a i μ = (IsPrimeZmodLtPred4 n (fun _ : ℝ => r) + convexMeasureDef_530 n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k => a k μ := antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  show a i μ = IsPrimeZmodLtPred4 n (fun _ : ℝ => r) i μ + (a i μ - IsPrimeZmodLtPred4 n (fun _ : ℝ => r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [convex_measure_eq_lem_1700 h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [IsPrimeZmodLtPred4, if_neg h, Pi.zero_apply]
    exact zero_le

theorem convex_measure_prop_of_measurable_lem_80 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    ConvexMeasureNs1140 p (artinGaloisDef_1432 U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact artin_galois_le_of_val_lem hW hUI μ⟩⟩

theorem convex_measure_eq_of_measurable_lem_102 (hW : IsConvexMeasureIffPred8) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g)) γ = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) γ + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) γ := by
  have h : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p f + AnalyticZeroFree.core_arithmetic_prop_lem_2 p g := by
    funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  rw [h, measurable_le_lem_42 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f + AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) γ, convex_measure_eq_lem_2398 (convex_measure_prop_of_measurable_lem_90 hW hf hfB) (convex_measure_prop_of_measurable_lem_90 hW hg hgB) hγ,
    measurable_le_lem_42 γ (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f), measurable_le_lem_42 γ (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g)]

theorem convex_measure_eq_of_measurable_lem_106 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ha : ConvexMeasureNs1910 n a)
    (hc : ConvexMeasureNs1910 n c) (m i : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) +
            (if i = m then primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (artinGaloisDef_1432 U) else 0) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) +
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i)) := by
  have hγ := convex_measure_prop_of_measurable_lem_80 hW hU hUI
  have hcg : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by simpa using convex_measure_mem_lem_494 hUI (1 : ℝ≥0)
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U by simp [IsPrimeZmodLtPred4, h],
      show IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U by simp [IsPrimeZmodLtPred4, show i < m + 1 by omega], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact convex_measure_eq_of_measurable_lem_102 hW (ha.1 i) (hc.1 i) (h_step_hyp_42998 i) (hBc i) hγ
  · subst h
    rw [show IsPrimeZmodLtPred4 i (artinGaloisDef_1432 U) i = 0 by simp [IsPrimeZmodLtPred4], show IsPrimeZmodLtPred4 (i + 1) (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U by simp [IsPrimeZmodLtPred4],
      if_pos rfl, hcg, convex_measure_eq_zero_lem_280]
    simp only [convex_measure_eq_zero_lem_746, zero_add]
  · rw [show IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i = 0 by simp [IsPrimeZmodLtPred4, show ¬ i < m by omega],
      show IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i = 0 by simp [IsPrimeZmodLtPred4, show ¬ i < m + 1 by omega], if_neg h.ne', convex_measure_eq_zero_lem_280]
    simp only [convex_measure_eq_zero_lem_746, add_zero]

theorem convex_measure_eq_of_measurable_lem_148 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {m : ℕ} (hm : m < n) :
    matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) (artinGaloisDef_1432 U) =
      matrixMatrixDef_4 p n a (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + matrixMatrixDef_4 p n c (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => convex_measure_eq_of_measurable_lem_106 hW hU hUI ha hc m i
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm)] at h
  unfold matrixMatrixDef_4
  exact h

theorem convex_measure_lt_of_measurable_lem_4 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ha : ConvexMeasureNs1910 n a)
    (hc : ConvexMeasureNs1910 n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ matrix_linear_eq_lem_80 p, r ≤ a (n - 1) μ)
    (h_step_hyp_41694 : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) +
            (if i = m then primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (artinGaloisDef_1432 U) else 0) =
      (if i < m then primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun _ : ℝ => r)) (artinGaloisDef_1432 U) else 0) +
        (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((convexMeasureDef_530 n r a + c) i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) +
          primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_530 n r a i ⊓ c i))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i - IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i))) := by
  have hγ := convex_measure_prop_of_measurable_lem_80 hW hU hUI
  have hcg : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by simpa using convex_measure_mem_lem_494 hUI (1 : ℝ≥0)
  have ha' := convex_measure_eq_lem_4932 ha r
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha'.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have core_arithmetic_prop_lem_2620 : i < n := by omega
    rw [show IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U by simp [IsPrimeZmodLtPred4, h],
      show IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U by simp [IsPrimeZmodLtPred4, show i < m + 1 by omega], tsub_self, convex_measure_eq_zero_lem_280,
      if_neg h.ne, if_pos h]
    simp only [convex_measure_eq_zero_lem_746,         hcg, add_zero]
    have hsum : AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) i) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((fun _ : ℝ => r) + (convexMeasureDef_530 n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.add_apply]
        rw [convex_measure_mem_lem_254             ha hra i μ hμ]
        simp only [Pi.add_apply, convex_measure_eq_lem_1700 core_arithmetic_prop_lem_2620, add_assoc]
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
    rw [hsum]
    exact convex_measure_eq_of_measurable_lem_102 hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ => le_rfl) (B' := MatrixLinearNs1932 + MatrixLinearNs2072)
      (fun μ => add_le_add (h_step_hyp_42998 i μ) (hBc i μ)) hγ
  · subst h
    rw [show IsPrimeZmodLtPred4 i (artinGaloisDef_1432 U) i = 0 by simp [IsPrimeZmodLtPred4], show IsPrimeZmodLtPred4 (i + 1) (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U by simp [IsPrimeZmodLtPred4],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, convex_measure_eq_zero_lem_280]
    simp only [convex_measure_eq_zero_lem_746, zero_add]
    unfold primeIntegralPrimeDef
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · have hμ := hUI hμU
      have hle : c i μ ≤ convexMeasureDef_530 n r a i μ := by
        unfold convexMeasureDef_530
        rw [convex_measure_eq_lem_1700 hm]
        exact le_tsub_of_add_le_right (h_step_hyp_41694 μ hμU)
      simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.inf_apply]
      rw [inf_eq_right.2 hle]
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμU]
  · rw [show IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i = 0 by simp [IsPrimeZmodLtPred4, show ¬ i < m by omega],
      show IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i = 0 by simp [IsPrimeZmodLtPred4, show ¬ i < m + 1 by omega], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, convex_measure_eq_zero_lem_280]
    simp only [convex_measure_eq_zero_lem_746, add_zero]

theorem sum_mem_of_measurable_lem (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ matrix_linear_eq_lem_80 p, r ≤ a (n - 1) μ)
    (h_step_hyp_41694 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) (artinGaloisDef_1432 U) =
      m * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun _ : ℝ => r)) (artinGaloisDef_1432 U) +
        (matrixMatrixDef_4 p n (convexMeasureDef_530 n r a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) +
          ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_530 n r a i ⊓ c i))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i - IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i))) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => convex_measure_lt_of_measurable_lem_4 hW hU hUI ha hc hm hra h_step_hyp_41694 i
  have hs : ∑ i ∈ Finset.range n, (if i < m then primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun _ : ℝ => r)) (artinGaloisDef_1432 U) else 0) =
      m * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun _ : ℝ => r)) (artinGaloisDef_1432 U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm), hs] at h
  unfold matrixMatrixDef_4
  exact h

end AnalyticZeroFree.Cone.ConvexMeasureNs794.ConvexMeasureNs1234
