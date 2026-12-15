module
public import Proofs.ConvexMeasure.WittSubspaceNs8ConvexMeasureLe
public import Proofs.ConvexMeasure.WittSubspaceNs8Depth

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open AnalyticZeroFree.CoreArithmeticNs3406 MeasureTheory Set
open scoped ENNReal

def IsCardLtPred16 (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (convexMeasureDef_900 B₁)).filter fun i => c < logSumDef_6 B₁ μ i).card

def artinGaloisDef_40 (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (IsCardLtPred16 B₁ c μ)

theorem convex_measure_lt_lem_110 {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < IsCardLtPred16 B₁ c μ) :
    c < logSumDef_6 B₁ μ i := by
  by_contra hle
  push_neg at hle
  have hsub : (Finset.range (convexMeasureDef_900 B₁)).filter (fun j => c < logSumDef_6 B₁ μ j) ⊆
      Finset.range i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    by_contra hji
    push_neg at hji
    exact absurd (lt_of_lt_of_le hj.2 (convex_measure_eq_lem_1124 B₁ μ hji)) (not_lt.mpr hle)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h_card_hyp_132 : IsCardLtPred16 B₁ c μ ≤ i := hcard
  omega

theorem convex_measure_lt_lem_86 {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (hi : i < convexMeasureDef_900 B₁)
    (h : c < logSumDef_6 B₁ μ i) : i < IsCardLtPred16 B₁ c μ := by
  have hsub : Finset.range (i + 1) ⊆
      (Finset.range (convexMeasureDef_900 B₁)).filter (fun j => c < logSumDef_6 B₁ μ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le h (convex_measure_eq_lem_1124 B₁ μ (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h_card_hyp_132 : i + 1 ≤ IsCardLtPred16 B₁ c μ := hcard
  omega

theorem convex_measure_le_lem_3454 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : IsCardLtPred16 B₁ c μ ≤ j) : logSumDef_6 B₁ μ j ≤ c := by
  by_contra hlt
  push_neg at hlt
  rcases lt_or_ge j (convexMeasureDef_900 B₁) with hjm | hjm
  · have h_card_hyp_132 := convex_measure_lt_lem_86 hjm hlt
    omega
  · have h4 : 4 ≤ convexMeasureDef_900 B₁ := by unfold convexMeasureDef_900; omega
    have h_le_hyp_10940 : (convexMeasureDef_900 B₁ : ℝ) / 8 + 2 ≤ j := by
      have a : (4 : ℝ) ≤ convexMeasureDef_900 B₁ := by exact_mod_cast h4
      have b : (convexMeasureDef_900 B₁ : ℝ) ≤ j := by exact_mod_cast hjm
      linarith
    rw [convex_measure_eq_zero_lem_76 hμ                  h_le_hyp_10940] at hlt
    linarith

theorem convex_measure_lt_lem_96 (B₁ : ℕ) : (0 : ℝ) < convexMeasureDef_900 B₁ := by
  have h : 0 < convexMeasureDef_900 B₁ := by unfold convexMeasureDef_900; omega
  exact_mod_cast h

theorem convex_measure_le_lem_1076 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * IsCardLtPred16 B₁ c μ ≤ depth (convexMeasureDef_900 B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (convexMeasureDef_900 B₁) c μ := ENNReal.toReal_nonneg
  rcases le_or_gt (IsCardLtPred16 B₁ c μ) 6 with hk | hk
  · have core_arithmetic_eq_lem_23628 : (IsCardLtPred16 B₁ c μ : ℝ) ≤ 6 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 hμ.le
    linarith
  · have h_le_hyp_6638 : 6 ≤ IsCardLtPred16 B₁ c μ - 1 := by omega
    have hW : c < logSumDef_6 B₁ μ (IsCardLtPred16 B₁ c     μ - 1) := convex_measure_lt_lem_110 (by omega)
    have h_eq_hyp_5340 : 0 < logSumDef_6 B₁ μ (IsCardLtPred16 B₁  c μ - 1) := lt_of_le_of_lt hc hW
    have h1 : ENNReal.ofReal c < ENNReal.ofReal  (logSumDef_6 B₁ μ (IsCardLtPred16 B₁ c μ - 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff h_eq_hyp_5340).2 hW
    have h2 := convex_measure_le_lem_642 hB₁ hμ h_le_hyp_6638
    have hcast : ((IsCardLtPred16 B₁ c μ - 1 : ℕ) :     ℝ) = (IsCardLtPred16 B₁ c μ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ ((IsCardLtPred16 B₁ c μ - 1 : ℕ) : ℝ) := by exact_mod_cast h_le_hyp_6638
    have core_arithmetic_eq_lem_15176 : 0 < (((IsCardLtPred16 B₁ c μ - 1 : ℕ) : ℝ) - 5) * μ := mul_pos (by linarith) hμ
    have h3 := convex_measure_le_lem_220 (convex_measure_lt_lem_96                  B₁) core_arithmetic_eq_lem_15176 (lt_of_lt_of_le h1 h2)
    rw [hcast] at h3
    linarith

theorem convex_measure_le_lem_1082 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (convexMeasureDef_900 B₁) c μ ≤ μ * artinGaloisDef_40 B₁ c μ := by
  have hL : 1 ≤ artinGaloisDef_40 B₁ c μ := le_max_left _ _
  have hW : logSumDef_6 B₁ μ (artinGaloisDef_40 B₁ c μ) ≤ c := convex_measure_le_lem_3454 hc hμ (le_max_right _ _)
  by_contra hlt
  push_neg at hlt
  have hL' : (1 : ℝ) ≤ artinGaloisDef_40 B₁ c μ := by exact_mod_cast hL
  have core_arithmetic_eq_lem_15176 : 0 < (artinGaloisDef_40 B₁ c μ : ℝ) * μ := mul_pos (by linarith) hμ
  have h1 := convex_measure_lt_lem_334 (convex_measure_lt_lem_96 B₁) core_arithmetic_eq_lem_15176 (by linarith)
  have h2 := convex_measure_le_lem_3660 hB₁ hμ hL
  have h3 : ENNReal.ofReal (logSumDef_6 B₁ μ (artinGaloisDef_40 B₁ c μ)) ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal hW
  exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans h3))

theorem convex_measure_le_lem_354 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * artinGaloisDef_40 B₁ c μ ≤ depth (convexMeasureDef_900 B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (convexMeasureDef_900 B₁) c μ := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos (IsCardLtPred16 B₁ c μ) with h0 | hpos
  · have hl : artinGaloisDef_40 B₁ c μ = 1 := by simp [artinGaloisDef_40, h0]
    rw [hl]
    push_cast
    linarith
  · have hl : artinGaloisDef_40 B₁ c μ = IsCardLtPred16 B₁ c μ := by
      unfold artinGaloisDef_40
      exact max_eq_right hpos
    rw [hl]
    exact convex_measure_le_lem_1076 hB₁ hc hμ

theorem card_le_lem_1060 (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ => artinGaloisDef_40 B₁ c μ := by
  intro μ μ' h
  show max 1 (IsCardLtPred16 B₁ c μ') ≤ max 1 (IsCardLtPred16 B₁ c μ)
  apply max_le_max le_rfl
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (convex_measure_le_lem_1896 B₁ i h)⟩

theorem convex_measure_eq_lem_5164 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (convexMeasureDef_900 B₁ : ℝ) / 3 ≤ μ) :
    artinGaloisDef_40 B₁ c μ = 1 := by
  have h0 : IsCardLtPred16 B₁ c μ = 0 := by
    unfold IsCardLtPred16
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [convex_measure_eq_zero_lem_362 hμ i]
    exact not_lt.mpr hc
  simp [artinGaloisDef_40, h0]

theorem discr_log_abs_le_lem_54 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (artinGaloisDef_40 B₁ c μ : ℝ) ≤ (convexMeasureDef_900 B₁ : ℝ) / 8 + 3 := by
  have hsub : (Finset.range (convexMeasureDef_900 B₁)).filter (fun i => c < logSumDef_6 B₁ μ i) ⊆
      Finset.range ((B₁ + 6) / 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    have h_eq_hyp_6764 : (i : ℝ) < (convexMeasureDef_900 B₁ : ℝ) / 8 + 2 := by
      by_contra IsSumExistsPred28
      push_neg at IsSumExistsPred28
      have h0 := convex_measure_eq_zero_lem_76 hμ IsSumExistsPred28
      rw [h0] at hi
      linarith [hi.2]
    have hw : (convexMeasureDef_900 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold convexMeasureDef_900; push_cast; ring
    rw [hw] at h_eq_hyp_6764
    have h2 : (2 * (i : ℝ)) < (B₁ : ℝ) + 5 := by linarith
    have h2' : 2 * i < B₁ + 5 := by exact_mod_cast h2
    omega
  have h_step_hyp_51620 : IsCardLtPred16 B₁ c μ ≤ (B₁ + 6) / 2 := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  have h_step_hyp_24042 : artinGaloisDef_40 B₁ c μ ≤ (B₁ + 6) / 2 := by
    unfold artinGaloisDef_40
    exact max_le (by omega) h_step_hyp_51620
  have h1 : (((B₁ + 6) / 2 : ℕ) : ℝ) ≤ ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (artinGaloisDef_40 B₁ c μ : ℝ) ≤ (((B₁ + 6) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h_step_hyp_24042
  have hw : (convexMeasureDef_900 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold convexMeasureDef_900; push_cast; ring
  rw [hw]
  have h_eq_hyp_8490 : ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((B₁ : ℝ) + 6) / 2 := by push_cast; ring
  linarith

end AnalyticZeroFree.WittSubspaceNs8
