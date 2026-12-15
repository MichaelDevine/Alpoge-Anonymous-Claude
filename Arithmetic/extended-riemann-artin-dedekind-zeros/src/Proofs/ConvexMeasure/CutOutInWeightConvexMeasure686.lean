module
public import Proofs.CombinatoricsGraph.CutOutInWeightCombinatoricsGraphLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem convex_measure_prop_lem_686 (hN : CombinatoricsGraphNs h η β r k₀) {ω : AbelianHeightsNs136} (hω : ω.ConvexMeasureSitesNs2 r k₀ (logDef_50 η)) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) :
    (convexMeasureDef_726 h η β r ω l).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hh := hN.h_pos
  have hr := hN.prop_fld_2116
  have hz : ∀ j k, ω j k = 0 → convexMeasureDef_726 h η β r ω l j k = 0 := fun j k h0 => by
    rw [CombinatoricsGraphNs682.convex_measure_eq_lem_1740, h0]
    exact CombinatoricsGraphNs682.convex_measure_eq_zero_lem_986 hh l k
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => hz j k (hω.2.2.1 j k hj),
    fun j k coeff_ne_zero_of_val_lem => hω.2.2.2 j k fun h0 => coeff_ne_zero_of_val_lem (hz j k h0)⟩
  · simp only [CombinatoricsGraphNs682.convex_measure_eq_lem_1740]
    exact CombinatoricsGraphNs682.convex_measure_le_lem_2694 hh hr hl _ (hω.1 k hj)
  · rw [CombinatoricsGraphNs682.convex_measure_eq_lem_1740]
    exact CombinatoricsGraphNs682.convex_measure_le_lem_4104 hh hr l _ (hω.2.1 j k)

theorem convex_measure_prop_lem_808 (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) :
    (MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hh := hN.h_pos
  have hr := hN.prop_fld_2116
  have hω := CombinatoricsGraphNs682.combinatorics_graph_lt_lem_720 hN i
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [MatrixLinearNs2128]
    by_cases h1 : IsExpLePred8 h η β k
    · simp only [ite_eq_left h1, CombinatoricsGraphNs682.convex_measure_eq_lem_2984]
      exact CombinatoricsGraphNs682.convex_measure_le_lem_2694 hh hr hl _ (hω.1 k hj)
    · by_cases h2 : IsSumLePred60 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), le_refl]
        · simp only [ite_eq_right h3, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, le_refl]
  · simp only [MatrixLinearNs2128]
    by_cases h1 : IsExpLePred8 h η β k
    · simp only [ite_eq_left h1, CombinatoricsGraphNs682.convex_measure_eq_lem_2984]
      exact CombinatoricsGraphNs682.convex_measure_le_lem_4104 hh hr l _ (hω.2.1 j k)
    · by_cases h2 : IsSumLePred60 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        split_ifs
        · exact CombinatoricsGraphNs682.combinatorics_graph_le_lem_2174 hN
        · exact zero_le_one
      · simp only [ite_eq_right h1, ite_eq_right h2, zero_le_one]
  · simp only [MatrixLinearNs2128]
    by_cases h1 : IsExpLePred8 h η β k
    · simp only [ite_eq_left h1, CombinatoricsGraphNs682.convex_measure_eq_lem_2984, hω.2.2.1 j k hj]
      exact CombinatoricsGraphNs682.convex_measure_eq_zero_lem_986 hh l k
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self]
  · simp only [MatrixLinearNs2128] at coeff_ne_zero_of_val_lem
    by_cases h1 : IsExpLePred8 h η β k
    · simp only [ite_eq_left h1, CombinatoricsGraphNs682.convex_measure_eq_lem_2984] at coeff_ne_zero_of_val_lem
      refine hω.2.2.2 j k fun h0 => coeff_ne_zero_of_val_lem ?_
      rw [h0]
      exact CombinatoricsGraphNs682.convex_measure_eq_zero_lem_986 hh l k
    · by_cases h2 : IsSumLePred60 η k₀ k
      · exact h2
      · simp only [ite_eq_right h1, ite_eq_right h2] at coeff_ne_zero_of_val_lem
        exact absurd rfl coeff_ne_zero_of_val_lem

theorem convex_measure_prop_lem_292 (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) :
    (ConvexMeasureNs398 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hω := CombinatoricsGraphNs682.combinatorics_graph_lt_lem_720 hN i
  have hρ : (0 : ℝ≥0) < convexMeasureDef_276 β r := by
    have := hN.prop_fld_2116
    have h0 : 0 < convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast h0
  refine ⟨fun k j₁ j₂ hj => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · have hw := hω.1 k hj
    simp only [ConvexMeasureNs398, IsConvexMeasureLtPred50, mvpoly_poly_eq_lem_1628]
    by_cases h1 : IsExpLePred8 h η β k
    · simp only [ite_eq_left h1]
      gcongr
    · by_cases h2 : IsSumLePred60 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j₂ < r
        · simp only [ite_eq_left h3, ite_eq_left (lt_of_le_of_lt hj h3), mul_one]
          gcongr
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_div, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_div, le_refl]
  · simp only [ConvexMeasureNs398, IsConvexMeasureLtPred50, mvpoly_poly_eq_lem_1628]
    rw [div_le_one hρ]
    by_cases h1 : IsExpLePred8 h η β k
    · simp only [ite_eq_left h1]
      have hw := hω.2.1 j k
      calc _ ≤ ((convexMeasureDef_68 β r - l : ℕ) : ℝ≥0) + r :=
            add_le_add (mul_le_of_le_one_right zero_le hw) (mul_le_of_le_one_right zero_le hw)
        _ ≤ convexMeasureDef_276 β r := by exact_mod_cast (by unfold convexMeasureDef_276; omega : convexMeasureDef_68 β r - l + r ≤ convexMeasureDef_276 β r)
    · by_cases h2 : IsSumLePred60 η k₀ k
      · simp only [ite_eq_right h1, ite_eq_left h2]
        by_cases h3 : j < r
        · simp only [ite_eq_left h3, mul_one]
          exact_mod_cast (by unfold convexMeasureDef_276; omega : convexMeasureDef_68 β r - l + (2 * r - j) ≤ convexMeasureDef_276 β r)
        · simp only [ite_eq_right h3, mul_zero, add_zero, zero_le]
      · simp only [ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero, zero_le]
  · simp only [ConvexMeasureNs398, IsConvexMeasureLtPred50, mvpoly_poly_eq_lem_1628]
    by_cases h1 : IsExpLePred8 h η β k
    · simp only [ite_eq_left h1, hω.2.2.1 j k hj, mul_zero, add_zero, zero_div]
    · have hj' : ¬j < r := by omega
      simp only [ite_eq_right h1, ite_eq_right hj', ite_self, mul_zero, add_zero, zero_div]
  · by_contra hc
    apply coeff_ne_zero_of_val_lem
    have hz : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = 0 := by
      by_contra h0
      exact hc (hω.2.2.2 j k h0)
    have hW : ¬IsSumLePred60 η k₀ k := hc
    simp only [ConvexMeasureNs398, IsConvexMeasureLtPred50, mvpoly_poly_eq_lem_1628, hz, ite_eq_right hW, mul_zero, add_zero, zero_div, ite_self]

theorem convex_measure_eq_lem_3762 (hN : CombinatoricsGraphNs h η β r k₀) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) : (CoreArithmeticNs3006 h η β r l).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := by
  have hh := hN.h_pos
  have hr := hN.prop_fld_2116
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hθ := CombinatoricsGraphNs682.convex_measure_le_lem_4310 hN
  refine ⟨fun k ν₁ ν₂ hν => ?_, fun ν k => ?_, fun ν k hν => ?_, fun ν k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [CoreArithmeticNs3006]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (ν₁ : ℝ) ≤ ν₂ := by exact_mod_cast hν
      have hb : max 0 (1 - (ν₂ : ℝ) / r) ≤ max 0 (1 - (ν₁ : ℝ) / r) := max_le_max le_rfl (by gcongr)
      linarith [CombinatoricsGraphNs682.convex_measure_le_lem_3768 hh hr hl (polynomial_rings_eq_lem_5404 h η k) hb]
    · exact le_rfl
  · simp only [CoreArithmeticNs3006]
    split_ifs
    · have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
        max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
      calc _ ≤ Real.toNNReal 1 := Real.toNNReal_le_toNNReal
            (by linarith [CombinatoricsGraphNs682.convex_measure_le_lem_3568 (β := β) hh hr l (polynomial_rings_eq_lem_5404 h η k) (le_max_left 0 _) hb1])
        _ = 1 := Real.toNNReal_one
    · exact zero_le_one
  · simp only [CoreArithmeticNs3006]
    split_ifs
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 :=
        max_eq_left (by rw [sub_nonpos, one_le_div hr0]; exact_mod_cast hν)
      rw [hb, mul_zero, CombinatoricsGraphNs682.convex_measure_eq_zero_lem_1128 l (CombinatoricsGraphNs682.exp_le_lem_672 hh k), Real.toNNReal_eq_zero]
      linarith
    · rfl
  · simp only [CoreArithmeticNs3006] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with hk
    · obtain ⟨⟨h0, h1⟩, -⟩ := CombinatoricsGraphNs682.combinatorics_graph_le_lem_2658 hN hk
      exact ⟨le_trans hN.prop_fld_1722 h0, h1⟩
    · exact absurd rfl coeff_ne_zero_of_val_lem

theorem convex_measure_prop_of_sum_lem_20 (hN : CombinatoricsGraphNs h η β r k₀) (ω : AbelianHeightsNs136) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_726 h η β r ω l j k : ℝ) = ∑ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ) * ω j k := by
  have hh := hN.h_pos
  have hr := hN.prop_fld_2116
  have h_eq_hyp_8118 : ∀ l : Fin (convexMeasureDef_68 β r + 1), (l : ℕ) ≤ convexMeasureDef_68 β r := fun l => by have := l.2; omega
  have e1 : ∀ l : Fin (convexMeasureDef_68 β r + 1),
      (convexMeasureDef_726 h η β r ω l j k : ℝ) = convexMeasureDef_574 h β r (ω j k) (r * ω j k) l (polynomial_rings_eq_lem_5404 h η k) := fun l => by
    rw [CombinatoricsGraphNs682.convex_measure_eq_lem_1740, Real.coe_toNNReal _ (CombinatoricsGraphNs682.convex_measure_le_lem_2030 hh hr (h_eq_hyp_8118 l) _ (NNReal.coe_nonneg _))]
  have e2 : ∀ l : Fin (convexMeasureDef_68 β r + 1),
      ((convexMeasureDef_380 β r l : ℝ≥0) : ℝ) * ω j k = ((convexMeasureDef_68 β r : ℝ) - (l : ℕ) + r) / convexMeasureDef_276 β r * ω j k := fun l => by
    have hc : ((convexMeasureDef_68 β r - (l : ℕ) + r : ℕ) : ℝ) = (convexMeasureDef_68 β r : ℝ) - (l : ℕ) + r := by
      rw [Nat.cast_add, Nat.cast_sub (h_eq_hyp_8118 l)]
    rw [convexMeasureDef_380, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hc]
  rw [Finset.sum_congr rfl fun l _ => e1 l, Finset.sum_congr rfl fun l _ => e2 l]
  exact CombinatoricsGraphNs682.combinatorics_graph_prop_of_sum_lem_46 hh hr _ _

theorem convex_measure_eq_lem_3204 (hN : CombinatoricsGraphNs h η β r k₀) {ω : AbelianHeightsNs136} (hω : ∀ j k, ω j k ≤ 1) {i : ℕ}
    (heq : ∀ j k, CoreArithmeticNs130.IsExpLtPred6 η β k → ω j k = CoreArithmeticNs130.artinGaloisDef_26 r i j k) {l : ℕ} (hl : l ≤ convexMeasureDef_68 β r) (j : ℕ) (k : ℤ) :
    Real.toNNReal ((convexMeasureDef_726 h η β r ω l j k : ℝ) - IsNormLtPred4 β r) = CoreArithmeticNs3006 h η β r l (i + j) k ∧
      Real.toNNReal ((MatrixLinearNs2128 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l j k : ℝ) - IsNormLtPred4 β r) = CoreArithmeticNs3006 h η β r l (i + j) k := by
  have hh := hN.h_pos
  have hr := hN.prop_fld_2116
  have hθ := CombinatoricsGraphNs682.convex_measure_le_lem_4310 hN
  by_cases hk : IsExpLePred8 h η β k
  · obtain ⟨⟨h0, h1⟩, h_le_hyp_860⟩ := CombinatoricsGraphNs682.combinatorics_graph_le_lem_2658 hN hk
    have hom : ((CoreArithmeticNs130.artinGaloisDef_26 r i j k : ℝ≥0) : ℝ) = max 0 (1 - ((i + j : ℕ) : ℝ) / r) := by
      simp only [CoreArithmeticNs130.artinGaloisDef_26, Real.coe_toNNReal']
      push_cast
      exact max_comm _ _
    have h_step_hyp_6312 : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = CoreArithmeticNs130.artinGaloisDef_26 r i j k := by
      simp only [CoreArithmeticNs130.primePrimeDef_36]
      exact ite_eq_left (show 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ from ⟨h0, h1⟩)
    constructor
    · rw [CombinatoricsGraphNs682.convex_measure_eq_lem_1740, Real.coe_toNNReal _ (CombinatoricsGraphNs682.convex_measure_le_lem_2030 hh hr hl _ (NNReal.coe_nonneg _)),
        heq j k h_le_hyp_860, hom]
      simp only [CoreArithmeticNs3006, ite_eq_left hk]
    · simp only [MatrixLinearNs2128, ite_eq_left hk, CombinatoricsGraphNs682.convex_measure_eq_lem_2984]
      rw [Real.coe_toNNReal _ (CombinatoricsGraphNs682.convex_measure_le_lem_2030 hh hr hl _ (NNReal.coe_nonneg _)), h_step_hyp_6312, hom]
      simp only [CoreArithmeticNs3006, ite_eq_left hk]
  · have hPc : CoreArithmeticNs3006 h η β r l (i + j) k = 0 := by simp only [CoreArithmeticNs3006, ite_eq_right hk]
    rw [hPc]
    constructor
    · rw [Real.toNNReal_eq_zero, sub_nonpos, CombinatoricsGraphNs682.convex_measure_eq_lem_1740,
        Real.coe_toNNReal _ (CombinatoricsGraphNs682.convex_measure_le_lem_2030          hh hr hl _ (NNReal.coe_nonneg _))]
      exact CombinatoricsGraphNs682.combinatorics_graph_le_lem_3010 hN hk (NNReal.coe_nonneg  _) (by exact_mod_cast hω j k)
    · rw [Real.toNNReal_eq_zero, sub_nonpos]
      simp only [MatrixLinearNs2128, ite_eq_right hk]
      split_ifs
      · rw [Real.coe_toNNReal']
        exact max_le (CombinatoricsGraphNs682.combinatorics_graph_le_lem_2670                 hN) hθ
      · simpa using hθ
      · simpa using hθ

theorem convex_measure_le_of_exp_lem_14 (hN : CombinatoricsGraphNs h η β r k₀) {l ν : ℕ} {k : ℤ} (hν : (ν : ℝ) ≤ β * r / 20)
    (hl : (l : ℝ) ≤ β * convexMeasureDef_68 β r / 20) (hk : convexMeasureDef_756 h * (1 - β / 20) ≤ h * Real.exp (k * η))
    (hk' : polynomial_rings_eq_lem_5404 h η k ≤ convexMeasureDef_756 h * (1 + β / 20)) : β / 70 ≤ (CoreArithmeticNs3006 h η β r l ν k : ℝ) := by
  have hh := hN.h_pos; have hr := hN.prop_fld_2116; have hβ := hN.val_fld_5168; have hβ' := hN.prop_fld_1198
  have hη := hN.val_fld_6058
  have ha := CombinatoricsGraphNs682.convex_measure_le_lem_3476 hh
  have hρ := CombinatoricsGraphNs682.convex_measure_lt_lem_146 (β := β) hr
  have hD : 0 < 3 * convexMeasureDef_756 h * (convexMeasureDef_276 β r : ℝ) := mul_pos (mul_pos (by norm_num) ha) hρ
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have h_step_hyp_14068 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h_integrable_hyp_130 : IsExpLePred8 h η β k :=
    ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) ha.le) hk,
      le_trans hk' (mul_le_mul_of_nonneg_left (by linarith) ha.le)⟩
  have h_le_hyp_494 : convexMeasureDef_756 h * (1 - β / 20) ≤ polynomial_rings_eq_lem_5404 h η k :=
    le_trans hk (by unfold polynomial_rings_eq_lem_5404; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hh.le)
  have h_eq_hyp_9204 : (ν : ℝ) / r ≤ β / 20 := by rw [div_le_iff₀ hr0]; linarith
  have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) ν) hr0.le])
  have h_le_hyp_10238 : 1 - β / 20 ≤ max 0 (1 - (ν : ℝ) / r) := le_max_of_le_right (by linarith)
  have h_sum_hyp_350 : IsNormLtPred4 β r * (3 * convexMeasureDef_756 h * convexMeasureDef_276 β r) = (2 - β / 2) * convexMeasureDef_68 β r * convexMeasureDef_756 h := by
    unfold IsNormLtPred4
    rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (by linarith))]
    ring
  simp only [CoreArithmeticNs3006, ite_eq_left h_integrable_hyp_130, Real.coe_toNNReal']
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le]
  unfold convexMeasureDef_574
  rw [le_div_iff₀ hD]
  generalize max 0 (1 - (ν : ℝ) / r) = b at hb1 h_le_hyp_10238 ⊢
  have h_lt_hyp_1894 : convexMeasureDef_756 h * (1 - β / 20) ≤ convexMeasureDef_756 h * b := mul_le_mul_of_nonneg_left h_le_hyp_10238 ha.le
  have h_eq_hyp_3872 : convexMeasureDef_756 h * b ≤ convexMeasureDef_756 h := mul_le_of_le_one_right ha.le hb1
  have h_step_hyp_41164 := mul_pos ha hβ
  have h_le_hyp_5510 : convexMeasureDef_756 h * (1 - β / 4) ≤
      max 0 (6 * min (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k) - 3 * convexMeasureDef_756 h * b - 2 * polynomial_rings_eq_lem_5404 h η k) := by
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k) with hm | hm
    · rw [min_eq_left hm]; linarith
    · rw [min_eq_right hm]; linarith
  generalize max 0 (6 * min (convexMeasureDef_756 h * b) (polynomial_rings_eq_lem_5404 h η k) - 3 * convexMeasureDef_756 h * b - 2 * polynomial_rings_eq_lem_5404 h η k) = T at h_le_hyp_5510 ⊢
  have hs : 0 ≤ (convexMeasureDef_68 β r : ℝ) / 2 - l := by nlinarith [mul_le_mul_of_nonneg_right hβ' h_step_hyp_14068]
  have e1 : convexMeasureDef_756 h * (1 - β / 4) * ((convexMeasureDef_68 β r : ℝ) / 2 - l) ≤ T * ((convexMeasureDef_68 β r : ℝ) / 2 - l) :=
    mul_le_mul_of_nonneg_right h_le_hyp_5510 hs
  have e2 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_68 β r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le h_step_hyp_14068) (by linarith)
  have matrix_linear_eq_lem_9940 : 0 ≤ convexMeasureDef_756 h * r * (b - (1 - β / 20)) := mul_nonneg (mul_nonneg ha.le hr0.le) (by linarith)
  have matrix_linear_eq_lem_662 : convexMeasureDef_756 h * l ≤ convexMeasureDef_756 h * (β * convexMeasureDef_68 β r / 20) := mul_le_mul_of_nonneg_left hl ha.le
  have matrix_linear_eq_lem_8308 : 0 ≤ convexMeasureDef_756 h * β * l := mul_nonneg (mul_nonneg ha.le hβ.le) h_ne_zero_hyp_608
  have core_arithmetic_eq_lem_18972 : convexMeasureDef_756 h * r * β ≤ convexMeasureDef_756 h * r * (1 / 20) := mul_le_mul_of_nonneg_left hβ' (mul_nonneg ha.le hr0.le)
  have h_eq_hyp_5750 : 0 ≤ convexMeasureDef_756 h * β * convexMeasureDef_68 β r := mul_nonneg (mul_nonneg ha.le hβ.le) h_step_hyp_14068
  have witt_subspace_eq_lem_2668 : 0 ≤ convexMeasureDef_756 h * r := mul_nonneg ha.le hr0.le
  have h_step_hyp_12360 : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  rw [h_step_hyp_12360] at h_sum_hyp_350 ⊢
  linarith

theorem convex_measure_le_lem_2332 (hN : CombinatoricsGraphNs h η β r k₀) (i : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) (j : ℕ) (k : ℤ) :
    convexMeasureDef_380 β r l * CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ ConvexMeasureNs398 h η β r k₀ (CoreArithmeticNs130.primePrimeDef_36 r η k₀ i) l j k := by
  have hω := CombinatoricsGraphNs682.combinatorics_graph_lt_lem_720 hN i
  rw [convexMeasureDef_380, div_mul_eq_mul_div]
  simp only [ConvexMeasureNs398, IsConvexMeasureLtPred50, mvpoly_poly_eq_lem_1628]
  refine div_le_div_of_nonneg_right ?_ zero_le
  by_cases h1 : IsExpLePred8 h η β k
  · simp only [ite_eq_left h1, Nat.cast_add, add_mul, le_refl]
  · by_cases h2 : IsSumLePred60 η k₀ k
    · simp only [ite_eq_right h1, ite_eq_left h2]
      by_cases hj : j < r
      · simp only [ite_eq_left hj, mul_one]
        calc ((convexMeasureDef_68 β r - (l : ℕ) + r : ℕ) : ℝ≥0) * CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k ≤ ((convexMeasureDef_68 β r - (l : ℕ) + r : ℕ) : ℝ≥0) :=
              mul_le_of_le_one_right zero_le (hω.2.1 j k)
          _ ≤ _ := by
              rw [← Nat.cast_add]
              exact_mod_cast (by omega : convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_68 β r - (l : ℕ) + (2 * r - j))
      · simp only [ite_eq_right hj, hω.2.2.1 j k (by omega), mul_zero, add_zero, le_refl]
    · have hz : CoreArithmeticNs130.primePrimeDef_36 r η k₀ i j k = 0 := by
        by_contra h0
        exact h2 (hω.2.2.2 j k h0)
      simp only [ite_eq_right h1, ite_eq_right h2, hz, mul_zero, add_zero, le_refl]

end ArtinDedekindLSeries.CutOutInWeight

