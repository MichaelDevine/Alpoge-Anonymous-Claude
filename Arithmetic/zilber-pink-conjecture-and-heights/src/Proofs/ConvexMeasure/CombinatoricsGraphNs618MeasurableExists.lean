module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinearLin
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLeMeasurable

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone.ConvexMeasureNs2132 AnalyticZeroFree.ConvexMeasureNs682

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

private theorem measurable_exists_lem : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem convex_measure_eq_of_measurable_lem_40 {f x y : ℝ → ℝ≥0} (θ : ℝ≥0) (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hx : Measurable x) (hxb : ∃ B : ℝ≥0, ∀ μ, x μ ≤ B) (hy : Measurable y) (hyb : ∃ B : ℝ≥0, ∀ μ, y μ ≤ B)
    (hle : ∀ μ, θ * x μ ≤ f μ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f - θ • x)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p y) + θ * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p x) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p y) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p y) := by
  have hd : Measurable (f - θ • x) := hf.sub (hx.const_smul θ)
  have hdb : ∃ B : ℝ≥0, ∀ μ, (f - θ • x) μ ≤ B := by
    obtain ⟨B, hB⟩ := hfb
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have core_arithmetic_le_lem_4728 := core_arithmetic_le_lem_102 (p := p) (measurable_sum_mem_lem (p := p) hd hdb).1 (measurable_sum_mem_lem (p := p) hy hyb).1
  have core_arithmetic_le_lem_2850 := core_arithmetic_le_lem_102 (p := p) (measurable_sum_mem_lem (p := p) hx hxb).1 (measurable_sum_mem_lem (p := p) hy hyb).1
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul, ← integral_add core_arithmetic_le_lem_4728 (core_arithmetic_le_lem_2850.const_mul _)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [NNReal.coe_sub (hle μ)]
    push_cast
    ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
private theorem convex_measure_eq_lem_7260 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (U.indicator 1)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U)) = primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) := by
  unfold primeIntegralPrimeDef primeIntegralPrimeDef_2
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ U
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_of_mem (hUI hμ), Set.indicator_of_mem hμ]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_of_notMem hμ]


theorem convex_measure_prop_of_measurable_card_lem_40 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {r : ℝ → ℝ≥0} (hr : Measurable r) (core_arithmetic_eq_lem_22782 : ∃ B : ℝ≥0, ∀ μ, r μ ≤ B) {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) (matrix_linear_mem_lem_1702 : ∀ μ ∈ U, t ≤ r μ) :
    m * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p r) (artinGaloisDef_1432 U) + t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n r) L) (zmodDef_20 S n N U m E₁ E₂) := by
  classical
  have h_finrank_le_hyp_46 := ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hF
  have hL : MatrixLinearNs1134 L := MatrixLinearNs1134.computable_eq_lem_10 h_finrank_le_hyp_46
  have hL' : MatrixLinearNs1134 L' := MatrixLinearNs1134.snd h_finrank_le_hyp_46
  have hgm : Measurable (artinGaloisDef_1432 U) := (measurable_real_toNNReal).indicator hU
  have hgb : ∃ B : ℝ≥0, ∀ μ, artinGaloisDef_1432 U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_subset_hyp_240 hμ).2
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]⟩
  have h_eq_hyp_3992 : Measurable (U.indicator (1 : ℝ → ℝ≥0)) := measurable_const.indicator hU
  have h1b : ∃ B : ℝ≥0, ∀ μ, U.indicator (1 : ℝ → ℝ≥0) μ ≤ B := ⟨1, fun μ => by
    by_cases hμ : μ ∈ U <;> simp [hμ]⟩
  have hle : ∀ μ, t * U.indicator (1 : ℝ → ℝ≥0) μ ≤ r μ := fun μ => by
    by_cases hμ : μ ∈ U
    · simpa [hμ] using matrix_linear_mem_lem_1702 μ hμ
    · simp [hμ]
  set d : ℝ → ℝ≥0 := r - t • U.indicator 1 with h_step_hyp_16406
  have hdm : Measurable d := hr.sub (h_eq_hyp_3992.const_smul t)
  have hdb : ∃ B : ℝ≥0, ∀ μ, d μ ≤ B := by
    obtain ⟨B, hB⟩ := core_arithmetic_eq_lem_22782
    exact ⟨B, fun μ => tsub_le_self.trans (hB μ)⟩
  have hx := convex_measure_prop_of_measurable_lem_120 (n := n) h_eq_hyp_3992 h1b
  have hxt : ConvexMeasureNs1910 n (t • IsPrimeZmodLtPred4 n (U.indicator (1 : ℝ → ℝ≥0))) := by
    obtain ⟨hm', ⟨B, hB⟩, hd', hz⟩ := hx
    refine ⟨fun i => (hm' i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hd' i μ) zero_le
    · simp [hz i hi]
  have hd := convex_measure_prop_of_measurable_lem_120 (n := n) hdm hdb
  have hsplit : IsPrimeZmodLtPred4 n r = t • IsPrimeZmodLtPred4 n (U.indicator 1) + IsPrimeZmodLtPred4 n d := by
    funext i μ
    simp only [IsPrimeZmodLtPred4, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · simp only [h_step_hyp_16406, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_tsub_cancel_of_le (hle μ)]
    · simp
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ ≤ IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ ∧
      IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) (i + 1) μ ≤ IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ := by
    intro i μ _
    simp only [IsPrimeZmodLtPred4]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have h_prod_mem_hyp_4 : ∀ w, (m : ℝ) * (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p r) (artinGaloisDef_1432 U) - t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U)) ≤
      tensorLiouvilleDef_126 (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n d) L)
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) := by
    intro w
    have h := sum_le_of_zmod_lem_34 S hd measurable_exists_lem hb he hint hE hF w
    rw [artin_galois_eq_zero_lem_536 S hL', convex_measure_eq_lem_2852, add_zero] at h
    have hz : ∀ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i - IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) = 0 := by
      intro i _
      have h0 : IsPrimeZmodLtPred4 n d i ⊓ (0 : ℕ → ℝ → ℝ≥0) i = 0 := by
        funext μ
        simp
      rw [h0, convex_measure_eq_zero_lem_280, measurable_le_lem_42, convex_measure_eq_zero_lem_746]
    rw [Finset.sum_eq_zero hz, add_zero] at h
    refine le_trans (le_of_eq ?_) h
    have hsub := convex_measure_eq_of_measurable_lem_40 (p := p) t hr core_arithmetic_eq_lem_22782 h_eq_hyp_3992 h1b hgm hgb hle
    rw [convex_measure_eq_lem_7260 hUI, measurable_exists_lem_6 hUI] at hsub
    unfold matrixMatrixDef_4
    have hs : ∀ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 n d i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) =
        if i < m then primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p d) (artinGaloisDef_1432 U) else 0 := by
      intro i hi
      have core_arithmetic_prop_lem_2620 : i < n := Finset.mem_range.1 hi
      simp only [IsPrimeZmodLtPred4, core_arithmetic_prop_lem_2620, ite_true]
      split_ifs
      · rw [measurable_exists_lem_6 hUI]
      · rw [convex_measure_eq_zero_lem_280, convex_measure_eq_zero_lem_746]
    rw [Finset.sum_congr rfl hs, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range, h_step_hyp_16406]
    rw [← hsub]
    ring
  set ξ := zmodDef_20 S n N U m E₁ E₂ with h_step_hyp_45016
  have h_le_hyp_1950 : 0 < N.card := by omega
  have val_fld_4070 : (0 : ℝ) < N.card := by exact_mod_cast h_le_hyp_1950
  have hsum : (N.card : ℝ) * ((m : ℝ) * (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p r) (artinGaloisDef_1432 U) - t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U))) ≤
      ∑ w ∈ N, tensorLiouvilleDef_126 (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n d) L)
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => tensorLiouvilleDef_126 (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n d) L)
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w)) _ (fun w _ => h_prod_mem_hyp_4 w)
    simpa [nsmul_eq_mul] using h
  have hgen := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n d) L)
  have h_step_hyp_46490 : (m : ℝ) * (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p r) (artinGaloisDef_1432 U) - t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U)) ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n d) L)) ξ := by
    have h2 : (N.card : ℝ)⁻¹ * ((N.card : ℝ) * ((m : ℝ) * (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p r) (artinGaloisDef_1432 U) - t * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U)))) ≤
        (N.card : ℝ)⁻¹ * ∑ w ∈ N, tensorLiouvilleDef_126 (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n d) L)
          (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) :=
      mul_le_mul_of_nonneg_left hsum (inv_pos.mpr val_fld_4070).le
    rw [← mul_assoc, inv_mul_cancel₀ val_fld_4070.ne', one_mul] at h2
    exact h2.trans hgen
  have h_norm_lt_hyp_26 := AnalyticZeroFree.ConvexMeasureNs682.card_le_of_measurable_lem_8 S hW hU hUI hlo h_subset_hyp_240 hm hk hE core_arithmetic_eq_lem_15176 hF ht
  have prod_prop_lem := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 ξ (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (t • primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (U.indicator 1)) L)
    (primeZmodDef_20 S n (IsPrimeZmodLtPred4 n d) L)
  rw [hsplit, convex_measure_eq_lem_6886 S hxt hd hL, artin_galois_mem_lem_746 S hx t hL]
  nlinarith [prod_prop_lem, h_step_hyp_46490, h_norm_lt_hyp_26]

end AnalyticZeroFree.Cone
