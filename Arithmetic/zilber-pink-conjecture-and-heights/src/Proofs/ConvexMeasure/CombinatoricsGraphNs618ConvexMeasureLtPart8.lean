module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardNeZero
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LimitsCoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1892
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem convex_measure_lt_lem_38 (U : Set ℝ) (t : ℝ≥0) (j i : ℕ) (μ : ℝ) :
    (t • IsPrimeZmodLtPred4 j (artinGaloisDef_1432 U)) i μ = if i < j then t * artinGaloisDef_1432 U μ else 0 := by
  unfold IsPrimeZmodLtPred4
  by_cases h : i < j <;> simp [h]

theorem measurable_prop_lem_76 {U : Set ℝ} (hU : MeasurableSet U) (t : ℝ≥0) (j i : ℕ) :
    Measurable ((t • IsPrimeZmodLtPred4 j (artinGaloisDef_1432 U)) i) := by
  have hg : Measurable (artinGaloisDef_1432 U) := measurable_real_toNNReal.indicator hU
  unfold IsPrimeZmodLtPred4
  by_cases h : i < j
  · simp [h, hg.const_smul]
  · rw [Pi.smul_apply, if_neg h, _root_.smul_zero]
    exact measurable_zero

theorem artin_galois_eq_lem_208 {a f : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hf : ∀ i, Measurable (f i))
    (h_exists_hyp_268 : ∀ i μ, a (i + 1) μ - f (i + 1) μ ≤ a i μ - f i μ) : ConvexMeasureNs1910 n (a - f) := by
  obtain ⟨hm, ⟨B, hB⟩, -, hz⟩ := ha
  refine ⟨fun i => (hm i).sub (hf i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, h_exists_hyp_268, fun i hi => ?_⟩
  funext μ
  simp [hz i hi]

theorem convex_measure_le_of_measurable_lem_52 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {ω : ℝ≥0}
    (hω : ∀ μ ∈ U, a m μ - c m μ = ω * μ.toNNReal) :
    ConvexMeasureNs1910 n (a - min ω 1 • IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) ∧ ConvexMeasureNs1910 n (c - min ω 1 • IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) ∧
      (∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (c - min ω 1 • IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) i μ ≤ (a - min ω 1 • IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) i μ) ∧
      min ω 1 • IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) + (a - min ω 1 • IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) = a ∧
      min ω 1 • IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) + (c - min ω 1 • IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) = c := by
  set θ := min ω 1 with hθ
  have h_le_hyp_9186 : θ ≤ ω := min_le_left _ _
  have hanti : ∀ μ {i j : ℕ}, i ≤ j → a j μ ≤ a i μ := fun μ i j h =>
    antitone_nat_of_succ_le (f := fun k => a k μ) (fun k => ha.2.2.1 k μ) h
  have val_fld_1074 : ∀ μ, μ ∉ U → artinGaloisDef_1432 U μ = 0 := fun μ hμ => Set.indicator_of_notMem hμ _
  have key : ∀ μ ∈ U, c m μ + θ * artinGaloisDef_1432 U μ ≤ a m μ := by
    intro μ hμ
    have hca := (hac m μ (hUI hμ)).1
    have h1 : θ * artinGaloisDef_1432 U μ ≤ a m μ - c m μ := by
      rw [hω μ hμ, artinGaloisDef_1432, Set.indicator_of_mem hμ]
      exact mul_le_mul_of_nonneg_right h_le_hyp_9186 zero_le
    calc c m μ + θ * artinGaloisDef_1432 U μ ≤ c m μ + (a m μ - c m μ) := add_le_add le_rfl h1
      _ = a m μ := add_tsub_cancel_of_le hca
  have h_step_hyp_3008 : ∀ i, ∀ μ ∈ U, i ≤ m → θ * artinGaloisDef_1432 U μ ≤ a i μ := fun i μ hμ hi =>
    (le_add_self.trans (key μ hμ)).trans (hanti μ hi)
  have h_cont_hyp_32 : ∀ i, ∀ μ ∈ U, i < m → θ * artinGaloisDef_1432 U μ ≤ c i μ := fun i μ hμ hi =>
    (h_step_hyp_3008 (i + 1) μ hμ hi).trans ((hac i μ (hUI hμ)).2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine artin_galois_eq_lem_208 ha (fun i => measurable_prop_lem_76 hU _ _ i)
      (fun i μ => ?_)
    rw [convex_measure_lt_lem_38, convex_measure_lt_lem_38]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((add_le_add (hac i μ (hUI hμ)).2 le_rfl).trans (key μ hμ))
      · rw [tsub_zero, tsub_zero]
        exact ha.2.2.1 i μ
    · rw [val_fld_1074 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact ha.2.2.1 i μ
  · refine artin_galois_eq_lem_208 hc (fun i => measurable_prop_lem_76 hU _ _ i)
      (fun i μ => ?_)
    rw [convex_measure_lt_lem_38, convex_measure_lt_lem_38]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · exact absurd (by omega) h2
      · obtain rfl : m = i + 1 := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right ((key μ hμ).trans (hac i μ (hUI hμ)).2)
      · rw [tsub_zero, tsub_zero]
        exact hc.2.2.1 i μ
    · rw [val_fld_1074 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact hc.2.2.1 i μ
  · intro i μ h_step_hyp_47430
    simp only [Pi.sub_apply]
    rw [convex_measure_lt_lem_38, convex_measure_lt_lem_38]
    by_cases hμ : μ ∈ U
    · split_ifs with h1 h2 h2
      · exact tsub_le_tsub_right (hac i μ h_step_hyp_47430).1 _
      · exact absurd (by omega) h2
      · obtain rfl : i = m := by omega
        rw [tsub_zero]
        exact le_tsub_of_add_le_right (key μ hμ)
      · rw [tsub_zero, tsub_zero]
        exact (hac i μ h_step_hyp_47430).1
    · rw [val_fld_1074 μ hμ, mul_zero, ite_self, ite_self, tsub_zero, tsub_zero]
      exact (hac i μ h_step_hyp_47430).1
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [convex_measure_lt_lem_38]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact h_step_hyp_3008 i μ hμ (by omega)
      · rw [val_fld_1074 μ hμ, mul_zero]
        exact zero_le
    · exact zero_le
  · funext i μ
    simp only [Pi.add_apply, Pi.sub_apply]
    refine add_tsub_cancel_of_le ?_
    rw [convex_measure_lt_lem_38]
    split_ifs with hi
    · by_cases hμ : μ ∈ U
      · exact h_cont_hyp_32 i μ hμ hi
      · rw [val_fld_1074 μ hμ, mul_zero]
        exact zero_le
    · exact zero_le

theorem measurable_eq_lem_10 : MeasurableSet (matrix_linear_eq_lem_80 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (convex_measure_subset_lem_40 (p := p)).1.1

theorem measurable_le_lem_42 (f g : ℝ → ℝ≥0) : primeIntegralPrimeDef p f g = primeIntegralPrimeDef p g f := by
  unfold primeIntegralPrimeDef
  congr 1
  funext μ
  ring

theorem convex_measure_eq_zero_lem_78 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : primeIntegralPrimeDef p f (t • g) = t * primeIntegralPrimeDef p f g := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem matrix_linear_eq_lem_3640 {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) :
    ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨hf.indicator measurable_eq_lem_10, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, hB μ]
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

theorem convex_measure_eq_of_measurable_lem_164 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) : ConvexMeasureNs1140 p (artinGaloisDef_1432 U) := by
  obtain ⟨hm, hb⟩ := ConvexMeasureNs1460.measurable_le_lem_58 hU hUI
  exact ⟨hm, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact hb μ⟩⟩

theorem sum_mem_lem_82 {ι : Type} (s : Finset ι) {f : ι → ℝ → ℝ≥0} (hf : ∀ i, ConvexMeasureNs1140 p (f i)) :
    ConvexMeasureNs1140 p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ConvexMeasureNs1140.const (p := p) 0
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (hf j).add ih

theorem sum_mem_lem_1802 {ι : Type} {δ : ℝ → ℝ≥0} (hδ : ConvexMeasureNs1140 p δ) (s : Finset ι) {f : ι → ℝ → ℝ≥0}
    (hf : ∀ i, ConvexMeasureNs1140 p (f i)) : primeIntegralPrimeDef p δ (∑ i ∈ s, f i) = ∑ i ∈ s, primeIntegralPrimeDef p δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primeIntegralPrimeDef]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, convex_measure_eq_lem_2398 (hf j) (sum_mem_lem_82 s hf) hδ, ih]

theorem convex_measure_eq_of_measurable_lem_146 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {j : ℕ} (hj : j ≤ n)
    {t : ℝ≥0} (ht : t ≤ 1) : ConvexMeasureNs1910 n (t • IsPrimeZmodLtPred4 j (artinGaloisDef_1432 U)) := by
  refine ConvexMeasureNs1460.convex_measure_eq_of_measurable_lem_44 hU hUI (fun i => if i < j then t else 0) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i hi => ?_)
  · rw [Pi.smul_apply]
    unfold IsPrimeZmodLtPred4
    split_ifs <;> simp
  · split_ifs <;> simp [ht]
  · split_ifs <;> first | exact le_rfl | exact zero_le | omega
  · rw [if_neg (by omega)]

theorem sum_mem_lem_110 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n) (f : ℕ → ℝ → ℝ≥0) (x₁ : ℝ≥0)
    {g : ℕ → ℝ → ℝ≥0} (hg : ∀ i, g i = (if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) • artinGaloisDef_1432 U) :
    matrixMatrixDef_4 p n f g = ∑ i ∈ Finset.range m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) (artinGaloisDef_1432 U) + x₁ * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f m)) (artinGaloisDef_1432 U) := by
  unfold matrixMatrixDef_4
  have hP : ∀ i, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i)) =
      ((if i < m then 1 else if i = m then x₁ else 0 : ℝ≥0) : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) (artinGaloisDef_1432 U) := by
    intro i
    rw [hg i, ConvexMeasureNs1460.convex_measure_lt_lem_92, ConvexMeasureNs1460.convex_measure_mem_lem_300 hUI, convex_measure_eq_zero_lem_78]
  have hsplit : ∀ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i)) =
      (if i < m then primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) (artinGaloisDef_1432 U) else 0) +
        (if i = m then x₁ * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f i)) (artinGaloisDef_1432 U) else 0) := by
    intro i _
    rw [hP i]
    rcases lt_trichotomy i m with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.2 h.le, h.ne']
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) m,
    if_pos (Finset.mem_range.2 hm), ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem convex_measure_eq_of_measurable_lem_16 {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {f f' : ℝ → ℝ≥0}
    (hf' : Measurable f') (hb : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (t : ℝ≥0) (h : f = t • artinGaloisDef_1432 U + f') :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (artinGaloisDef_1432 U) = primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f') (artinGaloisDef_1432 U) + t * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have hc : AnalyticZeroFree.core_arithmetic_prop_lem_2 p f = t • artinGaloisDef_1432 U + AnalyticZeroFree.core_arithmetic_prop_lem_2 p f' := by
    rw [h]
    funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    · have hμU : μ ∉ U := fun h' => hμ (hUI h')
      simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, artinGaloisDef_1432, hμU]
  have hγ := convex_measure_eq_of_measurable_lem_164 hU hUI
  have hγ' : ConvexMeasureNs1140 p (t • artinGaloisDef_1432 U) := ⟨hγ.1.const_smul t, by
    obtain ⟨B, hB⟩ := hγ.2
    refine ⟨t * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) zero_le⟩
  rw [hc, measurable_le_lem_42, convex_measure_eq_lem_2398 hγ' (matrix_linear_eq_lem_3640 hf' hb) hγ, convex_measure_eq_zero_lem_78, measurable_le_lem_42 (artinGaloisDef_1432 U) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f')]
  ring

theorem convex_measure_prop_of_zmod_lem_108 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureConeNs2 E (primeZmodDef_20 S n a E) := by
  have h := (convex_measure_eq_lem_5850 S ha le_rfl hE).1
  have hr : zmodZmodDef p n ∘ E = E := by
    funext ω
    simp [zmodZmodDef]
  rwa [hr] at h

theorem convex_measure_prop_of_zmod_lem_146 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (v : OnePoint (ZMod p)) : ConvexMeasureConeNs14 (zmodDef_164 S n a c E₁ E₂ v) ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (zmodDef_164 S n a c E₁ E₂ v) := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  refine ⟨CoreArithmeticNs74.core_arithmetic_eq_lem_20798 (convex_measure_eq_lem_180 S ha) (convex_measure_eq_lem_180 S hc) hl,
    ConvexMeasureNs1908.convex_measure_eq_lem_178 ((convex_measure_prop_of_zmod_lem_108 S ha hl.computable_eq_lem_10).mono ?_) ((convex_measure_prop_of_zmod_lem_108 S hc hl.snd).mono ?_)⟩
  · intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    cases v with
    | infty => simp [absZmodDef_14, h.2]
    | coe s => simp [absZmodDef_14, h.1, h.2]
  · intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    cases v with
    | infty => simp [absZmodDef_26, h.1]
    | coe s => simp [absZmodDef_26, h.2]

theorem convex_measure_eq_of_zmod_lem_236 {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (t : ℝ≥0)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodDef_164 S n (t • a) (t • c) E₁ E₂ v = t • zmodDef_164 S n a c E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) hE v
  unfold zmodDef_164 convexMeasureDef_462
  rw [artin_galois_mem_lem_746 S ha t hL.computable_eq_lem_10, artin_galois_mem_lem_746 S hc t hL.snd, CoreArithmeticNs3666.convex_measure_eq_lem_5054]

end AnalyticZeroFree.ConvexMeasureNs1892
