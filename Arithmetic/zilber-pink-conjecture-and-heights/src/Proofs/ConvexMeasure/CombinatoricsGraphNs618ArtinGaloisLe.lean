module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureDvd
public import Proofs.ConvexMeasure.IndepFramesSurjective
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs2132
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem artin_galois_le_of_val_lem (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (μ : ℝ) : artinGaloisDef_1432 U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using h.2.le
  · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
theorem convex_measure_prop_of_measurable_lem_18 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {j : ℕ}
    (hj : j ≤ n) : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 j (artinGaloisDef_1432 U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact measurable_real_toNNReal.indicator hU
    · exact measurable_const
  · unfold IsPrimeZmodLtPred4; split_ifs
    · exact artin_galois_le_of_val_lem hW hUI μ
    · exact zero_le
  · unfold IsPrimeZmodLtPred4; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold IsPrimeZmodLtPred4; rw [if_neg (by omega)]

omit [W.IsDense] in
theorem convex_measure_eq_of_measurable_lem_152 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (ha : ConvexMeasureNs1910 n a) (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_le_hyp_3642 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    ConvexMeasureNs1910 n (fun i μ => a i μ - θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ) := by
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [IsPrimeZmodLtPred4]
    by_cases hμ : μ ∈ U
    · have hg : artinGaloisDef_1432 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have core_arithmetic_eq_of_has_deriv_lem : i = m := by omega
          subst core_arithmetic_eq_of_has_deriv_lem
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (h_le_hyp_3642 μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact ha.2.2.1 i μ
    · have hg : artinGaloisDef_1432 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

omit [W.IsDense] in
theorem convex_measure_eq_of_measurable_lem_82 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (hc : ConvexMeasureNs1910 n c) (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_le_hyp_3642 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    ConvexMeasureNs1910 n (fun i μ => c i μ - θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ) := by
  have hb := convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i => (hc.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [IsPrimeZmodLtPred4]
    by_cases hμ : μ ∈ U
    · have hg : artinGaloisDef_1432 U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have core_arithmetic_eq_of_has_deriv_lem : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [core_arithmetic_eq_of_has_deriv_lem] at h4
          have h5 : c m μ ≤ a m μ - θ     * μ.toNNReal :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (h_le_hyp_3642 μ hμ))
          rw [core_arithmetic_eq_of_has_deriv_lem]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact hc.2.2.1 i μ
    · have hg : artinGaloisDef_1432 U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

omit [W.IsDense] in
theorem convex_measure_mem_lem_494 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (t : ℝ≥0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t • artinGaloisDef_1432 U) = t • artinGaloisDef_1432 U := by
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
  · have hμU : μ ∉ U := fun h => hμ (hUI h)
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, artinGaloisDef_1432, Set.indicator_of_notMem hμU]

omit [W.IsDense] in
theorem convex_measure_eq_lem_3510 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (t t' : ℝ≥0) :
    primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t • artinGaloisDef_1432 U)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t' • artinGaloisDef_1432 U)) = ((t : ℝ) - t') ^ 2 * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  rw [convex_measure_mem_lem_494 hUI, convex_measure_mem_lem_494 hUI]
  unfold primeIntegralPrimeDef_4 primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem convex_measure_eq_lem_1660 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) :
    finrankSubmoduleLogDef p n (IsConvexMeasureLtPred24 U m ε) (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) = (ε : ℝ) ^ 2 * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  unfold finrankSubmoduleLogDef
  rw [Finset.sum_eq_single m]
  · have h1 : IsConvexMeasureLtPred24 U m ε m = (1 - ε) • artinGaloisDef_1432 U := by simp [IsConvexMeasureLtPred24]
    have h2 : IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) m = (1 : ℝ≥0) •  artinGaloisDef_1432 U := by simp [IsPrimeZmodLtPred4]
    rw [h1, h2, convex_measure_eq_lem_3510 hUI, NNReal.coe_sub hε]
    push_cast
    ring
  · intro i _ hi
    have h : IsConvexMeasureLtPred24 U m ε i = IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i := by
      simp only [IsConvexMeasureLtPred24, IsPrimeZmodLtPred4]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold primeIntegralPrimeDef_4
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem convex_measure_eq_lem_7546 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n) (ε : ℝ≥0) :
    finrankSubmoduleLogDef p n (IsZmodLtPred2 U m ε) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) = (ε : ℝ) ^ 2 * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  unfold finrankSubmoduleLogDef
  rw [Finset.sum_eq_single m]
  · have h1 : IsZmodLtPred2 U m ε m = ε • artinGaloisDef_1432 U := by simp [IsZmodLtPred2]
    have h2 : IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) m = (0 : ℝ≥0) •  artinGaloisDef_1432 U := by simp [IsPrimeZmodLtPred4]
    rw [h1, h2, convex_measure_eq_lem_3510 hUI]
    push_cast
    ring
  · intro i _ hi
    have h : IsZmodLtPred2 U m ε i = IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i := by
      simp only [IsZmodLtPred2, IsPrimeZmodLtPred4]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold primeIntegralPrimeDef_4
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem convex_measure_prop_of_measurable_lem_122 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ}
    (hm : m < n) (ε : ℝ≥0) : ConvexMeasureNs1910 n (IsConvexMeasureLtPred24 U m ε) := by
  have hg : Measurable (artinGaloisDef_1432 U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * artinGaloisDef_1432 U μ ≤ artinGaloisDef_1432 U μ := fun μ =>
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsConvexMeasureLtPred24; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold IsConvexMeasureLtPred24; split_ifs
    · exact artin_galois_le_of_val_lem hW hUI μ
    · exact (hle μ).trans (artin_galois_le_of_val_lem hW hUI μ)
    · exact zero_le
  · unfold IsConvexMeasureLtPred24
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold IsConvexMeasureLtPred24; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem convex_measure_prop_of_measurable_lem_40 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ}
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) : ConvexMeasureNs1910 n (IsZmodLtPred2 U m ε) := by
  have hg : Measurable (artinGaloisDef_1432 U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * artinGaloisDef_1432 U μ ≤ artinGaloisDef_1432 U μ := fun μ =>
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold IsZmodLtPred2; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold IsZmodLtPred2; split_ifs
    · exact artin_galois_le_of_val_lem hW hUI μ
    · exact (hle μ).trans (artin_galois_le_of_val_lem hW hUI μ)
    · exact zero_le
  · unfold IsZmodLtPred2
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold IsZmodLtPred2; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem convex_measure_prop_of_measurable_lem_90 (hW : IsConvexMeasureIffPred8) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := by
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  refine ⟨hf.indicator h_step_hyp_47430, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]; exact hB μ
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]; exact zero_le

omit [W.IsDense] in
theorem convex_measure_eq_zero_lem_612 (f g : ℝ → ℝ≥0) (t : ℝ≥0) : primeIntegralPrimeDef p f (t • g) = t * primeIntegralPrimeDef p f g := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem convex_measure_eq_zero_lem_746 (f : ℝ → ℝ≥0) : primeIntegralPrimeDef p f 0 = 0 := by
  unfold primeIntegralPrimeDef; simp

omit [W.IsDense] in
theorem convex_measure_eq_zero_lem_280 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p 0 = 0 := by
  funext μ; simp [AnalyticZeroFree.core_arithmetic_prop_lem_2]

omit [W.IsDense] in
theorem measurable_le_lem_42 (f g : ℝ → ℝ≥0) : primeIntegralPrimeDef p f g = primeIntegralPrimeDef p g f := by
  unfold primeIntegralPrimeDef; congr 1; funext μ; ring

omit [W.IsDense] in
theorem convex_measure_eq_of_measurable_lem_160 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (h_le_hyp_3642 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) (i : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((fun μ => a i μ - θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ) + fun μ => c i μ - θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ))
            (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) +
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((fun μ => a i μ - θ * IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ) ⊓ fun μ => c i μ - θ * IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i - IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i)) -
        (if i < m then 2 * θ * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) else 0) := by
  classical
  have hcg : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by simpa using convex_measure_mem_lem_494 hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → artinGaloisDef_1432 U μ = 0 := fun μ h => Set.indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → artinGaloisDef_1432 U μ = μ.toNNReal := fun μ h => Set.indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have h_step_hyp_15318 : ConvexMeasureNs1140 p (artinGaloisDef_1432 U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact artin_galois_le_of_val_lem hW hUI μ⟩⟩
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U := by simp [IsPrimeZmodLtPred4, h]
    have hb : IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U := by simp [IsPrimeZmodLtPred4, show i < m + 1 by omega]
    rw [he, hb, tsub_self, convex_measure_eq_zero_lem_280, convex_measure_eq_zero_lem_746,             add_zero, if_pos h, hcg]
    rw [measurable_le_lem_42 _ (artinGaloisDef_1432 U), measurable_le_lem_42 _ (artinGaloisDef_1432 U),    measurable_le_lem_42 _ (artinGaloisDef_1432 U)]
    have hsum : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) =
        AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((fun μ => a i μ - θ * artinGaloisDef_1432 U μ) + fun μ => c i μ - θ * artinGaloisDef_1432 U μ) + (2 * θ) • artinGaloisDef_1432 U := by
      funext μ
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
        have h1 : θ * artinGaloisDef_1432 U μ ≤ a i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]; exact (h_le_hyp_3642 μ hμU).trans  (tsub_le_self.trans (hanti μ (by omega)))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        have h2 : θ * artinGaloisDef_1432 U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (h_le_hyp_3642 μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
      · have hμU : μ ∉ U := fun h' => hμ (hUI h')
        simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, hg0 μ hμU]
    have hca : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := convex_measure_prop_of_measurable_lem_90 hW (ha.1 i) (h_step_hyp_42998 i)
    have hcc : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) := convex_measure_prop_of_measurable_lem_90 hW (hc.1 i) (hBc i)
    have hX : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((fun μ => a i μ - θ * artinGaloisDef_1432 U μ) + fun μ => c i μ - θ * artinGaloisDef_1432 U μ)) :=
      convex_measure_prop_of_measurable_lem_90 hW (((ha.1 i).sub (measurable_const.mul    h_step_hyp_15318.1)).add ((hc.1 i).sub (measurable_const.mul h_step_hyp_15318.1)))
        (B := MatrixLinearNs1932 + MatrixLinearNs2072) fun μ => add_le_add (tsub_le_self.trans (h_step_hyp_42998 i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := convex_measure_eq_lem_2398 hca hcc h_step_hyp_15318
    rw [hsum, convex_measure_eq_lem_2398 hX (h_step_hyp_15318.smul _) h_step_hyp_15318, convex_measure_eq_zero_lem_612] at e1
    push_cast at e1
    linarith
  · subst h
    have he : IsPrimeZmodLtPred4 i (artinGaloisDef_1432 U) i = 0 := by simp [IsPrimeZmodLtPred4]
    have hb : IsPrimeZmodLtPred4 (i + 1) (artinGaloisDef_1432 U) i = artinGaloisDef_1432 U := by simp [IsPrimeZmodLtPred4]
    rw [he, hb, tsub_zero, convex_measure_eq_zero_lem_280, convex_measure_eq_zero_lem_746, convex_measure_eq_zero_lem_746, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (h_le_hyp_3642 μ hμU))
      · rw [hg0 μ hμU, mul_zero, tsub_zero]; exact (hac i μ hμ).1
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  · have he : IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i = 0 := by simp [IsPrimeZmodLtPred4, show ¬ i < m by omega]
    have hb : IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i = 0 := by simp [IsPrimeZmodLtPred4, show ¬ i < m + 1 by omega]
    rw [he, hb, if_neg (by omega)]
    simp [convex_measure_eq_zero_lem_280, convex_measure_eq_zero_lem_746]

end AnalyticZeroFree.Cone.ConvexMeasureNs2132
