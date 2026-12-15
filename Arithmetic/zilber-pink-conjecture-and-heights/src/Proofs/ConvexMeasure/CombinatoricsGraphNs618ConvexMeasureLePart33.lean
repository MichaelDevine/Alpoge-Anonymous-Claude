module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic2066
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart24

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem convex_measure_le_lem_1964 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (U : A.M.Sub Unit) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) :
    (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p ⊓ A.red P U) := by
  obtain ⟨hfin, -, -, hle⟩ := core_arithmetic_le_lem_3686 P h
  have hc : (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).ConvexMeasureNs128 := h.convex_measure_prop_lem_8 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 U).1
  have hd : ((coreArithmeticDef_2102 P 𝔟).convex_measure_prop_lem_8 (MatrixLinearNs1896.const (A.red P U))).ConvexMeasureNs128 := hfin.convex_measure_prop_lem_8 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1
  have hlg : ∀ e : ℕ, ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).b e) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (((coreArithmeticDef_2102 P 𝔟).convex_measure_prop_lem_8 (MatrixLinearNs1896.const (A.red P U))).b e) := by
    intro e
    rw [← A.convex_measure_eq_lem_6836 P ((𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).b e), ← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← ConvexMeasureNs826.convex_measure_eq_lem_1920]
    apply ConvexMeasureNs2062.convex_measure_le_lem_2072
    show A.red P (𝔟.b e ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ : Fin e => U) ≤
      (coreArithmeticDef_2102 P 𝔟).b e ⊓ ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun _ : Fin e => A.red P U
    refine le_inf (((A.red P).monotone inf_le_left).trans (hle e)) ?_
    exact ((A.red P).monotone inf_le_right).trans (MatrixLinearNs110.witt_subspace_eq_lem_1636 P (fun _ : Fin e => U)).le
  have key : (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 ≤ ((coreArithmeticDef_2102 P 𝔟).convex_measure_prop_lem_8 (MatrixLinearNs1896.const (A.red P U))).artinGaloisDef_56 := by
    by_contra hlt
    push_neg at hlt
    have hconv := hc.tendsto_prop_of_matrix_lem.sub hd.tendsto_prop_of_matrix_lem
    have matrixLinearDef_1242 : Filter.Tendsto (fun e : ℕ => (e : ℝ) * ((𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 -
        ((coreArithmeticDef_2102 P 𝔟).convex_measure_prop_lem_8 (MatrixLinearNs1896.const (A.red P U))).artinGaloisDef_56)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlt)
    have h_eq_hyp_6070 : Filter.Tendsto (fun e : ℕ => ((e : ℝ) * (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 -
        ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).b e)) - ((e : ℝ) * ((coreArithmeticDef_2102 P 𝔟).convex_measure_prop_lem_8 (MatrixLinearNs1896.const (A.red P U))).artinGaloisDef_56 -
        ConvexMeasureNs826.matrixLinearDef_900 (((coreArithmeticDef_2102 P 𝔟).convex_measure_prop_lem_8 (MatrixLinearNs1896.const (A.red P U))).b e))) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun e => by nlinarith [hlg e]) matrixLinearDef_1242
    exact not_tendsto_nhds_of_tendsto_atTop h_eq_hyp_6070 _ hconv
  calc (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 ≤ ((coreArithmeticDef_2102 P 𝔟).convex_measure_prop_lem_8 (MatrixLinearNs1896.const (A.red P U))).artinGaloisDef_56 := key
    _ ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p ⊓ (MatrixLinearNs1896.const (A.red P U)).convex_measure_eq_lem_120 p) :=
        MatrixLinearNs1896.convex_measure_le_lem_3798 _ _ hp
    _ = _ := by rw [MatrixLinearNs1896.convex_measure_eq_lem_1444]

theorem convex_measure_prop_lem_1764 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) {q : ℚ × ℚ} (hq : q ≠ 0) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P}
    (hp : p ≠ 0) {y : A.M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (h_diff_on_diff_eventually_hyp : ∀ U ∈ Set.range y.step, ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.convex_measure_eq_lem_120 q ⊓ U) ≤ (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 + ε) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 q)) y ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p)) (A.primeDef_126 P y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := core_arithmetic_le_lem_3686 P h
  have zmodDef_48 : val (𝔟.convex_measure_eq_lem_120 q) = val ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p) := by
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hq, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, hrk]
  have hf := FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_4 (𝔟.convex_measure_eq_lem_120 q) y
  have hg := FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_4 ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p) (A.primeDef_126 P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have matrix_linear_exists_lem_288 : ∀ b, (val (𝔟.convex_measure_eq_lem_120 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.convex_measure_eq_lem_120 q) else 0) ≤
      (val ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p ⊓ (A.primeDef_126 P y).step b) - if b ≤ 0 then val ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    have core_arithmetic_exists_lem_630 : (A.primeDef_126 P y).step b = A.red P (y.step b) := by simp [MatrixLinearNs110.primeDef_126]
    rw [core_arithmetic_exists_lem_630, zmodDef_48]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, A.witt_subspace_eq_of_prime_lem_12 P, inf_top_eq, inf_top_eq, zmodDef_48, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, MatrixLinearNs110.matrix_le_lem_152 P, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := h_diff_on_diff_eventually_hyp (y.step b) ⟨b, rfl⟩
        have h2 := convex_measure_le_lem_1964 P h (y.step b) hp
        simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920]
        linarith
  rw [FilteredRingGrading.ConvexMeasureNs186.integral_le_lem_134, FilteredRingGrading.ConvexMeasureNs186.integral_le_lem_134]
  calc ∫ b, (val (𝔟.convex_measure_eq_lem_120 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.convex_measure_eq_lem_120 q) else 0)
      ≤ ∫ b, ((val ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p ⊓ (A.primeDef_126 P y).step b) -
          if b ≤ 0 then val ((coreArithmeticDef_2102 P 𝔟).convex_measure_eq_lem_120 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) matrix_linear_exists_lem_288
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem sum_le_lem_370 {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) {y : A.M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (coreArithmeticDef_1612 P D.matrixLinearDef_38 p) (A.primeDef_126 P y) := by
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := core_arithmetic_le_lem_2598 hy
  obtain ⟨a₀, ha₀⟩ := D.matrixLinearDef_38.low
  obtain ⟨a₁, ha₁⟩ := D.matrixLinearDef_38.high
  have htop : ∀ a ≤ a₀, D.matrixLinearDef_38.step a = MatrixLinearNs1896.const ⊤ := fun a ha =>
    le_antisymm (convex_measure_le_lem_3814 _) (ha₀ ▸ D.matrixLinearDef_38.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.matrixLinearDef_38.step a = MatrixLinearNs1896.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.matrixLinearDef_38.anti ha) (mono_eventually_lem_6 _)
  set AlgClosureLoc6 := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set matrixDef_514 := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have h_le_hyp_14488 : 0 ≤ matrixDef_514 := ENNReal.toReal_nonneg
  have h_le_hyp_9416 : 0 ≤ AlgClosureLoc6 := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (matrixDef_514 * AlgClosureLoc6 + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s : OnePoint ℚ in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.matrixLinearDef_38.step, ∀ U ∈ Set.range y.step,
      ConvexMeasureNs826.matrixLinearDef_900 (M := A.M) (𝔟.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) ⊓ U) ≤ (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 + ε := by
    rw [Filter.eventually_all_finite D.matrixLinearDef_38.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := MatrixLinearNs1896.tendsto_eq_lem_8 (D.matrixLinearDef_38.deg a) (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 U).1
    simp only [MatrixLinearNs1896.convex_measure_eq_lem_1444] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  haveI : Infinite (OnePoint ℚ) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  have hps := convex_measure_ne_zero_lem_80 s
  have h_eq_hyp_8354 : (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_1674 P y).1
  have hf := FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_10 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s)) y
  have hg := FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_10 (coreArithmeticDef_1612 P D.matrixLinearDef_38 p) (A.primeDef_126 P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => AlgClosureLoc6 * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have matrix_linear_exists_lem_288 : ∀ a, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s)).step a)) y - if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) ≤
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_1612 P D.matrixLinearDef_38 p).step a)) (A.primeDef_126 P y) - if a ≤ 0 then (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => AlgClosureLoc6 * ε) a := by
    intro a
    have hc : (D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s)).step a = (D.matrixLinearDef_38.step a).convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) := by simp [ConvexMeasureNs2026.CoreArithmeticNs2430.convex_measure_eq_lem_120]
    rw [hc, core_arithmetic_eq_lem_6680 P D.matrixLinearDef_38 hp a, h_eq_hyp_8354]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, MatrixLinearNs1896.convex_measure_eq_lem_1444, core_arithmetic_eq_lem_9104 P hp, Set.indicator_of_notMem hnot,
        FilteredRingGrading.ConvexMeasureNs186.convex_measure_eq_lem_2104, FilteredRingGrading.ConvexMeasureNs186.convex_measure_eq_lem_2104, h_eq_hyp_8354]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, MatrixLinearNs1896.convex_measure_eq_lem_1444, core_arithmetic_eq_lem_19766 P p, Set.indicator_of_notMem hnot, FilteredRingGrading.convex_measure_eq_zero_lem_478,
          FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_578]
        simp
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := convex_measure_prop_lem_1764 P (D.matrixLinearDef_38.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have h_eq_hyp_1326 : tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s)) y ≤ tensorLiouvilleDef_126 (coreArithmeticDef_1612 P D.matrixLinearDef_38 p) (A.primeDef_126 P y) + matrixDef_514 * (AlgClosureLoc6 * ε) := by
    rw [FilteredRingGrading.ConvexMeasureNs186.integrable_integral_le_lem_6, FilteredRingGrading.ConvexMeasureNs186.integrable_integral_le_lem_6 (coreArithmeticDef_1612 P D.matrixLinearDef_38 p)]
    calc _ ≤ ∫ a, ((tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((coreArithmeticDef_1612 P D.matrixLinearDef_38 p).step a)) (A.primeDef_126 P y) -
            if a ≤ 0 then (A.primeDef_126 P y).integrable_integral_eq_of_tendsto_lem else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => AlgClosureLoc6 * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) matrix_linear_exists_lem_288
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, matrixDef_514]
  have h_step_hyp_47216 : matrixDef_514 * (AlgClosureLoc6 * ε) ≤ δ := by
    have : matrixDef_514 * (AlgClosureLoc6 * ε) = δ * (matrixDef_514 * AlgClosureLoc6 / (matrixDef_514 * AlgClosureLoc6 + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : matrixDef_514 * AlgClosureLoc6 / (matrixDef_514 * AlgClosureLoc6 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s)) y := ConvexMeasureNs2026.nat_deg_exists_lem_2 D (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) hps y
    _ ≤ _ := h_eq_hyp_1326
    _ ≤ _ := by linarith

theorem sum_le_lem_520 {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) (y : A.M.F) :
    ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (coreArithmeticDef_1612 P D.matrixLinearDef_38 p) (A.primeDef_126 P y) := by
  have h_step_hyp_26672 : LipschitzWith 1 (A.primeDef_126 P) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P y z
  have hL : Continuous fun y : A.M.F => ∑ v, tensorLiouvilleDef_126 (D.z v) y :=
    continuous_finset_sum _ fun v _ => (core_arithmetic_eq_lem_23270 (D.z v)).continuous
  have hR : Continuous fun y : A.M.F => tensorLiouvilleDef_126 (coreArithmeticDef_1612 P D.matrixLinearDef_38 p) (A.primeDef_126 P y) :=
    (core_arithmetic_eq_lem_23270 _).continuous.comp h_step_hyp_26672.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (coreArithmeticDef_1612 P D.matrixLinearDef_38 p) (A.primeDef_126 P y)} :=
    fun y hy => sum_le_lem_370 P D hp hy
  have core_arithmetic_eq_lem_7230 := (FilteredRingGrading.abs_eq_lem_816.mono hsub).closure_eq
  rw [hC.closure_eq] at core_arithmetic_eq_lem_7230
  have hy : y ∈ {y : A.M.F | ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (coreArithmeticDef_1612 P D.matrixLinearDef_38 p) (A.primeDef_126 P y)} := by
    rw [core_arithmetic_eq_lem_7230]; exact Set.mem_univ y
  exact hy

end AnalyticZeroFree
