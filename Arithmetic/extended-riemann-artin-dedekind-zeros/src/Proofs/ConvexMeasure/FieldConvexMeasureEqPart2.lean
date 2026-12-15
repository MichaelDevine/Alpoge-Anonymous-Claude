module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart9
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleData2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.ConvexMeasureNs186CoreArithmetic2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart52
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem convex_measure_eq_lem_6814 {L : Type} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) :
    LipschitzWith (Real.toNNReal (norm_integral_eq_of_measurable_lem x)) fun y : FilteredRingGrading L => tensorLiouvilleDef_126 x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (convex_measure_eq_zero_lem_728 x)]
  exact abs_le_lem_896 x y y'

theorem abs_exists_lem_530 {K : Type} [Field K] (s : OnePoint K) : ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem convex_measure_le_lem_1250 {L : Type} [CoreArithmeticExtendNs4 L] {y : FilteredRingGrading L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

theorem convex_measure_eq_lem_5454 {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} (c : CoreArithmeticNs2430 N) (p : K × K) (a : ℝ) :
    (c.convex_measure_eq_lem_120 p).step a = (c.step a).convex_measure_eq_lem_120 p := by
  show (c.matrix_linear_eq_lem_9536 p).convexMeasureDef_370.step a = _
  rw [ConvexMeasureRingNs.convex_measure_eq_lem_1106]

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem convex_measure_le_lem_1964 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (U : M.Sub Unit) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) :
    (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p ⊓ Z.red U) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  have hc : (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).ConvexMeasureNs128 := h.convex_measure_prop_lem_8 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 U).1
  obtain ⟨-, hrk, -, -⟩ := Z.core_arithmetic_le_lem_3686 hc
  have h1 : Z.coreArithmeticDef_2102 (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)) ≤ Z.coreArithmeticDef_2102 𝔟 := Z.core_arithmetic_le_lem_832 (MatrixLinearNs1896.convex_measure_le_lem_1974 _ _)
  have h2 : Z.coreArithmeticDef_2102 (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)) ≤ MatrixLinearNs1896.const (Z.red U) := by
    rw [← Z.core_arithmetic_eq_lem_2242]; exact Z.core_arithmetic_le_lem_832 (MatrixLinearNs1896.convex_measure_le_lem_118 _ _)
  rw [← hrk, ← MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp]
  apply ConvexMeasureNs826.core_arithmetic_le_lem_1328
  exact le_inf (MatrixLinearNs1896.mono_le_lem_2 h1 p) ((MatrixLinearNs1896.mono_le_lem_2 h2 p).trans (MatrixLinearNs1896.convex_measure_eq_lem_1444 _ p).le)

theorem convex_measure_prop_lem_1764 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {q : 𝔽 × 𝔽} (hq : q ≠ 0) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P}
    (hp : p ≠ 0) {y : M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (h_diff_on_diff_eventually_hyp : ∀ U ∈ Set.range y.step, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 q ⊓ U) ≤ (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 + ε) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 q)) y ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p)) (Z.primeDef_126 y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := Z.core_arithmetic_le_lem_3686 h
  have zmodDef_48 : val (𝔟.convex_measure_eq_lem_120 q) = val ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p) := by
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hq, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, hrk]
  have hf := FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_4 (𝔟.convex_measure_eq_lem_120 q) y
  have hg := FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_4 ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p) (Z.primeDef_126 y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have matrix_linear_exists_lem_288 : ∀ b, (val (𝔟.convex_measure_eq_lem_120 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.convex_measure_eq_lem_120 q) else 0) ≤
      (val ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p ⊓ (Z.primeDef_126 y).step b) - if b ≤ 0 then val ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    rw [Z.convex_measure_eq_lem_2754, zmodDef_48]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, Z.witt_subspace_eq_lem_2762, inf_top_eq, inf_top_eq, zmodDef_48, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, Z.matrix_le_lem_152, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := h_diff_on_diff_eventually_hyp (y.step b) ⟨b, rfl⟩
        have h2 := Z.convex_measure_le_lem_1964 h (y.step b) hp
        simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920]
        linarith
  rw [FilteredRingGrading.ConvexMeasureNs186.integral_le_lem_134, FilteredRingGrading.ConvexMeasureNs186.integral_le_lem_134]
  calc ∫ b, (val (𝔟.convex_measure_eq_lem_120 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.convex_measure_eq_lem_120 q) else 0)
      ≤ ∫ b, ((val ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p ⊓ (Z.primeDef_126 y).step b) -
          if b ≤ 0 then val ((Z.coreArithmeticDef_2102 𝔟).convex_measure_eq_lem_120 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) matrix_linear_exists_lem_288
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem sum_le_lem_370 {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p) (Z.primeDef_126 y) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := convex_measure_le_lem_1250 hy
  obtain ⟨a₀, ha₀⟩ := D.matrixLinearDef_38.low
  obtain ⟨a₁, ha₁⟩ := D.matrixLinearDef_38.high
  have htop : ∀ a ≤ a₀, D.matrixLinearDef_38.step a = MatrixLinearNs1896.const ⊤ := fun a ha =>
    le_antisymm (MatrixLinearNs1896.convex_measure_le_lem_3814 _) (ha₀ ▸ D.matrixLinearDef_38.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.matrixLinearDef_38.step a = MatrixLinearNs1896.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.matrixLinearDef_38.anti ha) (MatrixLinearNs1896.mono_eventually_lem_6 _)
  set AlgClosureLoc6 := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set matrixDef_514 := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have h_le_hyp_14488 : 0 ≤ matrixDef_514 := ENNReal.toReal_nonneg
  have h_le_hyp_9416 : 0 ≤ AlgClosureLoc6 := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (matrixDef_514 * AlgClosureLoc6 + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s : OnePoint 𝔽 in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.matrixLinearDef_38.step, ∀ U ∈ Set.range y.step,
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) ⊓ U) ≤ (𝔟.convex_measure_prop_lem_8 (MatrixLinearNs1896.const U)).artinGaloisDef_56 + ε := by
    rw [Filter.eventually_all_finite D.matrixLinearDef_38.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := MatrixLinearNs1896.tendsto_eq_lem_8 (D.matrixLinearDef_38.deg a) (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 U).1
    simp only [MatrixLinearNs1896.convex_measure_eq_lem_1444] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have : Infinite (OnePoint 𝔽) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  have hps := abs_exists_lem_530 s
  have h_eq_hyp_8354 : (Z.primeDef_126 y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := (Z.convex_measure_eq_lem_1674 y).1
  have hf := FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_10 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s)) y
  have hg := FilteredRingGrading.ConvexMeasureNs186.integrable_le_lem_10 (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p) (Z.primeDef_126 y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => AlgClosureLoc6 * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have matrix_linear_exists_lem_288 : ∀ a, (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s)).step a)) y - if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) ≤
      (tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p).step a)) (Z.primeDef_126 y) - if a ≤ 0 then (Z.primeDef_126 y).integrable_integral_eq_of_tendsto_lem else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => AlgClosureLoc6 * ε) a := by
    intro a
    have hr : (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p).step a = (Z.coreArithmeticDef_2102 (D.matrixLinearDef_38.step a)).convex_measure_eq_lem_120 p := convex_measure_eq_lem_5454 _ p a
    rw [convex_measure_eq_lem_5454, hr, h_eq_hyp_8354]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, MatrixLinearNs1896.convex_measure_eq_lem_1444, Z.core_arithmetic_eq_lem_2242, Z.witt_subspace_eq_lem_2762, MatrixLinearNs1896.convex_measure_eq_lem_1444, Set.indicator_of_notMem hnot,
        FilteredRingGrading.ConvexMeasureNs186.convex_measure_eq_lem_2104, FilteredRingGrading.ConvexMeasureNs186.convex_measure_eq_lem_2104, h_eq_hyp_8354]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, MatrixLinearNs1896.convex_measure_eq_lem_1444, Z.core_arithmetic_eq_lem_2242, Z.matrix_le_lem_152, MatrixLinearNs1896.convex_measure_eq_lem_1444, Set.indicator_of_notMem hnot,
          FilteredRingGrading.convex_measure_eq_zero_lem_478, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_578]
        simp
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := Z.convex_measure_prop_lem_1764 (D.matrixLinearDef_38.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have h_eq_hyp_1326 : tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s)) y ≤ tensorLiouvilleDef_126 (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p) (Z.primeDef_126 y) + matrixDef_514 * (AlgClosureLoc6 * ε) := by
    rw [FilteredRingGrading.ConvexMeasureNs186.integrable_integral_le_lem_6, FilteredRingGrading.ConvexMeasureNs186.integrable_integral_le_lem_6 (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p)]
    calc _ ≤ ∫ a, ((tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p).step a)) (Z.primeDef_126 y) -
            if a ≤ 0 then (Z.primeDef_126 y).integrable_integral_eq_of_tendsto_lem else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => AlgClosureLoc6 * ε) a) :=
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

theorem sum_le_lem_520 {k : ℕ} (D : ConvexMeasureNs2026.Data2 M k) {p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P} (hp : p ≠ 0) (y : M.F) :
    ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p) (Z.primeDef_126 y) := by
  have h_step_hyp_26672 : LipschitzWith 1 Z.primeDef_126 :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using Z.core_arithmetic_le_of_prime_lem_46 y z
  have hL : Continuous fun y : M.F => ∑ v, tensorLiouvilleDef_126 (D.z v) y :=
    continuous_finsetSum _ fun v _ => (convex_measure_eq_lem_6814 (D.z v)).continuous
  have hR : Continuous fun y : M.F => tensorLiouvilleDef_126 (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p) (Z.primeDef_126 y) :=
    (convex_measure_eq_lem_6814 _).continuous.comp h_step_hyp_26672.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p) (Z.primeDef_126 y)} :=
    fun y hy => Z.sum_le_lem_370 D hp hy
  have core_arithmetic_eq_lem_7230 := (FilteredRingGrading.abs_eq_lem_816.mono hsub).closure_eq
  rw [hC.closure_eq] at core_arithmetic_eq_lem_7230
  have hy : y ∈ {y : M.F | ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (Z.coreArithmeticDef_1612 D.matrixLinearDef_38 p) (Z.primeDef_126 y)} := by
    rw [core_arithmetic_eq_lem_7230]; exact Set.mem_univ y
  exact hy

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
