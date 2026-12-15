module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
public import Proofs.CoreArithmetic.CoreArithmeticNs2462MvpolyPoly720
public import Proofs.CoreArithmetic.CoreArithmeticNs2462AbsLe1624
public import Proofs.CoreArithmetic.CoreArithmeticNs2462CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs228
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PointCoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq102

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs2138
open CoreArithmeticNs2462 AnalyticZeroFree.CoreArithmeticPointNs

def polynomial_rings_exists_lem_10 (t μ : ℝ) : ℝ := coreArithmeticDef_1354 t μ

def absDef_232 (lam μ : ℝ) : ℝ := coreArithmeticDef_1146 lam μ

def coeff_eq_lem_8 (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def matrix_linear_le_lem_32 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  matrix_linear_le_lem_32 (fun e al absDef_232 ω => CoreArithmeticNs2462.p e al absDef_232 ω n) t lam e om

def convexMeasureDef_518 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  matrix_linear_le_lem_32 (fun e al absDef_232 ω => CoreArithmeticNs2462.q e al absDef_232 ω n) t lam e om

def convexMeasureDef_882 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  matrix_linear_le_lem_32 (fun e al absDef_232 ω => CoreArithmeticNs2462.coreArithmeticDef_942 e al absDef_232 ω n) t lam e om

def convexMeasureDef_290 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  matrix_linear_le_lem_32 (fun e al absDef_232 ω => CoreArithmeticNs2462.coreArithmeticDef_2510 e al absDef_232 ω n) t lam e om

def IsConvexMeasureLtPred8 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  matrix_linear_le_lem_32 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.absDef_274 e al absDef_232 ω n i - 1 / 2 else 0) t lam e om

def IsConvexMeasureLtPred34 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  matrix_linear_le_lem_32 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.IsConvexMeasureEqPred134 e al absDef_232 ω n i - 1 / 2 else 0) t lam e om

def polynomial_rings_mem_lem_360 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  matrix_linear_le_lem_32 (fun e al absDef_232 ω i => if i ≤ n then CoreArithmeticNs2462.a' e al absDef_232 ω n i else 0) t lam e om

def absDef_26 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  matrix_linear_le_lem_32 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.c' e al absDef_232 ω n i else 0) t lam e om

structure MeasurableStruct6 (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  convex_measure_le_lem_750 : 0 < t
  k_pos : 1 ≤ k
  log_abs_sum_mem_lem_4 : lam = k * t
  polynomial_rings_lt_lem_40 : 0 < e
  tot_deg_le_lem_36 : e ≤ 1 / 4
  prop_fld_2204 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  convex_measure_eq_lem_2594 : ConvexMeasureNs1910 i₀ om
  matrix_linear_le_lem_2158 : ∀ i μ, (om i μ : ℝ) ≤ S
  prop_fld_1300 : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (coreArithmeticDef_1862 t lam μ) 0

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma measurable_eq_lem_220 (h : MeasurableStruct6 t lam e S k i₀ n om) :
    (Measurable fun μ => polynomial_rings_exists_lem_10 t μ) ∧ (Measurable fun μ => absDef_232 lam μ) ∧
      ∀ i, Measurable fun μ => coeff_eq_lem_8 om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.convex_measure_eq_lem_2594.1 i).coe_nnreal_real⟩

private lemma convex_measure_prop_of_measurable_lem_74 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (N : ℕ)
    (B : ℝ) (hm : ∀ i, Measurable fun μ => f e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i)
    (hB : ∀ i μ, 0 < μ → f e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i ≤ B)
    (hmono : ∀ i μ, 0 < μ → f e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) (i + 1) ≤
      max (f e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i) 0)
    (hz : ∀ i μ, 0 < μ → N ≤ i → f e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i ≤ 0) :
    ConvexMeasureNs1910 N (matrix_linear_le_lem_32 f t lam e om) := by
  refine ⟨fun i => ?_, ⟨B.toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm i).real_toNNReal
      measurable_const
  · unfold matrix_linear_le_lem_32
    split_ifs with hμ
    · exact Real.toNNReal_le_toNNReal (hB i μ hμ)
    · exact bot_le
  · unfold matrix_linear_le_lem_32
    split_ifs with hμ
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal']
      exact max_le (hmono i μ hμ) (le_max_right _ _)
    · exact le_rfl
  · funext μ
    simp only [matrix_linear_le_lem_32, Pi.zero_apply]
    split_ifs with hμ
    · exact Real.toNNReal_of_nonpos (hz i μ hμ hi)
    · rfl

private lemma convex_measure_eq_lem_2394 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) {μ : ℝ}
    (hμ : 0 < μ) : (matrix_linear_le_lem_32 f t lam e om i μ : ℝ) = max (f e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i) 0 := by
  simp only [matrix_linear_le_lem_32, if_pos hμ, Real.coe_toNNReal']

private lemma abs_ne_zero_lem_330 (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ B : ℝ)
    (hB0 : 0 ≤ B) (hB : 0 < μ → f e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i ≤ B) :
    (matrix_linear_le_lem_32 f t lam e om i μ : ℝ) ≤ B := by
  unfold matrix_linear_le_lem_32
  split_ifs with hμ
  · rw [Real.coe_toNNReal']
    exact max_le (hB hμ) hB0
  · simpa using hB0

private lemma tendsto_eventually_lem_46 (h : MeasurableStruct6 t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.convex_measure_le_lem_750
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.log_abs_sum_mem_lem_4]
  nlinarith

private lemma convex_measure_le_lem_2106 (h : MeasurableStruct6 t lam e S k i₀ n om) (μ : ℝ) : coreArithmeticDef_1862 t lam μ ≤ 1 := by
  have h1 : coreArithmeticDef_1354 t μ ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ coreArithmeticDef_1146 lam μ := div_nonneg (le_max_right _ _) (tendsto_eventually_lem_46 h).le
  unfold coreArithmeticDef_1862
  linarith

theorem convex_measure_prop_lem_416 (h : MeasurableStruct6 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    CoreArithmeticNs2462.MatrixLinearNs104 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i₀ := by
  have ht := h.convex_measure_le_lem_750
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have val_fld_4140 : 0 < lam := by rw [h.log_abs_sum_mem_lem_4]; nlinarith
  refine ⟨h.polynomial_rings_lt_lem_40, h.tot_deg_le_lem_36, ?_, min_le_left _ _, ?_, fun i => (om i μ).2, ?_, fun i hi => ?_,
    fun i => h.prop_fld_1300 i μ, h.prop_fld_2204⟩
  · exact le_min zero_le_one (div_nonneg (le_max_right _ _) ht.le)
  · exact div_pos (lt_max_of_lt_left hμ) val_fld_4140
  · exact antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.convex_measure_eq_lem_2594.2.2.1 i μ)
  · simp [coeff_eq_lem_8, h.convex_measure_eq_lem_2594.2.2.2 i hi]

theorem convex_measure_lt_lem_294 (h : MeasurableStruct6 t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = CoreArithmeticNs2462.p e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i ∧
    (convexMeasureDef_518 t lam e om n i μ : ℝ) = CoreArithmeticNs2462.q e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i ∧
    (i < n → (convexMeasureDef_882 t lam e om n i μ : ℝ) = CoreArithmeticNs2462.coreArithmeticDef_942 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i ∧
      (convexMeasureDef_290 t lam e om n i μ : ℝ) = CoreArithmeticNs2462.coreArithmeticDef_2510 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i ∧
      (IsConvexMeasureLtPred8 t lam e om n i μ : ℝ) = CoreArithmeticNs2462.absDef_274 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i - 1 / 2 ∧
      (IsConvexMeasureLtPred34 t lam e om n i μ : ℝ) = CoreArithmeticNs2462.IsConvexMeasureEqPred134 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i - 1 / 2 ∧
      (absDef_26 t lam e om n i μ : ℝ) = CoreArithmeticNs2462.c' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i) ∧
    (i ≤ n → (polynomial_rings_mem_lem_360 t lam e om n i μ : ℝ) = CoreArithmeticNs2462.a' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i) := by
  have H := convex_measure_prop_lem_416 h hμ
  obtain ⟨polynomial_rings_eq_lem_1442, hqp, -, -⟩ := CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H i
  have hw := H.prop_fld_2124 i
  simp only [pS, convexMeasureDef_518, convexMeasureDef_882, convexMeasureDef_290, IsConvexMeasureLtPred8, IsConvexMeasureLtPred34, absDef_26, polynomial_rings_mem_lem_360, convex_measure_eq_lem_2394 _ _ _ _ _ _ hμ]
  refine ⟨max_eq_left (by linarith), max_eq_left polynomial_rings_eq_lem_1442, fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hX, hY, -, -⟩ := CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i hi
    obtain ⟨h_step_hyp_58126, h_step_hyp_23250⟩ := CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 H i hi
    simp only [if_pos hi]
    refine ⟨max_eq_left ?_, max_eq_left ?_, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left ?_⟩
    · rw [← h_step_hyp_58126]
      exact le_max_right _ _
    · rw [← h_step_hyp_23250]
      exact le_max_right _ _
    · unfold CoreArithmeticNs2462.c'
      linarith
  · simp only [if_pos hi]
    refine max_eq_left ?_
    unfold CoreArithmeticNs2462.a'
    linarith

theorem convex_measure_prop_lem_1036 (h : MeasurableStruct6 t lam e S k i₀ n om) :
    ConvexMeasureNs1910 n (pS t lam e om n) ∧ ConvexMeasureNs1910 n (convexMeasureDef_518 t lam e om n) ∧ ConvexMeasureNs1910 n (convexMeasureDef_882 t lam e om n) ∧
      ConvexMeasureNs1910 n (convexMeasureDef_290 t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurable_eq_lem_220 h
  have hS : ∀ μ i, coeff_eq_lem_8 om μ i ≤ S := fun μ i => h.matrix_linear_le_lem_2158 i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine convex_measure_prop_of_measurable_lem_74 (fun e al absDef_232 ω => CoreArithmeticNs2462.p e al absDef_232 ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_eq_lem_238 hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (core_arithmetic_le_lem_1284 (convex_measure_prop_lem_416 h hμ) i))
      (fun i μ hμ hi => (core_arithmetic_eq_zero_lem_104 (convex_measure_prop_lem_416 h hμ) hi).le)
    exact (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 (convex_measure_prop_lem_416 h hμ) i).2.2.1.trans (core_arithmetic_le_lem_4336 (convex_measure_prop_lem_416 h hμ) (hS μ))
  · refine convex_measure_prop_of_measurable_lem_74 (fun e al absDef_232 ω => CoreArithmeticNs2462.q e al absDef_232 ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_eq_lem_142 hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (core_arithmetic_le_lem_4908 (convex_measure_prop_lem_416 h hμ) i))
      (fun i μ hμ hi => (core_arithmetic_eq_zero_lem_608 (convex_measure_prop_lem_416 h hμ) hi).le)
    exact ((CoreArithmeticNs2462.core_arithmetic_le_lem_2670 (convex_measure_prop_lem_416 h hμ) i).2.1.trans (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 (convex_measure_prop_lem_416 h hμ) i).2.2.1).trans
      (core_arithmetic_le_lem_4336 (convex_measure_prop_lem_416 h hμ) (hS μ))
  · exact convex_measure_prop_of_measurable_lem_74 (fun e al absDef_232 ω => CoreArithmeticNs2462.coreArithmeticDef_942 e al absDef_232 ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_eq_lem_158 hA hP hW i) (fun i μ hμ => core_arithmetic_le_lem_3002 (convex_measure_prop_lem_416 h hμ) (hS μ) i)
      (fun i μ hμ => core_arithmetic_le_lem_5340 (convex_measure_prop_lem_416 h hμ) i) (fun i μ hμ hi => (core_arithmetic_eq_zero_lem_440 (convex_measure_prop_lem_416 h hμ) hi).le)
  · exact convex_measure_prop_of_measurable_lem_74 (fun e al absDef_232 ω => CoreArithmeticNs2462.coreArithmeticDef_2510 e al absDef_232 ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_eq_lem_14 hA hP hW i) (fun i μ hμ => core_arithmetic_le_lem_5080 (convex_measure_prop_lem_416 h hμ) (hS μ) i)
      (fun i μ hμ => core_arithmetic_le_lem_4152 (convex_measure_prop_lem_416 h hμ) i) (fun i μ hμ hi => (core_arithmetic_eq_zero_lem_192 (convex_measure_prop_lem_416 h hμ) hi).le)

theorem convex_measure_prop_lem_820 (h : MeasurableStruct6 t lam e S k i₀ n om) :
    ConvexMeasureNs1910 n (IsConvexMeasureLtPred8 t lam e om n) ∧ ConvexMeasureNs1910 n (IsConvexMeasureLtPred34 t lam e om n) ∧ ConvexMeasureNs1910 n (absDef_26 t lam e om n) ∧
      ConvexMeasureNs1910 (n + 1) (polynomial_rings_mem_lem_360 t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurable_eq_lem_220 h
  have hS : ∀ μ i, coeff_eq_lem_8 om μ i ≤ S := fun μ i => h.matrix_linear_le_lem_2158 i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine convex_measure_prop_of_measurable_lem_74 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.absDef_274 e al absDef_232 ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_eq_lem_212 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => core_arithmetic_le_lem_6200 (convex_measure_prop_lem_416 h hμ) (hS μ) i) (fun i μ hμ => core_arithmetic_le_lem_3446 (convex_measure_prop_lem_416 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine convex_measure_prop_of_measurable_lem_74 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.IsConvexMeasureEqPred134 e al absDef_232 ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_eq_lem_216 hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => core_arithmetic_le_lem_2754 (convex_measure_prop_lem_416 h hμ) (hS μ) i) (fun i μ hμ => core_arithmetic_le_lem_3136 (convex_measure_prop_lem_416 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine convex_measure_prop_of_measurable_lem_74 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.c' e al absDef_232 ω n i else 0) t lam e om n
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_eq_lem_34 hA hP hW i) measurable_const)
      (fun i μ hμ => core_arithmetic_le_lem_1066 (convex_measure_prop_lem_416 h hμ) (hS μ) i) (fun i μ hμ => mvpoly_poly_supp_exists_lem_12 (convex_measure_prop_lem_416 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine convex_measure_prop_of_measurable_lem_74 (fun e al absDef_232 ω i => if i ≤ n then CoreArithmeticNs2462.a' e al absDef_232 ω n i else 0) t lam e om (n + 1)
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_eq_lem_134 hA hP hW i) measurable_const)
      (fun i μ hμ => artin_galois_le_lem_954 (convex_measure_prop_lem_416 h hμ) (hS μ) i) (fun i μ hμ => core_arithmetic_le_lem_3888 (convex_measure_prop_lem_416 h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i ≤ n by omega), le_refl]

theorem convex_measure_prop_lem_68 (h : MeasurableStruct6 t lam e S k i₀ n om) :
    ConvexMeasureNs1910 n (AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t lam) e om) ∧ ConvexMeasureNs1910 n (AnalyticZeroFree.convexMeasureDef_146 e om) := by
  obtain ⟨hA, hP, hW⟩ := measurable_eq_lem_220 h
  have he := h.polynomial_rings_lt_lem_40
  have hn : i₀ + 3 ≤ n := core_arithmetic_le_lem_3740 (convex_measure_prop_lem_416 h one_pos)
  have hanti : ∀ μ, Antitone (coeff_eq_lem_8 om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.convex_measure_eq_lem_2594.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → coeff_eq_lem_8 om μ i = 0 := fun μ i hi => by simp [coeff_eq_lem_8, h.convex_measure_eq_lem_2594.2.2.2 i hi]
  have hS : ∀ μ i, coeff_eq_lem_8 om μ i ≤ S := fun μ i => h.matrix_linear_le_lem_2158 i μ
  refine ⟨⟨fun i => (measurable_eq_lem_52 hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (core_arithmetic_le_lem_2502 _ (convex_measure_le_lem_2106 h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (core_arithmetic_le_lem_3876 _ (hanti μ) i)
  · funext μ
    simp only [AnalyticZeroFree.convexMeasureDef_308, Pi.zero_apply]
    rw [core_arithmetic_eq_zero_lem_94 (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · unfold AnalyticZeroFree.convexMeasureDef_146 CoreArithmeticNs3406.convexMeasureDef_146
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (core_arithmetic_le_lem_4398 he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (core_arithmetic_le_lem_1878 (hanti μ) i)
  · funext μ
    simp only [AnalyticZeroFree.convexMeasureDef_146, Pi.zero_apply]
    rw [core_arithmetic_eq_zero_lem_982 (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem convex_measure_eq_lem_2414 (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t lam) e om i μ : ℝ) = CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i ∧
      (AnalyticZeroFree.convexMeasureDef_146 e om i μ : ℝ) = CoreArithmeticNs2462.coreArithmeticDef_1234 e (coeff_eq_lem_8 om μ) i := by
  exact ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

theorem computable_le_lem_8 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (convexMeasureDef_518 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (convexMeasureDef_882 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (convexMeasureDef_290 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (IsConvexMeasureLtPred8 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (IsConvexMeasureLtPred34 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (polynomial_rings_mem_lem_360 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (absDef_26 t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (AnalyticZeroFree.convexMeasureDef_146 e om i μ : ℝ) ≤ S + n + 2 := by
  have hS : ∀ i, coeff_eq_lem_8 om μ i ≤ S := fun i => h.matrix_linear_le_lem_2158 i μ
  have hw0 : 0 ≤ coeff_eq_lem_8 om μ 0 := (om 0 μ).2
  have hS0 : 0 ≤ S := hw0.trans (hS 0)
  have hB0 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_nat_deg_eq_hyp_30 : ∀ x : ℝ, x ≤ S + 1 + n → x ≤ S + n + 2 := fun x hx => by linarith
  refine ⟨abs_ne_zero_lem_330 (fun e al absDef_232 ω => CoreArithmeticNs2462.p e al absDef_232 ω n) t lam e om i μ _ hB0 fun hμ => h_nat_deg_eq_hyp_30 _
      ((CoreArithmeticNs2462.core_arithmetic_le_lem_2670 (convex_measure_prop_lem_416 h hμ) i).2.2.1.trans (core_arithmetic_le_lem_4336 (convex_measure_prop_lem_416 h hμ) hS)),
    abs_ne_zero_lem_330 (fun e al absDef_232 ω => CoreArithmeticNs2462.q e al absDef_232 ω n) t lam e om i μ _ hB0 fun hμ => h_nat_deg_eq_hyp_30 _
      (((CoreArithmeticNs2462.core_arithmetic_le_lem_2670 (convex_measure_prop_lem_416 h hμ) i).2.1.trans (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 (convex_measure_prop_lem_416 h hμ) i).2.2.1).trans
        (core_arithmetic_le_lem_4336 (convex_measure_prop_lem_416 h hμ) hS)),
    abs_ne_zero_lem_330 (fun e al absDef_232 ω => CoreArithmeticNs2462.coreArithmeticDef_942 e al absDef_232 ω n) t lam e om i μ _ hB0 fun hμ => h_nat_deg_eq_hyp_30 _
      (core_arithmetic_le_lem_3002 (convex_measure_prop_lem_416 h hμ) hS i),
    abs_ne_zero_lem_330 (fun e al absDef_232 ω => CoreArithmeticNs2462.coreArithmeticDef_2510 e al absDef_232 ω n) t lam e om i μ _ hB0 fun hμ => h_nat_deg_eq_hyp_30 _
      (core_arithmetic_le_lem_5080 (convex_measure_prop_lem_416 h hμ) hS i),
    abs_ne_zero_lem_330 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.absDef_274 e al absDef_232 ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => h_nat_deg_eq_hyp_30 _ (core_arithmetic_le_lem_6200 (convex_measure_prop_lem_416 h hμ) hS i),
    abs_ne_zero_lem_330 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.IsConvexMeasureEqPred134 e al absDef_232 ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => h_nat_deg_eq_hyp_30 _ (core_arithmetic_le_lem_2754 (convex_measure_prop_lem_416 h hμ) hS i),
    abs_ne_zero_lem_330 (fun e al absDef_232 ω i => if i ≤ n then CoreArithmeticNs2462.a' e al absDef_232 ω n i else 0) t lam e om i μ _ hB0
      fun hμ => h_nat_deg_eq_hyp_30 _ (artin_galois_le_lem_954 (convex_measure_prop_lem_416 h hμ) hS i),
    abs_ne_zero_lem_330 (fun e al absDef_232 ω i => if i < n then CoreArithmeticNs2462.c' e al absDef_232 ω n i else 0) t lam e om i μ _ hB0
      fun hμ => h_nat_deg_eq_hyp_30 _ (core_arithmetic_le_lem_1066 (convex_measure_prop_lem_416 h hμ) hS i), ?_, ?_⟩
  · rw [(convex_measure_eq_lem_2414 t lam e om i μ).1]
    have h1 : CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) i ≤ S + 1 :=
      core_arithmetic_le_lem_2502 _ (convex_measure_le_lem_2106 h μ) h.polynomial_rings_lt_lem_40 hS hw0 i
    linarith
  · rw [(convex_measure_eq_lem_2414 t lam e om i μ).2]
    have h1 : CoreArithmeticNs2462.coreArithmeticDef_1234 e (coeff_eq_lem_8 om μ) i ≤ S + 1 := core_arithmetic_le_lem_4398 h.polynomial_rings_lt_lem_40 hS hw0 i
    linarith

end AnalyticZeroFree.ConvexMeasureNs2138
