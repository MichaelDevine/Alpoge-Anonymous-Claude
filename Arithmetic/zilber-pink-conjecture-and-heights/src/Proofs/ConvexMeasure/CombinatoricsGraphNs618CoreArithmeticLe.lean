module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PolynomialRingsExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Abs344
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLtPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs2138
open Cone

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private theorem core_arithmetic_le_lem_3490 (h : MeasurableStruct6 t lam e S k i₀ n om) : i₀ + 3 ≤ n := by
  have h1 := h.prop_fld_2204
  have h2 : 0 < 1 / (2 * e) := by have := h.polynomial_rings_lt_lem_40; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

private theorem convex_measure_le_lem_3342 {e al absDef_232 : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : CoreArithmeticNs2462.MatrixLinearNs104 e al absDef_232 ω n i₀) (j : ℕ) :
    0 ≤ CoreArithmeticNs2462.a' e al absDef_232 ω n j := by
  unfold CoreArithmeticNs2462.a'
  have h1 := H.prop_fld_2124 j
  have h2 := (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H j).1
  linarith

private theorem convex_measure_le_lem_154 {e al absDef_232 : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : CoreArithmeticNs2462.MatrixLinearNs104 e al absDef_232 ω n i₀) (j : ℕ) :
    0 ≤ CoreArithmeticNs2462.c' e al absDef_232 ω n j := by
  unfold CoreArithmeticNs2462.c'
  have h1 := H.prop_fld_2124 j
  have h2 := (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H j).1
  have h3 := (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H j).2.1
  linarith

private theorem convex_measure_le_lem_1002 {x : ℝ} (hx : 1 / 2 ≤ x) : x.toNNReal = (x - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ x - 1 / 2 := by linarith
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ x)]
  ring

private theorem convex_measure_eq_lem_6938 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ min A ((A + C) / 2)) :
    min A.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (min A ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ min A ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem convex_measure_eq_lem_6770 {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ max C ((A + C) / 2)) :
    max C.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (max C ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ max C ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_max, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem convex_measure_eq_lem_3922 {k t lam μ a b : ℝ} (ht : 0 < t) (val_fld_4140 : lam = k * t) (h_le_hyp_11608 : 0 < lam) :
    max (k * (2 * min (t * a - t * b) μ - (t * a - t * b)) - 2 * μ) 0 =
      lam * max (2 * min (a - b) (μ / t) - (a - b) - 2 * (μ / lam)) 0 := by
  have h1 : min (t * a - t * b) μ = t * min (a - b) (μ / t) := by
    rw [mul_min_of_nonneg _ _ ht.le]
    congr 1
    · ring
    · field_simp
  have core_arithmetic_eq_lem_17526 : k * t ≠ 0 := by rw [← val_fld_4140]; exact h_le_hyp_11608.ne'
  rw [h1, mul_max_of_nonneg _ _ h_le_hyp_11608.le, mul_zero]
  congr 1
  have core_arithmetic_exists_lem_758 : k ≠ 0 := left_ne_zero_of_mul core_arithmetic_eq_lem_17526
  have matrix_linear_exists_lem_1318 : t ≠ 0 := ht.ne'
  rw [val_fld_4140]
  field_simp

theorem convex_measure_eq_lem_5152 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    absDef_344 (polynomial_rings_mem_lem_360 t lam e om n) (absDef_26 t lam e om n) i μ = IsConvexMeasureLtPred8 t lam e om n i μ + core_arithmetic_prop_of_matrix_lem (n + 1) Set.univ i μ / 2 := by
  have H := convex_measure_prop_lem_416 h hμ
  have hn := core_arithmetic_le_lem_3490 h
  cases i with
  | zero =>
    have h1 := (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H 0 (by omega)).1
    simp only [absDef_344, polynomial_rings_mem_lem_360, IsConvexMeasureLtPred8, matrix_linear_le_lem_32, ite_eq_left hμ, ite_eq_left (Nat.zero_le n), ite_eq_left (show 0 < n by omega), core_arithmetic_prop_of_matrix_lem,
      ite_eq_left (show 0 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
    have e0 : CoreArithmeticNs2462.absDef_274 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n 0 = CoreArithmeticNs2462.a' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n 0 := rfl
    rw [e0] at h1 ⊢
    exact convex_measure_le_lem_1002 h1
  | succ m =>
    have e1 : CoreArithmeticNs2462.absDef_274 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n (m + 1) =
        min (CoreArithmeticNs2462.a' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n (m + 1))
          ((CoreArithmeticNs2462.a' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n (m + 1) + CoreArithmeticNs2462.c' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n m) / 2) :=
      rfl
    rcases lt_trichotomy (m + 1) n with hm | hm | hm
    · have h1 := (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H (m + 1) hm).1
      simp only [absDef_344, polynomial_rings_mem_lem_360, IsConvexMeasureLtPred8, absDef_26, matrix_linear_le_lem_32, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_left hm, ite_eq_left (show m < n by omega), core_arithmetic_prop_of_matrix_lem,
        ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
      rw [e1] at h1 ⊢
      exact convex_measure_eq_lem_6938 (convex_measure_le_lem_3342 H _) (convex_measure_le_lem_154 H _) h1
    · have h1 : CoreArithmeticNs2462.absDef_274 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n (m + 1) = 1 / 2 := by
        rw [hm]; exact CoreArithmeticNs2462.core_arithmetic_eq_lem_13814 H
      rw [e1] at h1
      simp only [absDef_344, polynomial_rings_mem_lem_360, IsConvexMeasureLtPred8, absDef_26, matrix_linear_le_lem_32, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_right (show ¬ m + 1 < n by omega),
        ite_eq_left (show m < n by omega), core_arithmetic_prop_of_matrix_lem, ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ,
        Pi.one_apply, Real.toNNReal_zero, zero_add]
      rw [convex_measure_eq_lem_6938 (convex_measure_le_lem_3342 H _) (convex_measure_le_lem_154 H _) h1.ge, h1]
      simp
    · simp only [absDef_344, polynomial_rings_mem_lem_360, IsConvexMeasureLtPred8, matrix_linear_le_lem_32, ite_eq_left hμ, ite_eq_right (show ¬ m + 1 ≤ n by omega),
        ite_eq_right (show ¬ m + 1 < n by omega), core_arithmetic_prop_of_matrix_lem, ite_eq_right (show ¬ m + 1 < n + 1 by omega), Real.toNNReal_zero,
        Pi.zero_apply]
      simp

theorem convex_measure_eq_lem_3614 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    primeDef_194 (polynomial_rings_mem_lem_360 t lam e om n) (absDef_26 t lam e om n) i μ = IsConvexMeasureLtPred34 t lam e om n i μ + core_arithmetic_prop_of_matrix_lem n Set.univ i μ / 2 := by
  have H := convex_measure_prop_lem_416 h hμ
  by_cases hi : i < n
  · have h1 := (CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i hi).2.1
    simp only [primeDef_194, polynomial_rings_mem_lem_360, absDef_26, IsConvexMeasureLtPred34, matrix_linear_le_lem_32, ite_eq_left hμ, ite_eq_left hi, ite_eq_left (show i + 1 ≤ n by omega), core_arithmetic_prop_of_matrix_lem,
      Set.indicator_univ, Pi.one_apply]
    have e1 : CoreArithmeticNs2462.IsConvexMeasureEqPred134 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i =
        max (CoreArithmeticNs2462.c' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i)
          ((CoreArithmeticNs2462.a' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n (i + 1) + CoreArithmeticNs2462.c' e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n i) / 2) :=
      rfl
    rw [e1] at h1 ⊢
    exact convex_measure_eq_lem_6770 (convex_measure_le_lem_3342 H _) (convex_measure_le_lem_154 H _) h1
  · simp only [primeDef_194, polynomial_rings_mem_lem_360, absDef_26, IsConvexMeasureLtPred34, matrix_linear_le_lem_32, ite_eq_left hμ, ite_eq_right hi, ite_eq_right (show ¬ i + 1 ≤ n by omega), core_arithmetic_prop_of_matrix_lem,
      Real.toNNReal_zero, Pi.zero_apply]
    simp

private theorem convex_measure_eq_lem_6612 {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - CoreArithmeticNs2462.mvpolyPolyDef_720 e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold CoreArithmeticNs2462.mvpolyPolyDef_720
  congr 1
  ring

theorem convex_measure_eq_lem_424 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    IsConvexMeasureLtPred8 t lam e om n i μ - e.toNNReal = convexMeasureDef_882 t lam e om n i μ ∧
      IsConvexMeasureLtPred34 t lam e om n i μ - e.toNNReal = convexMeasureDef_290 t lam e om n i μ := by
  by_cases hμ : 0 < μ
  · have H := convex_measure_prop_lem_416 h hμ
    by_cases hi : i < n
    · have hp := CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 H i hi
      have h1 := CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i hi
      simp only [IsConvexMeasureLtPred8, IsConvexMeasureLtPred34, convexMeasureDef_882, convexMeasureDef_290, matrix_linear_le_lem_32, ite_eq_left hμ, ite_eq_left hi]
      exact ⟨convex_measure_eq_lem_6612 h.polynomial_rings_lt_lem_40.le h1.1 hp.1, convex_measure_eq_lem_6612 h.polynomial_rings_lt_lem_40.le h1.2.1 hp.2⟩
    · have hs := convex_measure_prop_lem_1036 h
      rw [congrFun (hs.2.2.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.2.2.2.2.2 i (not_lt.1 hi)) μ]
      simp [IsConvexMeasureLtPred8, IsConvexMeasureLtPred34, matrix_linear_le_lem_32, hμ, hi]
  · simp [IsConvexMeasureLtPred8, IsConvexMeasureLtPred34, convexMeasureDef_882, convexMeasureDef_290, matrix_linear_le_lem_32, hμ]

theorem abs_lt_lem_508 (h : MeasurableStruct6 t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (convexMeasureDef_518 t lam e om n i μ ≤ pS t lam e om n i μ ∧ pS t lam e om n (i + 1) μ ≤ convexMeasureDef_518 t lam e om n i μ) ∧
    (convexMeasureDef_290 t lam e om n i μ ≤ convexMeasureDef_882 t lam e om n i μ ∧ convexMeasureDef_882 t lam e om n (i + 1) μ ≤ convexMeasureDef_290 t lam e om n i μ) ∧
    (IsConvexMeasureLtPred34 t lam e om n i μ ≤ IsConvexMeasureLtPred8 t lam e om n i μ ∧ IsConvexMeasureLtPred8 t lam e om n (i + 1) μ ≤ IsConvexMeasureLtPred34 t lam e om n i μ) ∧
    (AnalyticZeroFree.convexMeasureDef_146 e om i μ ≤ AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t lam) e om i μ ∧
      AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t lam) e om (i + 1) μ ≤ AnalyticZeroFree.convexMeasureDef_146 e om i μ) := by
  have H := convex_measure_prop_lem_416 h hμ
  have hu : IsConvexMeasureLtPred34 t lam e om n i μ ≤ IsConvexMeasureLtPred8 t lam e om n i μ ∧
      IsConvexMeasureLtPred8 t lam e om n (i + 1) μ ≤ IsConvexMeasureLtPred34 t lam e om n i μ := by
    have hs := convex_measure_prop_lem_820 h
    by_cases hi : i < n
    · have h1 := CoreArithmeticNs2462.core_arithmetic_le_lem_4976 H i hi
      have c0 := (convex_measure_lt_lem_294 h hμ i).2.2.1 hi
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, c0.2.2.1, c0.2.2.2.1]
        linarith [h1.2.2.1]
      · by_cases hi1 : i + 1 < n
        · have c1 := (convex_measure_lt_lem_294 h hμ (i + 1)).2.2.1 hi1
          rw [← NNReal.coe_le_coe, c1.2.2.1, c0.2.2.2.1]
          linarith [h1.2.2.2]
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          exact zero_le
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      exact ⟨le_rfl, le_rfl⟩
  have hx := convex_measure_eq_lem_424 h i μ
  have hx1 := convex_measure_eq_lem_424 h (i + 1) μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := convex_measure_lt_lem_294 h hμ i
    have c1 := convex_measure_lt_lem_294 h hμ (i + 1)
    have hq := CoreArithmeticNs2462.core_arithmetic_le_lem_2670 H i
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2.1]
      exact hq.2.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2.1]
      exact hq.2.2.2
  · rw [← hx.1, ← hx.2, ← hx1.1]
    exact ⟨tsub_le_tsub_right hu.1 _, tsub_le_tsub_right hu.2 _⟩
  · have hb := CoreArithmeticNs2462.core_arithmetic_le_lem_1596 H i
    have c0 := convex_measure_eq_lem_2414 t lam e om i μ
    have c1 := convex_measure_eq_lem_2414 t lam e om (i + 1) μ
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2]
      exact hb.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2]
      exact hb.2

theorem convex_measure_eq_of_prime_card_lem {p : ℕ} [Fact p.Prime] (hw : IsConvexMeasureIffPred8) (h : MeasurableStruct6 t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) :
    sumZmodZmodDef_20 N (fun _ i μ => t.toNNReal * convexMeasureDef_882 t lam e om n i μ - t.toNNReal * convexMeasureDef_290 t lam e om n i μ) m μ =
      ConvexMeasureNs444.primeDef_172 t lam e om n m μ := by
  have hμ0 : 0 < μ := by
    rw [hw.1 p] at hμ
    exact lt_trans one_pos hμ.1
  have H := convex_measure_prop_lem_416 h hμ0
  have hc := convex_measure_lt_lem_294 h hμ0 m
  have hx := (hc.2.2.1 hm).1
  have hy := (hc.2.2.1 hm).2.1
  have hb := convex_measure_eq_lem_2414 t lam e om m μ
  have hI := abs_lt_lem_508 h m hμ0
  have ht := h.convex_measure_le_lem_750
  have val_fld_4140 : 0 < lam := by
    rw [h.log_abs_sum_mem_lem_4]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
    positivity
  have matrix_linear_ne_zero_lem_686 : polynomial_rings_exists_lem_10 t μ = min 1 (μ / t) := by simp [polynomial_rings_exists_lem_10, coreArithmeticDef_1354, max_eq_left hμ0.le]
  have hph : absDef_232 lam μ = μ / lam := by simp [absDef_232, coreArithmeticDef_1146, max_eq_left hμ0.le]
  have val_fld_2332 := CoreArithmeticNs2462.core_arithmetic_eq_lem_21670 H m hm (div_nonneg hμ0.le ht.le) matrix_linear_ne_zero_lem_686.symm
  unfold CoreArithmeticNs2462.d at val_fld_2332
  have hD : ((t.toNNReal * convexMeasureDef_882 t lam e om n m μ - t.toNNReal * convexMeasureDef_290 t lam e om n m μ : ℝ≥0) : ℝ) =
      t * CoreArithmeticNs2462.coreArithmeticDef_942 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n m - t * CoreArithmeticNs2462.coreArithmeticDef_2510 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n m := by
    rw [NNReal.coe_sub (by gcongr; exact hI.2.1.1), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
      hx, hy]
  have hR : ((pS t lam e om n m μ - convexMeasureDef_518 t lam e om n m μ + AnalyticZeroFree.convexMeasureDef_308 (coreArithmeticDef_1862 t lam) e om m μ -
      AnalyticZeroFree.convexMeasureDef_146 e om m μ : ℝ≥0) : ℝ) = CoreArithmeticNs2462.tau_2 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) m +
        CoreArithmeticNs2462.mvpoly_poly_eq_lem_126 e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) m - CoreArithmeticNs2462.coreArithmeticDef_1234 e (coeff_eq_lem_8 om μ) m := by
    rw [NNReal.coe_sub (le_trans hI.2.2.2.1 le_add_self), NNReal.coe_add, NNReal.coe_sub hI.1.1, hc.1, hc.2.1,
      hb.1, hb.2]
    unfold CoreArithmeticNs2462.p
    ring
  apply NNReal.eq
  simp only [sumZmodZmodDef_20, ConvexMeasureNs444.primeDef_172, ConvexMeasureNs444.convexMeasureDef_174, ConvexMeasureNs444.convexMeasureDef_218, ConvexMeasureNs444.convexMeasureDef_338]
  rw [Finset.sum_const, hN, nsmul_eq_mul, Real.coe_toNNReal', NNReal.coe_mul, Real.coe_toNNReal _ val_fld_4140.le, hR, hD,
    convex_measure_eq_lem_3922 ht h.log_abs_sum_mem_lem_4 val_fld_4140, ← hph, val_fld_2332]

end AnalyticZeroFree.ConvexMeasureNs2138
