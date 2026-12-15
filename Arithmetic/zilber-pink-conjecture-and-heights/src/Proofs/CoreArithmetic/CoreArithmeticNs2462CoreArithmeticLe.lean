module
public import Proofs.CoreArithmetic.CoreArithmeticNs2462AbsLe1624
import Proofs.CoreArithmetic.CoreArithmeticNs2462CoreArithmeticEq

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs2462

open scoped BigOperators

variable {e al absDef_232 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem core_arithmetic_le_lem_4976 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) (hi : i < n) :
    1 / 2 ≤ absDef_274 e al absDef_232 ω n i ∧ 1 / 2 ≤ IsConvexMeasureEqPred134 e al absDef_232 ω n i ∧ IsConvexMeasureEqPred134 e al absDef_232 ω n i ≤ absDef_274 e al absDef_232 ω n i ∧
      absDef_274 e al absDef_232 ω n (i + 1) ≤ IsConvexMeasureEqPred134 e al absDef_232 ω n i := by
  have hY : IsConvexMeasureEqPred134 e al absDef_232 ω n i = integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i := CoreArithmeticNs3624.core_arithmetic_eq_lem_15614 h i
  have hXY : IsConvexMeasureEqPred134 e al absDef_232 ω n i ≤ absDef_274 e al absDef_232 ω n i := by
    rw [hY]
    cases i with
    | zero =>
      simp only [absDef_274]
      exact CoreArithmeticNs3624.core_arithmetic_le_lem_5258 h
    | succ j =>
      rw [CoreArithmeticNs3624.core_arithmetic_le_lem_5958 h j]
      exact CoreArithmeticNs3624.core_arithmetic_le_lem_1996 h j
  have hm := CoreArithmeticNs3624.core_arithmetic_le_lem_2938 h i
  refine ⟨by linarith, by rw [hY]; exact hm, hXY, (CoreArithmeticNs3624.core_arithmetic_le_lem_5958 h i).le.trans hY.ge⟩

theorem core_arithmetic_eq_lem_13814 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) : absDef_274 e al absDef_232 ω n n = 1 / 2 := by
  have hn := h.prop_fld_2204
  have he := h.polynomial_rings_lt_lem_40
  have hn3 : i₀ + 3 ≤ n := by
    have : (0 : ℝ) < 1 / (2 * e) := by positivity
    exact_mod_cast (show ((i₀ + 3 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTm : T e al absDef_232 ω m = 0 := (core_arithmetic_eq_zero_lem_694 h).2 m (by omega)
  have h_step_hyp_33590 : T e al absDef_232 ω (m + 1) = 0 := (core_arithmetic_eq_zero_lem_694 h).2 (m + 1) (by omega)
  rw [CoreArithmeticNs3624.core_arithmetic_le_lem_5958 h m, CoreArithmeticNs3624.integral_eq_lem_234 h m, hTm, h_step_hyp_33590, CoreArithmeticNs3624.core_arithmetic_eq_zero_lem_556 h h_step_hyp_33590, h.core_arithmetic_eq_zero_lem_84 m (by omega),
    h.core_arithmetic_eq_zero_lem_84 (m + 1) (by omega)]
  norm_num

theorem core_arithmetic_eq_lem_16362 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) (hi : i < n) :
    max (absDef_274 e al absDef_232 ω n i - mvpolyPolyDef_720 e) 0 = coreArithmeticDef_942 e al absDef_232 ω n i ∧ max (IsConvexMeasureEqPred134 e al absDef_232 ω n i - mvpolyPolyDef_720 e) 0 = coreArithmeticDef_2510 e al absDef_232 ω n i := by
  refine ⟨?_, by rw [CoreArithmeticNs3624.core_arithmetic_eq_lem_15614 h i]; exact CoreArithmeticNs3624.core_arithmetic_eq_lem_15042 h i⟩
  cases i with
  | zero =>
    simp only [absDef_274]
    exact CoreArithmeticNs3624.core_arithmetic_eq_lem_3578 h
  | succ j => rw [CoreArithmeticNs3624.core_arithmetic_le_lem_5958 h j, CoreArithmeticNs3624.core_arithmetic_eq_lem_15042 h j, CoreArithmeticNs3624.core_arithmetic_le_lem_5340 h j]

theorem artin_galois_mem_lem_792 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al absDef_232 ω n i ∧ d e al absDef_232 ω n i ≤ 1 := by
  rw [CoreArithmeticNs3624.core_arithmetic_eq_lem_132]
  have hk := CoreArithmeticNs3624.core_arithmetic_le_lem_1570 h i
  have hT := CoreArithmeticNs3624.polynomial_rings_le_lem_1844 h i
  have hb := (core_arithmetic_le_lem_1596 h i).1
  have hs := (core_arithmetic_le_lem_316 h i).1
  unfold tau_2
  constructor <;> linarith

theorem core_arithmetic_eq_lem_21670 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) (hi : i < n) {r : ℝ} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al absDef_232 ω n i) r - d e al absDef_232 ω n i - 2 * absDef_232) 0 =
      tau_2 e al absDef_232 ω i + mvpoly_poly_eq_lem_126 e al absDef_232 ω i - coreArithmeticDef_1234 e ω i := by
  have hd := artin_galois_mem_lem_792 h i hi
  have artin_galois_exists_of_submodule_matrix_lem : min (d e al absDef_232 ω n i) r = min (d e al absDef_232 ω n i) al := by
    rcases le_total r 1 with h1 | h1
    · congr 1
      rw [← hra, min_eq_right h1]
    · have matrix_linear_ne_zero_lem_686 : al = 1 := by rw [← hra, min_eq_left h1]
      rw [min_eq_left (hd.2.trans  h1)]
      exact (min_eq_left (hd.2.trans matrix_linear_ne_zero_lem_686.ge)).symm
  rw [artin_galois_exists_of_submodule_matrix_lem, (CoreArithmeticNs3624.artin_galois_eq_lem_5124 h i hd.2).1]
  ring

theorem core_arithmetic_le_lem_318 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < tau_2 e al absDef_232 ω i) :
    ackermannBound e al absDef_232 ω i = absDef_232 ∧ d e al absDef_232 ω n i ≤ al :=
  (CoreArithmeticNs3624.artin_galois_eq_lem_5124 h i (artin_galois_mem_lem_792 h i hi).2).2 ht

end AnalyticZeroFree.CoreArithmeticNs2462
