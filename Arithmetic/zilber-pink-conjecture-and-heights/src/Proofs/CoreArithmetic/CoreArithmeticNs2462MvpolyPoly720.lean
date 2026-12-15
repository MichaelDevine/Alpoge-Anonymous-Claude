module
public import Mathlib
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticIff

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs2462

open scoped BigOperators

variable (e al absDef_232 : ℝ) (ω : ℕ → ℝ) (n : ℕ)

def mvpolyPolyDef_720 : ℝ := 1 / 2 + e

def artinGaloisDef_1432 : ℝ := 2 * al - 1 - 2 * absDef_232

def absDef_496 : ℝ := min (1 / 2) (1 - al + absDef_232)

def T : ℕ → ℝ
  | 0 => min (absDef_496 al absDef_232) (ω 0 + 1 - mvpolyPolyDef_720 e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - mvpolyPolyDef_720 e)) (T i + ω i + ω (i + 1) - 2 * e))

def ackermannBound (i : ℕ) : ℝ := if al - absDef_232 < T e al absDef_232 ω i then T e al absDef_232 ω i else min (T e al absDef_232 ω i) absDef_232

def tau_2 (i : ℕ) : ℝ := T e al absDef_232 ω i - ackermannBound e al absDef_232 ω i

def q (i : ℕ) : ℝ := ackermannBound e al absDef_232 ω i + ∑ l ∈ Finset.Ioo i n, (T e al absDef_232 ω l + ackermannBound e al absDef_232 ω l)

def p (i : ℕ) : ℝ := q e al absDef_232 ω n i + tau_2 e al absDef_232 ω i

def a' (i : ℕ) : ℝ := ω i + 1 + q e al absDef_232 ω n i

def c' (i : ℕ) : ℝ := ω i + p e al absDef_232 ω n i

def integrable_integral_eq_of_tendsto_lem (i : ℕ) : ℝ := (a' e al absDef_232 ω n (i + 1) + c' e al absDef_232 ω n i) / 2

def absDef_274 : ℕ → ℝ
  | 0 => a' e al absDef_232 ω n 0
  | i + 1 => min (a' e al absDef_232 ω n (i + 1)) (integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i)

def IsConvexMeasureEqPred134 (i : ℕ) : ℝ := max (c' e al absDef_232 ω n i) (integrable_integral_eq_of_tendsto_lem e al absDef_232 ω n i)

def mvpoly_poly_eq_lem_126 (i : ℕ) : ℝ := CoreArithmeticNs3406.convexMeasureDef_308 (artinGaloisDef_1432 al absDef_232) e ω i

def coreArithmeticDef_1234 (i : ℕ) : ℝ := CoreArithmeticNs3406.convexMeasureDef_146 e ω i

def coreArithmeticDef_942 (i : ℕ) : ℝ := p e al absDef_232 ω n i + mvpoly_poly_eq_lem_126 e al absDef_232 ω i + ackermannBound e al absDef_232 ω i

def coreArithmeticDef_2510 (i : ℕ) : ℝ := q e al absDef_232 ω n i + coreArithmeticDef_1234 e ω i - ackermannBound e al absDef_232 ω i

def d (i : ℕ) : ℝ := coreArithmeticDef_942 e al absDef_232 ω n i - coreArithmeticDef_2510 e al absDef_232 ω n i

structure MatrixLinearNs104 (i₀ : ℕ) : Prop where
  polynomial_rings_lt_lem_40 : 0 < e
  tot_deg_le_lem_36 : e ≤ 1 / 4
  prop_fld_1562 : 0 ≤ al
  core_arithmetic_eq_lem_17296 : al ≤ 1
  val_fld_5790 : 0 < absDef_232
  prop_fld_2124 : ∀ i, 0 ≤ ω i
  sum_eq_lem_88 : Antitone ω
  core_arithmetic_eq_zero_lem_84 : ∀ i, i₀ ≤ i → ω i = 0
  prop_fld_1300 : ∀ i, ω i ≤ ω (i + 1) + max (artinGaloisDef_1432 al absDef_232) 0
  prop_fld_2204 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n


end AnalyticZeroFree.CoreArithmeticNs2462
