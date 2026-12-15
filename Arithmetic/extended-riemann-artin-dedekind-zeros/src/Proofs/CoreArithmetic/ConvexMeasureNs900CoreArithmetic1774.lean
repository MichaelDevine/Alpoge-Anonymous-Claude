module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

def coreArithmeticDef_1774 (T : ℝ) : ℝ := T ^ (-((1 / 3 : ℝ) ^ 9))

structure CoreArithmeticNs2884 (c : ℕ) (Θ T h Y η : ℝ) (n M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  coreArithmeticDef_1150 : n * Real.log Y ≤ Θ
  hT : Real.log (h * T) ≤ Θ
  coeff_eq_lem_930 : 0 < η
  convex_measure_le_lem_2342 : η ≤ 1 / 10000
  prop_fld_2204 : 2 ≤ n

def sqrtDef_8 (N₀ κ : ℕ) (T o : ℝ) : ℝ := Real.sqrt (N₀ * κ) * o + T ^ (-(9 / 10 : ℝ))

def coreArithmeticDef_426 (C : ℝ) (r N₀ κ : ℕ) (T o : ℝ) : ℝ := C * r ^ 2 * sqrtDef_8 N₀ κ T o + T ^ (-(9 / 10 : ℝ))

def sqrtDef_18 (C : ℝ) (r N₀ κ N' : ℕ) (T o : ℝ) : ℝ :=
  Real.sqrt N' * (coreArithmeticDef_426 C r N₀ κ T o + 2 * T ^ (-(9 / 10 : ℝ)))

def combinatoricsGraphDef_120 (C A : ℝ) (r N₀ κ : ℕ) (h_step_hyp_59700 T o ε : ℝ) : ℝ :=
  C * (C * ε + coreArithmeticDef_1774 T) + C * r ^ 2 * sqrtDef_8 N₀ κ T o + h_step_hyp_59700 ^ (-A)

def coreArithmeticDef_1410 (C A : ℝ) (r N₀ κ : ℕ) (h_step_hyp_59700 T o ε : ℝ) : ℝ := C * (combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε + coreArithmeticDef_1774 T)

def IsZmodEqPred32 (C A : ℝ) (r N₀ κ : ℕ) (h_step_hyp_59700 T o δ : ℝ) : ℝ :=
  C * (C * (C * δ + coreArithmeticDef_1774 T) + C * r ^ 2 * sqrtDef_8 N₀ κ T o + h_step_hyp_59700 ^ (-A) + coreArithmeticDef_1774 T)

def sqrtDef_6 (C A₁ : ℝ) (r N₀ κ : ℕ) (x T o : ℝ) : ℝ :=
  C * (C * r ^ 3 * Real.sqrt (x ^ (-A₁)) + C * r ^ 2 * sqrtDef_8 N₀ κ T o + coreArithmeticDef_1774 T + C / T + coreArithmeticDef_1774 T)

def X₁ (C : ℝ) (n m r side : ℕ) (E ε : ℝ) : ℝ :=
  C * ((m + 1) / (r + 1)) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)

def AlgClosureLoc4 (C : ℝ) (n : ℕ) (X : ℝ) : ℝ := C * (X + n ^ 2)


def combinatoricsGraphDef_634 (C : ℝ) : ℕ := ⌈Real.logb 2 C⌉₊ + 3

def coeff_eq_lem_6 (C cp : ℝ) : ℝ := 100 * C ^ 4 * (1 + 1 / cp) + combinatoricsGraphDef_634 C + 10

def polynomial_rings_le_lem_12 (a : ℝ) : ℝ := max a 4 + 2

def IsCoreArithmeticLePred110 (C A₁ : ℝ) : ℕ := ⌈C⌉₊ + 2 * ⌈A₁⌉₊ + 30

def coreArithmeticDef_2952 (a x : ℝ) : ℝ := x ^ polynomial_rings_le_lem_12 a

def coreArithmeticDef_2648 (C A₁ a x : ℝ) : ℝ := coreArithmeticDef_2952 a x ^ IsCoreArithmeticLePred110 C A₁

def coreArithmeticDef_1682 (C A₁ a x : ℝ) : ℝ := coreArithmeticDef_2648 C A₁ a x ^ IsCoreArithmeticLePred110 C A₁

def coreArithmeticDef_2244 (C A₁ a x : ℝ) : ℝ := coreArithmeticDef_1682 C A₁ a x ^ (30 * IsCoreArithmeticLePred110 C A₁)

def ackermannBound (A₁ x : ℝ) : ℕ := ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊

def polynomial_rings_ne_zero_lem_12 (a x : ℝ) : ℕ := ⌈coreArithmeticDef_2952 a x ^ 25⌉₊

def polynomial_rings_le_lem_8 (C A₁ a x : ℝ) : ℕ := ⌈coreArithmeticDef_1682 C A₁ a x ^ (25 * C)⌉₊

def polynomial_rings_not_lem_24 (C A₁ a x : ℝ) : ℕ := ⌈(10 * (coreArithmeticDef_1682 C A₁ a x ^ C * polynomial_rings_le_lem_8 C A₁ a x) + coreArithmeticDef_2244 C A₁ a x ^ C) ^ 2⌉₊

def absAbsDef_14 (C A₁ a : ℝ) : ℝ := 200 * C * polynomial_rings_le_lem_12 a * (IsCoreArithmeticLePred110 C A₁ : ℝ) ^ 3 + 2 * A₁ + 20

structure LogLogStruct (C cp ϑ A₁ a x η : ℝ) (n m L side : ℕ) : Prop where
  prop_fld_1250 : 1 ≤ C
  val_fld_2978 : 0 < cp
  val_fld_5984 : 0 < ϑ
  prop_fld_120 : 20 ≤ A₁
  prop_fld_146 : 1 ≤ x
  prop_fld_2004 : x ^ (-a) ≤ η
  prop_fld_1322 : η ≤ x ^ (-(4 : ℝ))
  prop_fld_2204 : x ^ ϑ ≤ n
  inj_le_lem_42 : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  m_ge : cp * n ≤ m
  combinatorics_graph_le_lem_680 : m ≤ n
  prop_fld_22 : 1 ≤ L
  prop_fld_1106 : (L : ℝ) ≤ x ^ a
  log_le_fld_30 : n * Real.log x ^ 3 ≤ side
  tensor_liouville_le_lem_26 : (side : ℝ) ≤ 2 * n * Real.log x ^ 3

structure LogStruct8 (mvpolyPolyDef_574 : ℕ) (B x a : ℝ) (n : ℕ) (T h Y E ρ o ε U δ : ℝ) : Prop where
  artin_galois_le_lem_1846 : x ^ mvpolyPolyDef_574 ≤ T
  prop_fld_1688 : T ^ mvpolyPolyDef_574 ≤ h
  log_le_fld_18 : mvpolyPolyDef_574 * Real.log (h * T) ≤ B * Real.log x
  log_le_fld_68 : Real.log Y ≤ B * Real.log x
  prop_fld_12 : 1 ≤ Y
  prop_fld_590 : 0 ≤ E
  submodule_le_lem_128 : E ≤ (n : ℝ) ^ 3
  tot_deg_le_fld : ρ ≤ x ^ a
  prop_fld_1642 : 0 ≤ o
  core_arithmetic_le_lem_2186 : o ≤ T ^ (-(7 / 10 : ℝ))
  prop_fld_312 : 0 ≤ ε
  card_le_lem_534 : ε ≤ (n : ℝ) ^ (-(2 : ℝ))
  prop_fld_1998 : 0 ≤ δ
  combinatorics_graph_le_lem_2790 : T ^ (1 / 1000 : ℝ) / 4 ≤ U
  core_arithmetic_le_lem_1444 : U ≤ T ^ (1 / 1000 : ℝ) / 2

structure LinearRecurrenceStruct24 (C cp A₁ a x η : ℝ) (n m side : ℕ) (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ)
    (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ) : Prop where
  val_fld_850 : MatrixLinearNs730 = coeff_eq_lem_6 C cp
  sum_eq_lem_1748 : A = A₁ + 4
  r_eq : r = ⌊cp * m / 2⌋₊
  k₀_eq : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋
  prod_mem_fld : N₀ = polynomial_rings_ne_zero_lem_12 a x
  prop_fld_498 : κ = ackermannBound A₁ x
  val_fld_5302 : N' = polynomial_rings_le_lem_8 C A₁ a x
  val_fld_3612 : N'' = polynomial_rings_not_lem_24 C A₁ a x
  eq_eq : eq' = side - 4 * n
  val_fld_956 : e₁ = eq' - combinatoricsGraphDef_634 C * n
  val_fld_5354 : eq₂ = eq' - n
  val_fld_2374 : e₁' = e₁ - n
  val_fld_1630 : e₃ = e₁' - n
  val_fld_1622 : h_step_hyp_44734 = coreArithmeticDef_2952 a x
  val_fld_104 : h_step_hyp_59700 = coreArithmeticDef_2648 C A₁ a x
  val_fld_3068 : h_step_hyp_10988 = coreArithmeticDef_1682 C A₁ a x
  val_fld_1338 : h_step_hyp_47818 = coreArithmeticDef_2244 C A₁ a x

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
