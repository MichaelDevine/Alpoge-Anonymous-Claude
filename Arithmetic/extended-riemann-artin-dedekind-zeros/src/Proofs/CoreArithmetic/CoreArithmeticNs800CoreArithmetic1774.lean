module
public import Mathlib
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart6
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart3
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLog
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart8
public import Proofs.CoreArithmetic.CoreArithmeticNs960LogExpLe
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart4
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart5
public import Proofs.CoreArithmetic.ConvexMeasureNs900MatrixLinearMatrix
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLePart2
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs624CoreArithmeticLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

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

structure CoreArithmeticStruct56 (C MatrixLinearNs730 A A₁ cp : ℝ) (c : ℕ) (x η : ℝ) (n m r L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' : ℕ)
    (k₀ : ℤ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 T h Y E ρ o ε U δ : ℝ) : Prop where
  prop_fld_146 : 1 ≤ x
  artin_galois_le_lem_1846 : 100 ≤ T
  prop_fld_1688 : 1 ≤ h
  clog : c * Real.log (h * T) ≤ n / 100
  log_le_fld_72 : c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20
  prop_fld_190 : 1 ≤ r
  witt_subspace_le_lem_90 : r < m
  polynomial_rings_eq_lem_4968 : cp * m ≤ 3 * r
  combinatorics_graph_le_lem_680 : m ≤ n
  val_fld_4594 : x ^ (-A₁) ≤ 1 / 10
  prop_fld_498 : κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊
  prop_fld_1722 : k₀ ≤ 0
  val_fld_3970 : 1 ≤ N₀
  val_fld_5752 : CoreArithmeticNs2884 c h_step_hyp_44734 T h Y η n (L * (m + 1))
  convex_measure_le_lem_1188 : h_step_hyp_44734 ^ 25 ≤ (N₀ * κ : ℕ)
  exp_le_lem_612 : ((N₀ * κ : ℕ) : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  log_le_fld : side * Real.log 2 ≤ h_step_hyp_44734
  val_fld_4748 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ side
  prop_fld_128 : η ≤ (side * Real.log 2) ^ (-3 : ℝ)
  absSumDef_8 : ((N₀ * κ : ℕ) : ℝ) * (h * (L * (m + 1)) * (m * (side * Real.log 2)) + h * (L * (m + 1)) * E) ≤ h * T / 4
  tot_deg_le_fld : ρ ≤ h_step_hyp_44734
  card_le_lem_534 : ε ≤ 1 / 4
  core_arithmetic_le_lem_2186 : o ≤ T ^ (-(6 / 10 : ℝ))
  combinatorics_graph_le_lem_2790 : T ^ (1 / 1000 : ℝ) / 10 ≤ U
  core_arithmetic_le_lem_1444 : U ≤ T ^ (1 / 1000 : ℝ) / 2
  val_fld_322 : CoreArithmeticNs2884 c h_step_hyp_59700 T h Y η n (L * (r + 1) * N₀ * κ)
  prop_fld_1812 : C ≤ h_step_hyp_59700
  val_fld_752 : (x ^ (-A₁))⁻¹ ≤ h_step_hyp_59700
  side_eq : side ≤ eq' + 4 * n
  val_fld_2036 : (2 : ℝ) ^ eq' * 3 ^ r * (r + 1) * T ^ 10 ≤ 2 ^ side
  log_le_fld_58 : side * Real.log 2 ≤ h_step_hyp_59700
  val_fld_2946 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ eq'
  val_fld_956 : (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ 2 ^ eq'
  val_fld_1058 : (C / x ^ (-A₁)) ^ (2 * r) * T ^ c ≤ 2 ^ e₁
  val_fld_192 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₁
  R₁ : h_step_hyp_44734 ^ C * (N₀ * κ : ℕ) ≤ h_step_hyp_59700
  D₁ : h * (L * (r + 1) * N₀ * κ) * m * (side * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ) * X₁ C n m r side E ε ≤ h * T
  prop_fld_2300 : sqrtDef_8 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))
  prop_fld_580 : C * ε + coreArithmeticDef_1774 T ≤ 1
  val_fld_4330 : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - c * Real.log T
  val_fld_2794 : CoreArithmeticNs2884 c h_step_hyp_10988 T h Y η n (L * (r + 1) * N₀ * κ * (r + 1))
  exp_fld_4 : Real.exp (-(k₀ * η)) ≤ h_step_hyp_10988
  val_fld_5914 : h_step_hyp_10988 ^ (25 * C) ≤ N'
  N'_le : (N' : ℝ) ≤ T ^ (1 / 2000 : ℝ)
  val_fld_1290 : (2 : ℝ) ^ e₁ * T ^ 10 ≤ 2 ^ eq'
  val_fld_5370 : (2 : ℝ) ^ eq₂ * T ^ 10 ≤ 2 ^ eq'
  val_fld_5658 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ e₁
  val_fld_2294 : (2 : ℝ) ^ e₁' * T ^ 10 ≤ 2 ^ eq₂
  val_fld_2526 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ e₁'
  val_fld_1616 : Y ^ (3 * n) * (h * T) ^ c ≤ 2 ^ e₃
  prop_fld_816 : eq' ≤ eq₂ + n
  log_le_fld_38 : eq' * Real.log 2 ≤ h_step_hyp_10988
  prop_fld_1180 : η ≤ (eq' * Real.log 2) ^ (-3 : ℝ)
  R₂ : h_step_hyp_59700 ^ C ≤ h_step_hyp_10988
  D₂ : (N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * (r + 1)) * AlgClosureLoc4 C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2
  prop_fld_960 : coreArithmeticDef_426 C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2
  tot_deg_le_of_mvpoly_poly_lem_220 : combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε ≤ 1 / 4
  val_fld_6116 : combinatoricsGraphDef_120 C A r N₀ κ h_step_hyp_59700 T o ε * n * (eq' * Real.log 2) ^ 2 ≤ n ^ 2
  val_fld_1036 : T ^ (1 / 1000 : ℝ) / 5 ≤ U - side * Real.log 2 - C * n - 2 * c * Real.log T
  val_fld_2384 : (120 : ℝ) ≤ T ^ (1 / 100 : ℝ)
  val_fld_6738 : CoreArithmeticNs2884 c h_step_hyp_47818 T h Y η n (L * (r + 1) * N₀ * κ * N' * (r + 1))
  exp_fld_6 : Real.exp (-(k₀ * η)) ≤ h_step_hyp_47818
  val_fld_520 : (2 : ℝ) ^ e₃ * T ^ 10 ≤ 2 ^ eq₂
  val_fld_6376 : Y ^ n * (h * T) ^ c ≤ 2 ^ e₃
  log_le_fld_2 : eq₂ * Real.log 2 ≤ h_step_hyp_47818
  R₃ : h_step_hyp_10988 ^ C * N' ≤ h_step_hyp_47818
  D₃ : h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) ≤ h * T
  val_fld_5738 : (10 * (h_step_hyp_10988 ^ C * N') + h_step_hyp_47818 ^ C) ^ 2 ≤ N''
  val_fld_3752 : (N'' : ℝ) ≤ T
  val_fld_1414 : (N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
      h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) + T ^ c)) ≤
      h * T ^ 2 / 10 ^ 9
  prop_fld_2030 : sqrtDef_18 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))
  prop_fld_2330 : coreArithmeticDef_1410 C A r N₀ κ h_step_hyp_59700 T o ε ≤ 1
  log_le_fld_10 : T ^ (1 / 1000 : ℝ) / 10 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - 3 * c * Real.log T
  val_fld_314 : C * N' * (100 + h_step_hyp_10988 ^ C) ≤ T ^ (1 / 100 : ℝ)
  val_fld_1792 : C * (AlgClosureLoc4 C n (AlgClosureLoc4 C n (X₁ C n m r side E ε)) + 1) ≤ MatrixLinearNs730 * (E + n ^ 2)
  sqrt_fld : C * Real.sqrt (r + 1) * Real.log T ≤ x
  val_fld_640 : 10 * Real.sqrt N'' * (sqrtDef_18 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))
  val_fld_6402 : C ^ 2 * (r + 1) ≤ MatrixLinearNs730 * r
  log_le_fld_4 : U / 2 ≤ U - side * Real.log 2 - C * n - eq' * Real.log 2 - C * r - 4 * c * Real.log T
  prop_fld_2014 : 10 * IsZmodEqPred32 C A r N₀ κ h_step_hyp_59700 T o δ + coreArithmeticDef_1774 T ≤ MatrixLinearNs730 * δ + x ^ (-(A₁ / 3))
  val_fld_1534 : C * sqrtDef_6 C A₁ r N₀ κ x T o + C * (C * N' * (C / T)) + coreArithmeticDef_1774 T ≤ x ^ (-(A₁ / 3))
  val_fld_5712 : N'' * (10 * (C * N' * (100 + h_step_hyp_10988 ^ C)) + 300) ≤ T ^ (1 / 100 : ℝ)
  val_fld_3626 : 10 * N'' * (C * N' * (C / T)) ≤ T ^ (-(1 / 2 : ℝ))
  prop_fld_1572 : 10 * coreArithmeticDef_1410 C A r N₀ κ h_step_hyp_59700 T o ε + coreArithmeticDef_1774 T ≤ MatrixLinearNs730 * ε + x ^ (-(A₁ / 3))

theorem CoreArithmeticNs2884.artin_galois_eq_lem_2428 {c : ℕ} {Θ T h Y η : ℝ} {n M : ℕ} (hS : ConvexMeasureNs900.CoreArithmeticNs2884 c Θ T h Y η n M) :
    CoreArithmeticNs2884 c Θ T h Y η n M :=
  ⟨hS.ge, hS.pow_le, hS.names, hS.eta, hS.coreArithmeticDef_1150, hS.hT, hS.coeff_eq_lem_930, hS.convex_measure_le_lem_2342, hS.prop_fld_2204⟩

theorem log_exists_lem_24 : ∀ C : ℝ, 1 ≤ C → ∀ cp : ℝ, 0 < cp → ∃ MatrixLinearNs730 : ℝ, 1 ≤ MatrixLinearNs730 ∧
    ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∀ c₀ : ℕ, ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), c₀ ≤ c ∧ ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(4 : ℝ)) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ x ^ a → ∀ side : ℕ, n * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 →
    ∃ (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
      1 ≤ N₀ * κ * N' * N'' ∧ ((N₀ * κ * N' * N'' : ℕ) : ℝ) ≤ x ^ a' ∧ e₃ ≤ eq₂ ∧ eq₂ ≤ side ∧
      (side : ℝ) - eq₂ ≤ MatrixLinearNs730 * n ∧ (eq₂ : ℝ) - e₃ ≤ MatrixLinearNs730 * n ∧
    ∀ T h Y E ρ o ε U δ : ℝ, x ^ c ≤ T → T ^ c ≤ h → c * Real.log (h * T) ≤ B * Real.log x →
      Real.log Y ≤ B * Real.log x → 1 ≤ Y → 0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      0 ≤ o → o ≤ T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-(2 : ℝ)) → 0 ≤ δ →
      T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ T ^ (1 / 1000 : ℝ) / 2 →
      CoreArithmeticStruct56 C MatrixLinearNs730 (A₁ + 4) A₁ cp c₀ x η n m ⌊cp * m / 2⌋₊ L side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N''
        ⌊Real.log (x ^ (-A₁)) / η⌋ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 T h Y E ρ o ε U δ := by
  intro C hC cp hcp
  have h_eq_hyp_1426 : (0 : ℝ) ≤ ConvexMeasureNs900.combinatoricsGraphDef_634 C := Nat.cast_nonneg _
  have h_eq_hyp_2478 : 0 ≤ 100 * C ^ 4 * (1 + 1 / cp) := by positivity
  refine ⟨ConvexMeasureNs900.coeff_eq_lem_6 C cp, by unfold ConvexMeasureNs900.coeff_eq_lem_6; linarith, ?_⟩
  intro ϑ A₁ val_fld_2606 hA₁ c₀ a
  obtain ⟨h_step_hyp_51152, h_step_hyp_52974⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_1496 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_16536, h_step_hyp_12144⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_74 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_33226, h_step_hyp_56938⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_5548 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_19582, h_step_hyp_7632⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_5536 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_9486, h_step_hyp_36864⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_3314 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_24852, h_step_hyp_924⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_5272 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_26578, h_step_hyp_4380⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_3706 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_48938, h_step_hyp_6722⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_6350 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_61412, h_step_hyp_7638⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_1356 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_42324, h_step_hyp_46680⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_2722 C cp ϑ A₁ a c₀
  obtain ⟨h_step_hyp_51556, h_step_hyp_4918⟩ := ConvexMeasureNs900.core_arithmetic_le_lem_1010 C cp ϑ A₁ a
  refine ⟨ConvexMeasureNs900.absAbsDef_14 C A₁ a, c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324, by omega, ?_⟩
  intro B
  obtain ⟨h_step_hyp_44980, h_step_hyp_56124⟩ := h_step_hyp_52974 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_8458, h_step_hyp_2034⟩ := h_step_hyp_12144 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_27540, h_step_hyp_8590⟩ := h_step_hyp_56938 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_37576, h_step_hyp_6620⟩ := h_step_hyp_7632 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_38650, h_step_hyp_61632⟩ := h_step_hyp_36864 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_15622, h_step_hyp_9978⟩ := h_step_hyp_924 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_27362, h_step_hyp_22456⟩ := h_step_hyp_4380 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_35352, h_step_hyp_29348⟩ := h_step_hyp_6722 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_16038, h_step_hyp_52722⟩ := h_step_hyp_7638 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  obtain ⟨h_step_hyp_12338, h_step_hyp_29740⟩ := h_step_hyp_46680 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) (by omega) B
  refine ⟨1 + |h_step_hyp_51556| + |h_step_hyp_44980| + |h_step_hyp_8458| + |h_step_hyp_27540| + |h_step_hyp_37576| + |h_step_hyp_38650| + |h_step_hyp_15622| + |h_step_hyp_27362| + |h_step_hyp_35352| + |h_step_hyp_16038| + |h_step_hyp_12338|, ?_, ?_⟩
  · linarith [abs_nonneg h_step_hyp_51556, abs_nonneg h_step_hyp_44980, abs_nonneg h_step_hyp_8458, abs_nonneg h_step_hyp_27540, abs_nonneg h_step_hyp_37576, abs_nonneg h_step_hyp_38650, abs_nonneg h_step_hyp_15622, abs_nonneg h_step_hyp_27362, abs_nonneg h_step_hyp_35352, abs_nonneg h_step_hyp_16038, abs_nonneg h_step_hyp_12338]
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m hm₁ hm₂ L hL₁ hL₂ side hs₁ hs₂
  have habs : ∀ y : ℝ, 0 ≤ |y| := fun y => abs_nonneg y
  have hx' : 1 + |h_step_hyp_51556| + |h_step_hyp_44980| + |h_step_hyp_8458| + |h_step_hyp_27540| + |h_step_hyp_37576| + |h_step_hyp_38650| + |h_step_hyp_15622| + |h_step_hyp_27362| + |h_step_hyp_35352| + |h_step_hyp_16038| + |h_step_hyp_12338| ≤ x := hx
  have hx1 : 1 ≤ x := by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338]
  have H0 : ConvexMeasureNs900.LogLogStruct C cp ϑ A₁ a x η n m L side :=
    ⟨hC, hcp, val_fld_2606, hA₁, hx1, hη₁, hη₂, hn₁, hn₂, hm₁, hm₂, hL₁, hL₂, hs₁, hs₂⟩
  obtain ⟨hP1, hP2⟩ := h_step_hyp_4918 x (by linarith [le_abs_self h_step_hyp_51556, habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338]) η n m L side H0
  refine ⟨ConvexMeasureNs900.polynomial_rings_ne_zero_lem_12 a x, ConvexMeasureNs900.ackermannBound A₁ x, ConvexMeasureNs900.polynomial_rings_le_lem_8 C A₁ a x, ConvexMeasureNs900.polynomial_rings_not_lem_24 C A₁ a x, side - 4 * n,
    side - 4 * n - ConvexMeasureNs900.combinatoricsGraphDef_634 C * n, side - 4 * n - ConvexMeasureNs900.combinatoricsGraphDef_634 C * n - n, side - 4 * n - n,
    side - 4 * n - ConvexMeasureNs900.combinatoricsGraphDef_634 C * n - n - n, ConvexMeasureNs900.coreArithmeticDef_2952 a x, ConvexMeasureNs900.coreArithmeticDef_2648 C A₁ a x, ConvexMeasureNs900.coreArithmeticDef_1682 C A₁ a x,
    ConvexMeasureNs900.coreArithmeticDef_2244 C A₁ a x, hP1, hP2, ?_, ?_, ?_, ?_, ?_⟩
  · generalize ConvexMeasureNs900.combinatoricsGraphDef_634 C * n = k
    omega
  · omega
  · have hle : side ≤ side - 4 * n - n + 5 * n := by omega
    have hle' : (side : ℝ) ≤ ((side - 4 * n - n : ℕ) : ℝ) + 5 * n := by exact_mod_cast hle
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (5 : ℝ) ≤ ConvexMeasureNs900.coeff_eq_lem_6 C cp := by unfold ConvexMeasureNs900.coeff_eq_lem_6; linarith
    nlinarith
  · have hle : side - 4 * n - n ≤ side - 4 * n - ConvexMeasureNs900.combinatoricsGraphDef_634 C * n - n - n + (ConvexMeasureNs900.combinatoricsGraphDef_634 C * n + n) := by
      generalize ConvexMeasureNs900.combinatoricsGraphDef_634 C * n = k
      omega
    have hle' : ((side - 4 * n - n : ℕ) : ℝ) ≤ ((side - 4 * n - ConvexMeasureNs900.combinatoricsGraphDef_634 C * n - n - n : ℕ) : ℝ) +
        (ConvexMeasureNs900.combinatoricsGraphDef_634 C * n + n) := by exact_mod_cast hle
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hcf : (ConvexMeasureNs900.combinatoricsGraphDef_634 C : ℝ) + 1 ≤ ConvexMeasureNs900.coeff_eq_lem_6 C cp := by unfold ConvexMeasureNs900.coeff_eq_lem_6; linarith
    nlinarith
  intro T h Y E ρ o ε U δ hT hh h_mem_hyp_2814 hY h_eq_hyp_166 h_step_hyp_40588 hE hρ h_step_hyp_55278 ho hε₀ hε hδ hU₁ hU₂
  have W : ConvexMeasureNs900.LinearRecurrenceStruct24 C cp A₁ a x η n m side (ConvexMeasureNs900.coeff_eq_lem_6 C cp) (A₁ + 4) ⌊cp * m / 2⌋₊
      ⌊Real.log (x ^ (-A₁)) / η⌋ (ConvexMeasureNs900.polynomial_rings_ne_zero_lem_12 a x) (ConvexMeasureNs900.ackermannBound A₁ x) (ConvexMeasureNs900.polynomial_rings_le_lem_8 C A₁ a x)
      (ConvexMeasureNs900.polynomial_rings_not_lem_24 C A₁ a x) (side - 4 * n) (side - 4 * n - ConvexMeasureNs900.combinatoricsGraphDef_634 C * n)
      (side - 4 * n - ConvexMeasureNs900.combinatoricsGraphDef_634 C * n - n) (side - 4 * n - n) (side - 4 * n - ConvexMeasureNs900.combinatoricsGraphDef_634 C * n - n - n)
      (ConvexMeasureNs900.coreArithmeticDef_2952 a x) (ConvexMeasureNs900.coreArithmeticDef_2648 C A₁ a x) (ConvexMeasureNs900.coreArithmeticDef_1682 C A₁ a x) (ConvexMeasureNs900.coreArithmeticDef_2244 C A₁ a x) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have IsExpNormAbsNePred : ConvexMeasureNs900.LogStruct8 (c₀ + h_step_hyp_51152 + h_step_hyp_16536 + h_step_hyp_33226 + h_step_hyp_19582 + h_step_hyp_9486 + h_step_hyp_24852 + h_step_hyp_26578 + h_step_hyp_48938 + h_step_hyp_61412 + h_step_hyp_42324) B x a n T h Y E ρ o ε U δ :=
    ⟨hT, hh, h_mem_hyp_2814, hY, h_eq_hyp_166, h_step_hyp_40588, hE, hρ, h_step_hyp_55278, ho, hε₀, hε, hδ, hU₁, hU₂⟩
  have hle : ∀ y : ℝ, y ≤ 1 + |h_step_hyp_51556| + |h_step_hyp_44980| + |h_step_hyp_8458| + |h_step_hyp_27540| + |h_step_hyp_37576| + |h_step_hyp_38650| + |h_step_hyp_15622| + |h_step_hyp_27362| + |h_step_hyp_35352| + |h_step_hyp_16038| + |h_step_hyp_12338| → y ≤ x := fun y hy => hy.trans hx'
  clear hx
  obtain ⟨h_step_hyp_24580, h_step_hyp_37670, h_step_hyp_31578, h_step_hyp_55226, h_step_hyp_56368, h_step_hyp_13138, h_step_hyp_27122, h_step_hyp_28220, h_step_hyp_12708, h_step_hyp_20982, h_step_hyp_34076, h_step_hyp_20814, h_step_hyp_5442, h_step_hyp_48396, h_step_hyp_46186, h_step_hyp_57176, h_step_hyp_42742, h_step_hyp_24596, h_step_hyp_42270, h_step_hyp_35570, h_step_hyp_26242, h_step_hyp_4634⟩ := h_step_hyp_56124 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_44980])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_27872, h_step_hyp_18074, h_step_hyp_9250, h_step_hyp_17686⟩ := h_step_hyp_2034 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_8458])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_61906, h_step_hyp_11044, h_step_hyp_38744, h_step_hyp_48620, h_step_hyp_40476, h_step_hyp_23948, h_step_hyp_39042, h_step_hyp_22714, h_step_hyp_38520, h_step_hyp_23220, h_step_hyp_32616, h_step_hyp_14304, h_step_hyp_60706, h_step_hyp_2862⟩ := h_step_hyp_8590 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_27540])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_36254, h_step_hyp_27926, h_step_hyp_46398, h_step_hyp_38802, h_step_hyp_35378, h_step_hyp_13014, h_step_hyp_24900, h_step_hyp_63432, h_step_hyp_34040⟩ := h_step_hyp_6620 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_37576])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_53658, h_step_hyp_39098, h_step_hyp_58534, h_step_hyp_8944, h_step_hyp_26234, h_step_hyp_32992, h_step_hyp_22284, h_step_hyp_13868, h_step_hyp_37482⟩ := h_step_hyp_61632 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_38650])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_43630, h_step_hyp_58566, h_step_hyp_4022, h_step_hyp_11464, h_step_hyp_15402, h_step_hyp_39148, h_step_hyp_774, h_step_hyp_11956⟩ := h_step_hyp_9978 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_15622])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_8756, h_step_hyp_6492, h_step_hyp_44036⟩ := h_step_hyp_22456 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_27362])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_61506, h_step_hyp_30242, h_step_hyp_34556, h_step_hyp_16350, h_step_hyp_21392⟩ := h_step_hyp_29348 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_35352])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_35866, h_step_hyp_1280, h_step_hyp_51976, h_step_hyp_17018⟩ := h_step_hyp_52722 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_16038])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred
  obtain ⟨h_step_hyp_40890, h_step_hyp_55152, h_step_hyp_50706, h_step_hyp_37414, h_step_hyp_38222, h_step_hyp_51162⟩ := h_step_hyp_29740 x (hle _ (by linarith [habs h_step_hyp_51556, habs h_step_hyp_44980, habs h_step_hyp_8458, habs h_step_hyp_27540, habs h_step_hyp_37576, habs h_step_hyp_38650, habs h_step_hyp_15622, habs h_step_hyp_27362, habs h_step_hyp_35352, habs h_step_hyp_16038, habs h_step_hyp_12338, le_abs_self h_step_hyp_12338])) η n m L side H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T h Y E ρ o ε U δ IsExpNormAbsNePred

  exact
    { prop_fld_146 := h_step_hyp_24580
      artin_galois_le_lem_1846 := h_step_hyp_37670
      prop_fld_1688 := h_step_hyp_31578
      clog := h_step_hyp_55226
      log_le_fld_72 := h_step_hyp_56368
      prop_fld_190 := h_step_hyp_13138
      witt_subspace_le_lem_90 := h_step_hyp_27122
      polynomial_rings_eq_lem_4968 := h_step_hyp_28220
      combinatorics_graph_le_lem_680 := h_step_hyp_12708
      val_fld_4594 := h_step_hyp_20982
      prop_fld_498 := h_step_hyp_34076
      prop_fld_1722 := h_step_hyp_20814
      val_fld_3970 := h_step_hyp_5442
      val_fld_5752 := CoreArithmeticNs2884.artin_galois_eq_lem_2428 h_step_hyp_27872
      convex_measure_le_lem_1188 := h_step_hyp_61906
      exp_le_lem_612 := h_step_hyp_43630
      log_le_fld := h_step_hyp_11044
      val_fld_4748 := h_step_hyp_36254
      prop_fld_128 := h_step_hyp_27926
      absSumDef_8 := h_step_hyp_11464
      tot_deg_le_fld := h_step_hyp_48396
      card_le_lem_534 := h_step_hyp_46186
      core_arithmetic_le_lem_2186 := h_step_hyp_57176
      combinatorics_graph_le_lem_2790 := h_step_hyp_42742
      core_arithmetic_le_lem_1444 := h_step_hyp_24596
      val_fld_322 := CoreArithmeticNs2884.artin_galois_eq_lem_2428 h_step_hyp_18074
      prop_fld_1812 := h_step_hyp_38744
      val_fld_752 := h_step_hyp_48620
      side_eq := h_step_hyp_46398
      val_fld_2036 := h_step_hyp_38802
      log_le_fld_58 := h_step_hyp_40476
      val_fld_2946 := h_step_hyp_35378
      val_fld_956 := h_step_hyp_13014
      val_fld_1058 := h_step_hyp_24900
      val_fld_192 := h_step_hyp_63432
      R₁ := h_step_hyp_23948
      D₁ := h_step_hyp_15402
      prop_fld_2300 := h_step_hyp_35866
      prop_fld_580 := h_step_hyp_42270
      val_fld_4330 := h_step_hyp_61506
      val_fld_2794 := CoreArithmeticNs2884.artin_galois_eq_lem_2428 h_step_hyp_9250
      exp_fld_4 := h_step_hyp_39042
      val_fld_5914 := h_step_hyp_22714
      N'_le := h_step_hyp_58566
      val_fld_1290 := h_step_hyp_53658
      val_fld_5370 := h_step_hyp_39098
      val_fld_5658 := h_step_hyp_58534
      val_fld_2294 := h_step_hyp_8944
      val_fld_2526 := h_step_hyp_26234
      val_fld_1616 := h_step_hyp_32992
      prop_fld_816 := h_step_hyp_22284
      log_le_fld_38 := h_step_hyp_38520
      prop_fld_1180 := h_step_hyp_34040
      R₂ := h_step_hyp_23220
      D₂ := h_step_hyp_8756
      prop_fld_960 := h_step_hyp_1280
      tot_deg_le_of_mvpoly_poly_lem_220 := h_step_hyp_40890
      val_fld_6116 := h_step_hyp_55152
      val_fld_1036 := h_step_hyp_30242
      val_fld_2384 := h_step_hyp_35570
      val_fld_6738 := CoreArithmeticNs2884.artin_galois_eq_lem_2428 h_step_hyp_17686
      exp_fld_6 := h_step_hyp_32616
      val_fld_520 := h_step_hyp_13868
      val_fld_6376 := h_step_hyp_37482
      log_le_fld_2 := h_step_hyp_14304
      R₃ := h_step_hyp_60706
      D₃ := h_step_hyp_6492
      val_fld_5738 := h_step_hyp_2862
      val_fld_3752 := h_step_hyp_4022
      val_fld_1414 := h_step_hyp_44036
      prop_fld_2030 := h_step_hyp_51976
      prop_fld_2330 := h_step_hyp_50706
      log_le_fld_10 := h_step_hyp_34556
      val_fld_314 := h_step_hyp_39148
      val_fld_1792 := h_step_hyp_21392
      sqrt_fld := h_step_hyp_4634
      val_fld_640 := h_step_hyp_17018
      val_fld_6402 := h_step_hyp_26242
      log_le_fld_4 := h_step_hyp_16350
      prop_fld_2014 := h_step_hyp_38222
      val_fld_1534 := h_step_hyp_51162
      val_fld_5712 := h_step_hyp_774
      val_fld_3626 := h_step_hyp_11956
      prop_fld_1572 := h_step_hyp_37414 }

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
