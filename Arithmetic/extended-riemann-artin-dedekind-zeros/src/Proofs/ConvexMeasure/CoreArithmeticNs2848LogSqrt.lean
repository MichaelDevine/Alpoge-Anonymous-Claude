module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.CoreArithmetic.CoreArithmeticNs3498LogSqrtLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2396PolynomialRings648

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1448.CoreArithmeticNs2848

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

def logSqrtDef (T S Hx : ℝ) : ℝ :=
  S ^ 10 * (20 * Real.sqrt Hx * (1 + Real.log (Real.sqrt Hx / (1 / (4 * T * S ^ 10)))))

def sqrtDef_14 (S Hx : ℝ) : ℝ := S ^ 10 * (2000 * (Real.sqrt Hx + 1))

def wittSubspaceDef_406 (CoreArithmeticNs2082 T S M β n z t L D W ε h_step_hyp_58836 h_step_hyp_13250 o R : ℝ) : ℝ :=
  D - (W - L * (2 * M * β / z ^ 2 + M * β / S ^ 2 + ε * Real.sqrt M * t * Real.sqrt (3 * z * M))) +
    t * L * (h_step_hyp_58836 + h_step_hyp_13250 ^ 2 / (2 * S ^ 10)) + CoreArithmeticNs2082 * t * L * (o + 1 / T) * Real.sqrt (3 * z * M) +
    sqrtDef_14 S (3 * z * M) +
    2000 * (R + logSqrtDef T S (3 * z * M) + 4) * Real.log (32 * (R + logSqrtDef T S (3 * z * M) + 4) * T)

theorem sqrt_card_le_lem (CoreArithmeticNs2082 : ℝ) (val_fld_4704 : 0 < CoreArithmeticNs2082) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ),
    CoreArithmeticNs2922 c sc g S z → ∀ (σ : Type) [Fintype σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ),
    Frame c sc g S z N a q Ω → 0 < Fintype.card σ →
    ∀ (R D o ε L W h_step_hyp_58836 h_step_hyp_13250 : ℝ), 1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ →
      0 ≤ ε → ε ≤ 1 → 0 ≤ L → L ≤ 2 * z → 0 ≤ W →
      h_step_hyp_58836 ≤ 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.sqrt (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) →
      0 ≤ h_step_hyp_13250 → h_step_hyp_13250 ≤ Real.sqrt (((Fintype.card σ * N : ℕ) : ℝ) * (z + 1)) +
        ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) →
      2 * (R + logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) ≤ 4 * sc.T ^ 2 ∧
      2 * (R + logSqrtDef sc.T S (3 * z * ((Fintype.card σ * N : ℕ) : ℝ)) + 4) + 1 ≤
        2 * R + S ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ∧
      wittSubspaceDef_406 CoreArithmeticNs2082 sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (expDef_66 sc g) L D W ε h_step_hyp_58836 h_step_hyp_13250 o R ≤
        2 * g.β * sc.T ∧
      wittSubspaceDef_406 CoreArithmeticNs2082 sc.T S ((Fintype.card σ * N : ℕ) : ℝ) g.β sc.n z (expDef_66 sc g) L D W ε h_step_hyp_58836 h_step_hyp_13250 o R ≤
        D - W + ((Fintype.card σ * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := by
  refine ⟨10 ^ 6 + ⌈CoreArithmeticNs2082⌉₊ + 40, fun c hc sc g S z h_step_hyp_10188 σ _ N a q Ω hF hcard R D o ε L W h_step_hyp_58836 h_step_hyp_13250 hR1 hRT hD0 h_step_hyp_32568
    h_le_hyp_1724 ho hε0 prop_fld_734 h_le_hyp_4022 hL hW h_step_hyp_62574 h_lt_hyp_922 h_step_hyp_32994 => ?_⟩
  obtain ⟨⟨-, -⟩, h_eq_hyp_6304⟩ := h_step_hyp_10188.exp_eventually_lem_18
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_45072 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_le_hyp_1072 : sc.T ^ c ≤ g.β := h_eq_hyp_6304.2.2.1
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hcard
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have hlo : 0 < sc.lo := lt_of_lt_of_le (pow_pos (mul_pos h_ne_zero_hyp_1696 (by linarith)) c) h_eq_hyp_6304.2.2.2.1
  have hY : 0 < sc.Y := lt_of_lt_of_le hlo (le_trans (sc.computable_exists_lem_38 P hP).1 (sc.computable_exists_lem_38 P hP).2)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q α :=
    lt_of_lt_of_le (mul_pos (pow_pos hY _) (pow_pos (mul_pos h_ne_zero_hyp_1696 (by linarith)) c)) (hF.artin_galois_le_lem_504 α)
  have matrix_linear_lt_lem_254 : 0 < q α := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_step_hyp_61992 : (1 : ℝ) ≤ Ω α := by exact_mod_cast Nat.pos_of_dvd_of_pos (hF.prop_fld_1414 α) matrix_linear_lt_lem_254
  have h_step_hyp_6192 : sc.T ^ c ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) h_step_hyp_61992) (hF.prop_fld_964 α)
  have h_log_le_hyp_924 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9, sc.artin_galois_le_lem_1846]
  have deriv_card_coeff_prop_lem : (c : ℝ) ≤ z := by
    calc (c : ℝ) ≤ c * Real.log sc.T := le_mul_of_one_le_right (by positivity) h_log_le_hyp_924
      _ = Real.log (sc.T ^ c) := (Real.log_pow sc.T c).symm
      _ ≤ Real.log (q α) := Real.log_le_log (by positivity) h_step_hyp_6192
      _ ≤ z := hF.log_le_fld_12 α
  have hcR : ((10 ^ 6 + ⌈CoreArithmeticNs2082⌉₊ + 40 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
  push_cast at hcR
  have h_riemann_zeta_ne_zero_hyp : (10 : ℝ) ^ 6 ≤ z := by linarith [(Nat.cast_nonneg ⌈CoreArithmeticNs2082⌉₊ : (0 : ℝ) ≤ ⌈CoreArithmeticNs2082⌉₊)]
  have h_step_hyp_3496 : z ≤ S := h_step_hyp_10188.core_arithmetic_le_lem_4808
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hST : S ^ 40 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hS1 (by omega)) h_step_hyp_10188.prop_fld_548
  have h_step_hyp_55652 : sc.T ^ 4 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_le_hyp_1072
  have hCS : CoreArithmeticNs2082 ≤ S := by linarith [Nat.le_ceil CoreArithmeticNs2082]
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hM
  have h_card_hyp_100 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hcard
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.convex_measure_le_lem_1188
  have hM1 : 1 ≤ M := by rw [hM]; push_cast; exact one_le_mul_of_one_le_of_one_le h_card_hyp_100 hN1
  have h_step_hyp_29554 : M ≤ S * sc.T ^ (1 / 10 : ℝ) := by
    rw [hM]; push_cast
    exact mul_le_mul hF.card_le hF.exp_le_lem_612 (Nat.cast_nonneg _) (by linarith)
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have hnz : (sc.n : ℝ) ≤ z := h_step_hyp_10188.inj_le_lem_42
  have matrix_linear_exists_lem_1318 : 0 ≤ expDef_66 sc g := by unfold expDef_66; positivity
  have ht : expDef_66 sc g ≤ 2 * sc.n * g.β := by
    unfold expDef_66
    have := mul_le_mul_of_nonneg_left h_step_hyp_10188.exp_le_of_log_lem_10 (by positivity : (0 : ℝ) ≤ sc.n * g.β)
    linarith
  obtain ⟨h_step_hyp_42182, h1, h2⟩ := CoreArithmeticNs3498.log_sqrt_le_lem_32 h_riemann_zeta_ne_zero_hyp h_step_hyp_3496 hST hM1 h_step_hyp_29554 hR1 hRT
  have h4 := CoreArithmeticNs2396.polynomial_rings_prop_lem_648 (C := CoreArithmeticNs2082) (D := D) (h_step_hyp_58836 := h_step_hyp_58836) val_fld_4704 hCS h_riemann_zeta_ne_zero_hyp h_step_hyp_3496 hST h_step_hyp_55652 hM1 hn1 hnz matrix_linear_exists_lem_1318 ht
    h_le_hyp_4022 hL hW hε0 prop_fld_734 h_le_hyp_1724 ho h_step_hyp_62574 h_lt_hyp_922 h_step_hyp_32994 hR1 h_step_hyp_42182 h1
  have h_eq_hyp_1048 : wittSubspaceDef_406 CoreArithmeticNs2082 sc.T S M g.β sc.n z (expDef_66 sc g) L D W ε h_step_hyp_58836 h_step_hyp_13250 o R ≤
      D - W + M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) := h4
  refine ⟨h1, h2, ?_, h_eq_hyp_1048⟩
  set x : ℝ := sc.T ^ (1 / 10 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have h_ne_zero_hyp_1438 : x ^ 10 = sc.T := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have val_fld_1558 : S ^ 4 ≤ x := by
    refine (pow_le_pow_iff_left₀ (by positivity) hx0 (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
    rw [h_ne_zero_hyp_1438, ← pow_mul]; exact hST
  have h_le_hyp_5848 : (10 : ℝ) ^ 24 ≤ S ^ 4 := by
    calc (10 : ℝ) ^ 24 = ((10 : ℝ) ^ 6) ^ 4 := by norm_num
      _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hx1 : 21 ≤ x := by linarith
  have h_step_hyp_47926 : 20 * ε * sc.n * z ^ 2 + 9 / z ≤ 21 * S ^ 3 := by
    have matrix_linear_eq_lem_13028 : 9 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h_le_hyp_4200 : ε * sc.n * z ^ 2 ≤ S ^ 3 := by
      calc ε * sc.n * z ^ 2 ≤ 1 * z * z ^ 2 := by gcongr
        _ = z ^ 3 := by ring
        _ ≤ S ^ 3 := pow_le_pow_left₀ (by linarith) h_step_hyp_3496 3
    linarith [one_le_pow₀ (n := 3) hS1]
  have hMb : M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ sc.T := by
    calc M * (20 * ε * sc.n * z ^ 2 + 9 / z) ≤ (S * x) * (21 * S ^ 3) :=
          mul_le_mul h_step_hyp_29554 h_step_hyp_47926 (by positivity) (by positivity)
      _ = 21 * S ^ 4 * x := by ring
      _ ≤ x * x * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul hx1 val_fld_1558 (by positivity) hx0) hx0
      _ ≤ x ^ 10 := by
          have : x * x * x = x ^ 3 := by ring
          rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = sc.T := h_ne_zero_hyp_1438
  have hb := mul_le_mul_of_nonneg_left hMb h_ne_zero_hyp_1696.le
  have he : M * g.β * (20 * ε * sc.n * z ^ 2 + 9 / z) = g.β * (M * (20 * ε * sc.n * z ^ 2 + 9 / z)) := by ring
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1448.CoreArithmeticNs2848
