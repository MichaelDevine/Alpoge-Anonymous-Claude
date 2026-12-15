module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart4
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs966IntegralLe154
public import Proofs.ConvexMeasure.ConvexMeasureNs966Extend2
public import Proofs.MatrixLinear.ConvexMeasureNs966CoreArithmetic992
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

private theorem convex_measure_prop_lem_756 {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hT : (100 : ℝ) ≤ sc.T)
    (h_mem_hyp_3552 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_step_hyp_49496 σ : Type} [Fintype σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : ConvexMeasureNs1776 c' sc g e st m l L q₀ N Q H) :
    ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_mem_hyp_1064 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ val_fld_5822 hcc
  have h_step_hyp_61750 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_hyp_3552 hcc
  refine { h with convex_measure_le_lem_1188 := fun α => ?_, prop_fld_278 := fun α => ?_, prop_fld_720 := fun α => ?_, val_fld_5682 := fun π => ?_ }
  · have h1 := h.convex_measure_le_lem_1188 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.prop_fld_278 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.prop_fld_720 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.val_fld_5682 π
    have hH : 0 ≤ H := le_trans zero_le_one h.convex_measure_eq_zero_lem_708
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

private theorem matrix_linear_eq_lem_6056 {c : ℕ} (hc : 1 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (h_mem_hyp_3552 : Real.log (g.β * sc.T) ≤ Θ) (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    linarith
  have h_le_hyp_5008 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨h_le_hyp_13692, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.combinatorics_graph_le_lem_1604
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_le_lem_1052
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have val_fld_2938 : (1 : ℝ) ≤ sc.G := le_trans val_fld_5822 sc.polynomial_rings_le_lem_1844
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha val_fld_2938) val_fld_5822
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

private theorem convex_measure_le_lem_584 {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

private theorem convex_measure_prop_lem_270 {k σ S Dg sum_exists_of_lin_indep_lem ny h_step_hyp_58836 T h_step_hyp_1974 h_step_hyp_44266 Φ h_step_hyp_10594 M artinGaloisDef_1328 hi ϖ h_eq_hyp_2180 h_le_hyp_4254 : ℝ}
    (schemes_curves_mem_lem_272 : 1 ≤ k) (hσ : 1 ≤ σ) (hT : 0 < T) (val_fld_5822 : 1 ≤ T) (hM : 1 ≤ M) (h_le_hyp_14254 : 0 ≤ h_le_hyp_4254) (h_sqrt_le_hyp_26 : h_le_hyp_4254 ≤ M) (h_sqrt_le_hyp_54 : σ ≤ h_eq_hyp_2180)
    (hhi : 0 ≤ hi) (hϖ : 0 ≤ ϖ) (prop_fld_2202 : 0 ≤ artinGaloisDef_1328) (h_le_hyp_11928 : 0 ≤ h_step_hyp_1974) (h_le_hyp_5982 : 0 ≤ h_step_hyp_44266) (h_le_hyp_2356 : h_step_hyp_1974 ≤ Φ) (h_mem_hyp_398 : h_step_hyp_44266 ≤ Φ)
    (h_le_hyp_2018 : 1 ≤ Φ) (h_cont_hyp_42 : (14 * artinGaloisDef_1328 + 4) * Φ ≤ h_step_hyp_10594)
    (mvpoly_poly_ideal_exists_lem_42 : sum_exists_of_lin_indep_lem ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_step_hyp_44266 * M * (hi ^ 2 + M * k ^ 2 * h_eq_hyp_2180 + k ^ 2 * σ ^ 2 / T))
    (hcs : ny ≤ S + T⁻¹)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : k * σ * S - Dg - (artinGaloisDef_1328 * h_step_hyp_1974 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * h_le_hyp_4254) + k * σ * T⁻¹) ≤ h_step_hyp_58836) :
    sum_exists_of_lin_indep_lem + (k * σ) ^ 2 * ny - 2 * (k * σ) * h_step_hyp_58836 ≤
      h_step_hyp_10594 * M * (k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * h_eq_hyp_2180 + k ^ 2 * σ ^ 2 / T) := by
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have h_le_hyp_11494 : 0 ≤ σ := by linarith
  have hA : 0 ≤ k * σ := mul_nonneg core_arithmetic_exists_lem_758 h_le_hyp_11494
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h_step_hyp_7622 : 0 ≤ Φ := le_trans h_le_hyp_11928 h_le_hyp_2356
  have hb₁ : 0 ≤ k * hi * σ * ϖ := by positivity
  have hb₂ : 0 ≤ hi ^ 2 := sq_nonneg _
  have h_le_hyp_3068 : 0 ≤ h_eq_hyp_2180 := le_trans h_le_hyp_11494 h_sqrt_le_hyp_54
  have h_ideal_exists_hyp : 0 ≤ M * k ^ 2 * h_eq_hyp_2180 := by positivity
  have h_ne_zero_hyp_388 : 0 ≤ k ^ 2 * σ ^ 2 / T := by positivity
  have hT' : k ^ 2 * σ ^ 2 / T = (k * σ) ^ 2 * T⁻¹ := by rw [div_eq_mul_inv]; ring
  have h_le_hyp_1160 : k * σ * (k * σ * T⁻¹) = k ^ 2 * σ ^ 2 / T := by rw [hT']; ring
  obtain ⟨E, hE⟩ : ∃ E, E = artinGaloisDef_1328 * h_step_hyp_1974 * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_hyp_4254) := ⟨_, rfl⟩
  obtain ⟨PolynomialRingsNs606, val_fld_2138⟩ : ∃ PolynomialRingsNs606, PolynomialRingsNs606 = artinGaloisDef_1328 * h_step_hyp_1974 * ((k + 1) * (σ / T ^ 2) * h_le_hyp_4254) := ⟨_, rfl⟩
  have hsplit : artinGaloisDef_1328 * h_step_hyp_1974 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * h_le_hyp_4254) = E + PolynomialRingsNs606 := by rw [hE, val_fld_2138]; ring
  rw [hsplit] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have e1 : (k * σ) ^ 2 * ny ≤ (k * σ) ^ 2 * S + k ^ 2 * σ ^ 2 / T := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg (k * σ))
    rw [hT']
    linarith [this, show (k * σ) ^ 2 * (S + T⁻¹) = (k * σ) ^ 2 * S + (k * σ) ^ 2 * T⁻¹ by ring]
  have e2 : 2 * (k * σ) * (k * σ * S - Dg - (E + PolynomialRingsNs606 + k * σ * T⁻¹)) ≤ 2 * (k * σ) * h_step_hyp_58836 :=
    mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 (by positivity)
  have h_finrank_eq_hyp_16 : 2 * (k * σ) * (k * σ * S - Dg - (E + PolynomialRingsNs606 + k * σ * T⁻¹)) =
      2 * ((k * σ) ^ 2 * S) - 2 * (k * σ) * Dg - 2 * (k * σ) * E - 2 * (k * σ) * PolynomialRingsNs606 - 2 * (k ^ 2 * σ ^ 2 / T) := by
    rw [← h_le_hyp_1160]; ring
  have e0 : k ^ 2 * σ ^ 2 * S = (k * σ) ^ 2 * S := by ring
  have matrix_linear_eq_lem_8896 : 2 * k * σ * Dg = 2 * (k * σ) * Dg := by ring
  have h1 : sum_exists_of_lin_indep_lem + (k * σ) ^ 2 * ny - 2 * (k * σ) * h_step_hyp_58836 ≤
      h_step_hyp_44266 * M * (hi ^ 2 + M * k ^ 2 * h_eq_hyp_2180 + k ^ 2 * σ ^ 2 / T) + 3 * (k ^ 2 * σ ^ 2 / T) + 2 * (k * σ) * E +
        2 * (k * σ) * PolynomialRingsNs606 := by
    linarith
  have h2b : 2 * (k * σ) * PolynomialRingsNs606 ≤ 4 * artinGaloisDef_1328 * Φ * M * (k ^ 2 * σ ^ 2 / T) := by
    have h_step_hyp_53286 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_fld_5822
    have eT : σ / T ^ 2 = σ / T * T⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv, pow_two, mul_inv]; ring
    have hq : σ / T ^ 2 ≤ σ / T := by
      rw [eT]; exact mul_le_of_le_one_right (div_nonneg h_le_hyp_11494 hT.le) h_step_hyp_53286
    have f1 : (k + 1) * (σ / T ^ 2) * h_le_hyp_4254 ≤ (2 * k) * (σ / T) * M :=
      mul_le_mul (mul_le_mul (by linarith) hq (by positivity) (by positivity)) h_sqrt_le_hyp_26 h_le_hyp_14254 (by positivity)
    have f2 : k * σ * ((2 * k) * (σ / T) * M) = 2 * M * (k ^ 2 * σ ^ 2 / T) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have linear_recurrence_eq_lem_228 : 2 * (k * σ) * PolynomialRingsNs606 ≤ 2 * artinGaloisDef_1328 * h_step_hyp_1974 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by
      calc 2 * (k * σ) * PolynomialRingsNs606 = 2 * artinGaloisDef_1328 * h_step_hyp_1974 * (k * σ * ((k + 1) * (σ / T ^ 2) * h_le_hyp_4254)) := by rw [val_fld_2138]; ring
        _ ≤ 2 * artinGaloisDef_1328 * h_step_hyp_1974 * (k * σ * ((2 * k) * (σ / T) * M)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f1 hA) (by positivity)
        _ = 2 * artinGaloisDef_1328 * h_step_hyp_1974 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := by rw [f2]
    have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left h_le_hyp_2356 (by positivity : (0 : ℝ) ≤ 4 * artinGaloisDef_1328 * M * (k ^ 2 * σ ^ 2 / T))
    calc 2 * (k * σ) * PolynomialRingsNs606 ≤ 2 * artinGaloisDef_1328 * h_step_hyp_1974 * (2 * M * (k ^ 2 * σ ^ 2 / T)) := linear_recurrence_eq_lem_228
      _ = (4 * artinGaloisDef_1328 * M * (k ^ 2 * σ ^ 2 / T)) * h_step_hyp_1974 := by ring
      _ ≤ (4 * artinGaloisDef_1328 * M * (k ^ 2 * σ ^ 2 / T)) * Φ := linear_recurrence_eq_lem_836
      _ = 4 * artinGaloisDef_1328 * Φ * M * (k ^ 2 * σ ^ 2 / T) := by ring
  have h2 : 2 * (k * σ) * E ≤ 10 * artinGaloisDef_1328 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_eq_hyp_2180) := by
    have u1 : (k + 1) * 2 * h_le_hyp_4254 ≤ 4 * k * M := by
      have a1 : (k + 1) * 2 * h_le_hyp_4254 ≤ (2 * k) * 2 * h_le_hyp_4254 :=
        mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_14254
      have a2 : 4 * k * h_le_hyp_4254 ≤ 4 * k * M := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_26 (by linarith)
      linarith
    have core_arithmetic_eq_lem_20322 : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_hyp_4254) ≤
        M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_eq_hyp_2180) := by
      have v1 : k * σ * ((k + 1) * 2 * h_le_hyp_4254) ≤ k * σ * (4 * k * M) := mul_le_mul_of_nonneg_left u1 hA
      have v2 : M * (k ^ 2 * σ) ≤ M * (M * k ^ 2 * h_eq_hyp_2180) := by
        have abelianHeightsDef_260 : k ^ 2 * σ ≤ k ^ 2 * h_eq_hyp_2180 := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_54 (sq_nonneg k)
        have complexAnalyticDef_38 : k ^ 2 * h_eq_hyp_2180 ≤ M * (k ^ 2 * h_eq_hyp_2180) := le_mul_of_one_le_left (by positivity) hM
        have := le_trans abelianHeightsDef_260 complexAnalyticDef_38
        have := mul_le_mul_of_nonneg_left this prop_fld_1538
        linarith [show M * (M * (k ^ 2 * h_eq_hyp_2180)) = M * (M * k ^ 2 * h_eq_hyp_2180) by ring]
      have e : k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_hyp_4254) =
          M * (k * hi * σ * ϖ) + M * (k ^ 2 * σ) + k * σ * ((k + 1) * 2 * h_le_hyp_4254) := by ring
      have e' : k * σ * (4 * k * M) = 4 * (M * (k ^ 2 * σ)) := by ring
      linarith
    have wittMvpolyPolyDef_84 : 2 * (k * σ) * E = 2 * artinGaloisDef_1328 * h_step_hyp_1974 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_hyp_4254)) := by
      rw [hE]; ring
    have u4 : 2 * artinGaloisDef_1328 * h_step_hyp_1974 * (k * σ * (M * (hi * ϖ + k) + (k + 1) * 2 * h_le_hyp_4254)) ≤
        2 * artinGaloisDef_1328 * h_step_hyp_1974 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_eq_hyp_2180)) :=
      mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_20322 (by positivity)
    have h_lt_hyp_1872 : 2 * artinGaloisDef_1328 * h_step_hyp_1974 * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_eq_hyp_2180)) ≤
        2 * artinGaloisDef_1328 * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_eq_hyp_2180)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left h_le_hyp_2356 (by positivity)
    have h_eq_hyp_2792 : 2 * artinGaloisDef_1328 * Φ * (M * (k * hi * σ * ϖ) + 5 * M * (M * k ^ 2 * h_eq_hyp_2180)) ≤
        10 * artinGaloisDef_1328 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_eq_hyp_2180) := by
      have : 0 ≤ artinGaloisDef_1328 * Φ * M * (k * hi * σ * ϖ) := by positivity
      linarith
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * h_eq_hyp_2180 + k ^ 2 * σ ^ 2 / T := ⟨_, rfl⟩
  rw [← hB]
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h3 : h_step_hyp_44266 * M * (hi ^ 2 + M * k ^ 2 * h_eq_hyp_2180 + k ^ 2 * σ ^ 2 / T) ≤ Φ * M * B := by
    have : hi ^ 2 + M * k ^ 2 * h_eq_hyp_2180 + k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h' : h_step_hyp_44266 * M ≤ Φ * M := mul_le_mul_of_nonneg_right h_mem_hyp_398 prop_fld_1538
    calc h_step_hyp_44266 * M * (hi ^ 2 + M * k ^ 2 * h_eq_hyp_2180 + k ^ 2 * σ ^ 2 / T) ≤ h_step_hyp_44266 * M * B :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ Φ * M * B := mul_le_mul_of_nonneg_right h' hB0
  have h_le_hyp_4356 : 1 ≤ Φ * M := one_le_mul_of_one_le_of_one_le h_le_hyp_2018 hM
  have h4 : 3 * (k ^ 2 * σ ^ 2 / T) ≤ 3 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    have h'' : B ≤ Φ * M * B := le_mul_of_one_le_left hB0 h_le_hyp_4356
    linarith
  have h5 : 10 * artinGaloisDef_1328 * Φ * M * (k * hi * σ * ϖ + M * k ^ 2 * h_eq_hyp_2180) ≤ 10 * artinGaloisDef_1328 * Φ * M * B := by
    have h' : k * hi * σ * ϖ + M * k ^ 2 * h_eq_hyp_2180 ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right h_cont_hyp_42 (mul_nonneg prop_fld_1538 hB0)
  have core_arithmetic_eq_lem_18972 : h_step_hyp_10594 * M * B = h_step_hyp_10594 * (M * B) := by ring
  rw [core_arithmetic_eq_lem_18972]
  have h_step_hyp_40356 : 4 * artinGaloisDef_1328 * Φ * M * (k ^ 2 * σ ^ 2 / T) ≤ 4 * artinGaloisDef_1328 * Φ * M * B := by
    have h' : k ^ 2 * σ ^ 2 / T ≤ B := by rw [hB]; linarith
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  linarith [h1, h2, h2b, h3, h4, h5, h_step_hyp_40356, core_arithmetic_eq_lem_23628]

set_option maxHeartbeats 800000 in
theorem exact (hS : IsExpGaloisExistsPred) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      (∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, CoreArithmeticNs28 ℓ D.matrixLinearDef_38 v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T)) ∧
      ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
        dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))
            (((k : ℝ≥0) * σ') • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) ^ 2 ≤
          Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := convex_measure_le_lem_2718 hS 1
  obtain ⟨artinGaloisDef_1328, hL⟩ := convex_measure_le_lem_302 hS 1
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := convex_measure_le_lem_2336 hS 1
  obtain ⟨artinGaloisDef_324, hI⟩ := convex_measure_le_lem_1022 hS 1
  obtain ⟨cF, hF⟩ := ConvexMeasureNs966.convex_measure_le_lem_1528 hS
  obtain ⟨h_mem_hyp_3274, hO⟩ := ConvexMeasureNs966.coreArithmeticDef_992 hS
  refine ⟨mvpoly_poly_coeff_le_lem_92 + artinGaloisDef_1328 + mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + cF + h_mem_hyp_3274 + 100 * (artinGaloisDef_1328 + mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + 1) + 10, fun c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32
    lo hi hsupp h_step_hyp_60428 hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ hm hQ h_le_hyp_15186 hH h_mem_hyp_3552 J k ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 h_ne_zero_hyp_1974 σ' hσ1 h_le_hyp_11510 h_step_hyp_15642 hΛ Z IsConvexMeasureExistsPred82 D h_eq_hyp_986 h_le_hyp_866 hDz => ?_⟩
  have mvpoly_poly_supp_mem_lem_114 := matrix_linear_eq_lem_6056 (by omega) hR hσ1 h_mem_hyp_3552 h_le_hyp_15186 hΛ
  obtain ⟨h_le_hyp_13692, h_le_hyp_5008, h_mem_hyp_2608, h_le_hyp_2356, hn, h_le_hyp_4612⟩ := mvpoly_poly_supp_mem_lem_114
  have h_step_hyp_13540 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ h_le_hyp_5008 hc') hG
  have h_step_hyp_5052 : ∀ c' : ℕ, c' ≤ c → ConvexMeasureNs1776 c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    convex_measure_prop_lem_756 hc' h_le_hyp_13692 h_le_hyp_5008 h_mem_hyp_2608 h_closed_hyp_32
  have h_le_hyp_14146 : ∀ c' : ℕ, c' ≤ c → ConvexMeasureNs326 c' sc g := fun c' hc' => ConvexMeasureNs326.mono hc' hR
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) prop_fld_1940)
  have h_le_hyp_12786 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h_step_hyp_16530 (by norm_num)
  have h_le_hyp_15048 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans h_step_hyp_16530 h_le_hyp_11510)
  have h_lt_hyp_202 : 0 ≤ hi := le_trans h_le_hyp_15048.le hlh
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_2018 : (1 : ℝ) ≤ Θ ^ (cF + 2) := one_le_pow₀ (by linarith)
  have h_le_hyp_4922 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_le_hyp_4412 : Θ ^ cF ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_eq_hyp_7168 : ((100 * (artinGaloisDef_1328 + mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + 1) : ℕ) : ℝ) * Θ ^ (cF + 2) ≤ Θ ^ c :=
    convex_measure_le_lem_584 (by omega) h_le_hyp_2356
  have h_sqrt_le_hyp_26 : √(Fintype.card σ : ℝ) ≤ (Fintype.card σ : ℝ) := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h_step_hyp_32258 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ^ 2 ≤ sumDef_196 sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC mvpoly_poly_coeff_le_lem_92 le_rfl w sc g (h_le_hyp_14146 mvpoly_poly_coeff_le_lem_92 (by omega)) (h_step_hyp_13540 mvpoly_poly_coeff_le_lem_92 (by omega)) e st m l L q₀ N Q H
      (h_step_hyp_5052 mvpoly_poly_coeff_le_lem_92 (by omega)) J u hu).2.1 Z IsConvexMeasureExistsPred82
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  constructor
  · exact hO c (by omega) w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 lo hi hsupp h_step_hyp_60428 hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ hm hQ h_le_hyp_15186 hH h_mem_hyp_3552
      J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 h_ne_zero_hyp_1974 σ' hσ1 h_le_hyp_11510 h_step_hyp_15642 hΛ Z IsConvexMeasureExistsPred82 D h_eq_hyp_986 h_le_hyp_866 hDz
  · intro s hs h_sum_hyp_34
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL artinGaloisDef_1328 le_rfl w sc g (h_le_hyp_14146 artinGaloisDef_1328 (by omega)) (h_step_hyp_13540 artinGaloisDef_1328 (by omega)) e st m l L q₀ N Q H (h_step_hyp_5052 artinGaloisDef_1328 (by omega))
      lo hi hsupp h_step_hyp_60428 hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ hm hQ J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_step_hyp_15642 (h_le_hyp_4612 artinGaloisDef_1328 (by omega)) Z IsConvexMeasureExistsPred82 (2 + (σ' : ℝ) / sc.T ^ 2)
      (by positivity) s hs h_sum_hyp_34 D h_eq_hyp_986 hDz
    rw [pow_one] at polynomial_rings_le_of_mvpoly_poly_lem_152
    have hp : (((s : ℚ), (1 : ℚ)) : ℚ × ℚ) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have mvpoly_poly_ideal_exists_lem_42 := hF cF le_rfl w sc g (h_le_hyp_14146 cF (by omega)) (h_step_hyp_13540 cF (by omega)) e st m l L q₀ N Q H
      (h_step_hyp_5052 cF (by omega)) lo hi hsupp h_step_hyp_60428 hlh Θ hm hQ h_le_hyp_15186 h_mem_hyp_3552 J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 (fun u => (h_ne_zero_hyp_1974 u).1) σ' hσ1 h_le_hyp_11510
      h_step_hyp_15642 (h_le_hyp_4612 cF (by omega)) Z IsConvexMeasureExistsPred82 D h_eq_hyp_986 h_le_hyp_866 hDz _ hp
    have hcs := h_step_hyp_32258 s hs
    rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_5064]
    push_cast
    have hK : (14 * (artinGaloisDef_1328 : ℝ) + 4) * Θ ^ (cF + 2) ≤ Θ ^ c := by
      refine le_trans ?_ h_eq_hyp_7168
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast
      have : (0 : ℝ) ≤ mvpoly_poly_eq_lem_1628 := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ artinGaloisDef_324 := Nat.cast_nonneg _
      linarith
    refine le_trans (le_of_eq ?_) (convex_measure_prop_lem_270 schemes_curves_mem_lem_272 h_step_hyp_16530 (by linarith) (by linarith) hM1 (Real.sqrt_nonneg _) h_sqrt_le_hyp_26 h_le_hyp_12786 h_lt_hyp_202 (Real.sqrt_nonneg _)
      (Nat.cast_nonneg artinGaloisDef_1328) (by positivity) (by positivity) h_le_hyp_4922 h_le_hyp_4412 h_le_hyp_2018 hK mvpoly_poly_ideal_exists_lem_42 hcs polynomial_rings_le_of_mvpoly_poly_lem_152)
    ring

end ArtinDedekindLSeries.PolynomialRingsNs34
