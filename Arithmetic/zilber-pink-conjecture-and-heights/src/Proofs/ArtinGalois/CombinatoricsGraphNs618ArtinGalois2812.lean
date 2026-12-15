module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart15

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_2812 (c₂ cF : ℕ) (hc₂ : 1 ≤ c₂) : ∃ c₀ : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    w.ArtinGaloisNs1530 c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : CoreArithmeticNs3364, IsArtinGaloisLePred184 w sc sc₂ g c₂ cF := by
  obtain ⟨c, hc⟩ := artin_galois_le_of_galois_lem L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  refine ⟨c, fun w sc g hR hη => ?_⟩
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, h_mem_hyp_2884, h_step_hyp_34098, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have h_step_hyp_49958 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.artin_galois_le_lem_1846]
  have h_lt_hyp_1564 : 0 < sc'.T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ {a b : ℕ}, a ≤ b → sc'.T ^ a ≤ sc'.T ^ b := fun h => pow_le_pow_right₀ h_step_hyp_49958 h
  have hinv : ∀ {a b : ℕ}, a ≤ b → (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    fun h => inv_anti₀ (by positivity) (deriv_coeff_nat_deg_le_lem_6 h)
  have h_ne_zero_hyp_712 : 0 ≤ sc'.G := by linarith [sc'.polynomial_rings_le_lem_1844]
  have h_mem_hyp_2916 : sc'.T ^ (4 * c₂ + 54 + cF) ≤ g.β := hR'.2.1.2.2.1
  obtain ⟨⟨-, -, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩, h_step_hyp_55688, prop_fld_2202⟩ :=
    CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w hR'.2 h_step_hyp_49958 (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, ⟨hK, h_le_hyp_7728, -⟩⟩ := hR.1
  let sc₂ : CoreArithmeticNs3364 :=
    { sc' with
      e := (sc'.T ^ c₂)⁻¹
      polynomial_rings_lt_lem_40 := by positivity
      tot_deg_le_lem_36 := by
        rw [one_div]
        simpa using hinv (a := 1) (b := c₂) hc₂
      prop_fld_2020 := by
        calc sc'.τ ≤ (sc'.T ^ (4 * c₂ + 54 + cF))⁻¹ := h_step_hyp_34098
          _ ≤ (sc'.T ^ ((c₂ + 1) * 4))⁻¹ := hinv (by omega)
          _ = ((sc'.T ^ c₂)⁻¹ / sc'.T) ^ 4 := by
            rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      prop_fld_1558 := by
        refine le_trans ?_ sc'.prop_fld_1558
        refine pow_le_pow_left₀ (div_nonneg h_ne_zero_hyp_712 (by positivity)) ?_ 20
        exact div_le_div_of_nonneg_left h_ne_zero_hyp_712 sc'.polynomial_rings_lt_lem_40 (he ▸ hinv (by omega)) }
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_log_le_hyp_998 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_height_hyp_12 : Real.log sc.T ≤ sc.T := (Real.log_le_sub_one_of_pos h_lt_hyp_1728).trans (by linarith)
  have h_lt_hyp_260 := g.val_fld_6058
  have h_le_hyp_12562 := g.prop_fld_1322
  have h_le_hyp_3008 : g.η⁻¹ ≤ sc.T := (inv_le_comm₀ h_lt_hyp_1728 h_lt_hyp_260).1 hη
  have hm1 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) < Real.log sc.T / g.η + 1 :=
    Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_998 h_lt_hyp_260.le)
  have log_height_le_lem_26 : Real.log sc.T / g.η ≤ sc.T * sc.T := by
    rw [div_eq_mul_inv]
    exact mul_le_mul h_log_height_hyp_12 h_le_hyp_3008 (inv_nonneg.2 h_lt_hyp_260.le) h_lt_hyp_1728.le
  have h_step_hyp_26958 : ((coreArithmeticDef_1476 g sc.T).K : ℝ) = (g.K : ℝ) + (⌈Real.log sc.T / g.η⌉₊ : ℝ) := by
    simp [coreArithmeticDef_1476]
  have h_le_hyp_14986 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_eq_hyp_5634 : ((coreArithmeticDef_1476 g sc.T).K : ℝ) ≤ sc'.T := by
    rw [h_step_hyp_26958, hT]
    have : sc.T + sc.T * sc.T + 1 ≤ sc.T ^ 3 := by nlinarith
    linarith
  have h_exp_hyp_88 : Real.exp ((coreArithmeticDef_1476 g sc.T).K * (coreArithmeticDef_1476 g sc.T).η) ≤ sc'.T := by
    have val_fld_128 : (coreArithmeticDef_1476 g sc.T).η = g.η := rfl
    rw [h_step_hyp_26958, val_fld_128, hT, add_mul, Real.exp_add]
    have h_le_hyp_3248 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η ≤ Real.log sc.T + g.η := by
      have := mul_le_mul_of_nonneg_right hm1.le h_lt_hyp_260.le
      rwa [add_mul, div_mul_cancel₀ _ h_lt_hyp_260.ne', one_mul] at this
    have hE : Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ 3 * sc.T := by
      calc Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ Real.exp (Real.log sc.T + g.η) :=
            Real.exp_le_exp.2 h_le_hyp_3248
        _ = sc.T * Real.exp g.η := by rw [Real.exp_add, Real.exp_log h_lt_hyp_1728]
        _ ≤ sc.T * 3 := by
            gcongr
            calc Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
              _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ = 3 * sc.T := by ring
    calc Real.exp (g.K * g.η) * Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ sc.T * (3 * sc.T) :=
          mul_le_mul h_le_hyp_7728 hE (Real.exp_pos _).le h_lt_hyp_1728.le
      _ ≤ sc.T ^ 3 := by nlinarith
      _ ≤ sc.T ^ 30 := h_le_hyp_14986
  have h_step_hyp_40918 : ArtinGaloisNs1314 c₂ sc₂ (coreArithmeticDef_1476 g sc.T) sc₂.T := ⟨h_eq_hyp_5634, h_exp_hyp_88, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ h_step_hyp_49958).trans h_mem_hyp_2916
  have h_mem_hyp_3552 : 1 ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 h_step_hyp_49958
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, h_mem_hyp_2884, h_step_hyp_34098.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (deriv_coeff_nat_deg_le_lem_6 (by omega)) h_ne_zero_hyp_1506).trans hG,
    (pow_le_pow_right₀ h_mem_hyp_3552 (by omega)).trans hFG, ?_⟩
  exact ⟨⟨⟨le_rfl, h_mem_hyp_2884⟩, h_step_hyp_40918⟩, h_step_hyp_40918, h_step_hyp_55688, prop_fld_2202⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
