module
public import Proofs.ArtinGalois.ExplicitConstantsFormArtinGaloisLe
public import Proofs.CoreArithmetic.SumProductSum614
public import Proofs.CoreArithmetic.SumProductKernelCoreArithmetic252
public import Proofs.CoreArithmetic.SumProductLogSqrtLe

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset Real

private lemma log_exp_le_lem_62 (ε : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) :
    ε ^ 2 * Real.exp (-22 / ε) / 100 * (1 - Real.log (ε ^ 2 * Real.exp (-22 / ε) / 100)) +
        ε ^ 2 * Real.exp (-22 / ε) / 100 * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) := by
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have matrix_linear_eq_lem_5150 : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have h_lt_hyp_1132 : 0 < κ := by positivity
  have h_log_hyp_390 : Real.log κ = 2 * Real.log ε + -22 / ε - Real.log 100 := by
    rw [hκ, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) matrix_linear_eq_lem_5150.ne',
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h_step_hyp_23916 : 1 - ε⁻¹ ≤ Real.log ε := Real.one_sub_inv_le_log_of_pos hε
  have h_le_hyp_11280 : Real.log 100 ≤ 7 * Real.log 2 := by
    have h7 : (7 : ℝ) * Real.log 2 = Real.log (2 ^ 7) := by
      rw [Real.log_pow]
      norm_num
    rw [h7]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have h2 := Real.log_two_lt_d9
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 prop_fld_734
  have hbound : 1 - Real.log κ + Real.log 2 ≤ 31 * ε⁻¹ := by
    rw [h_log_hyp_390]
    have : (-22 : ℝ) / ε = -22 * ε⁻¹ := by ring
    rw [this]
    nlinarith
  have hmono : Real.exp (-22 / ε) ≤ Real.exp (-21 / ε) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hε.le)
  have heq : κ * (31 * ε⁻¹) = 31 / 100 * ε * Real.exp (-22 / ε) := by
    rw [hκ]
    field_simp
  calc κ * (1 - Real.log κ) + κ * Real.log 2 = κ * (1 - Real.log κ + Real.log 2) := by ring
    _ ≤ κ * (31 * ε⁻¹) := mul_le_mul_of_nonneg_left hbound h_lt_hyp_1132.le
    _ = 31 / 100 * ε * Real.exp (-22 / ε) := heq
    _ ≤ ε / 2 * Real.exp (-21 / ε) := by nlinarith [Real.exp_pos (-21 / ε)]

theorem exp_prop_lem_20 (ε : ℝ) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) :
    IsAbelianHeightsNePred8 ε (ε ^ 2 * Real.exp (-22 / ε) / 100) := by
  have h_step_hyp_12804 : IsExpLePred2 := core_arithmetic_eq_lem_5002 core_arithmetic_le_lem_932
  have h_step_hyp_1820 : IsLogSqrtNePred := core_arithmetic_eq_lem_23506 core_arithmetic_le_lem_932
  unfold IsAbelianHeightsNePred8
  set κ : ℝ := ε ^ 2 * Real.exp (-22 / ε) / 100 with hκ
  have matrix_linear_eq_lem_5150 : 0 < Real.exp (-22 / ε) := Real.exp_pos _
  have h_exp_le_hyp_80 : Real.exp (-22 / ε) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < 22 / ε := by positivity
    rw [neg_div]
    linarith)
  have h_lt_hyp_1132 : 0 < κ := by positivity
  have h_le_hyp_8750 : κ ≤ ε ^ 2 / 100 := by
    rw [hκ]
    nlinarith [sq_nonneg ε]
  have h_le_hyp_1802 : κ ≤ 1 / 4 := by nlinarith
  have h_le_hyp_15132 : Real.sqrt κ ≤ ε / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_step_hyp_19802
  by_cases hH : μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be < Real.exp (-21 / ε)
  · exact h_step_hyp_12804 ε hε prop_fld_734 μ₁ μ₂ x al y be W h₁ h₂ hW hH
  · push Not at hH
    have hL := h_step_hyp_1820 κ h_lt_hyp_1132 h_le_hyp_1802 μ₁ μ₂ x al y be W h₁ h₂ hW h_step_hyp_19802
    have hT : κ * (1 - Real.log κ) + κ * Real.log 2 ≤ ε / 2 * Real.exp (-21 / ε) :=
      log_exp_le_lem_62 ε hε prop_fld_734
    have h_norm_lt_hyp_74 : 0 ≤ μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be := le_trans (Real.exp_pos _).le hH
    have hS : Real.sqrt κ * (μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be) ≤
        ε / 2 * (μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be) :=
      mul_le_mul_of_nonneg_right h_le_hyp_15132 h_norm_lt_hyp_74
    have hE : ε / 2 * Real.exp (-21 / ε) ≤ ε / 2 * (μ₁.abelianHeightsDef_846 x al + μ₂.abelianHeightsDef_846 y be) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    linarith


theorem exp_le_lem_440 {ε κ κ' : ℝ} (h : IsAbelianHeightsNePred8 ε κ) (hκ : κ' ≤ κ) : IsAbelianHeightsNePred8 ε κ' := by
  intro Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_step_hyp_19802
  exact h μ₁ μ₂ x al y be W h₁ h₂ hW (h_step_hyp_19802.trans hκ)

theorem exp_le_lem_222 (s : ℕ) (ε : ℝ) (prop_fld_734 : ε ≤ 1) (h_lt_hyp_750 : 1 ≤ ε * s) :
    1 / (2 : ℝ) ^ (50 * s) ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hε0 : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hs1 : (1 : ℝ) ≤ s := by nlinarith
  have hinv : 1 / (s : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
  have matrix_linear_eq_lem_5150 : 1 / (2 : ℝ) ^ (32 * s) ≤ Real.exp (-22 / ε) := by
    have e : (1 : ℝ) / 2 ^ (32 * s) = Real.exp (-(((32 * s : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
    rw [e, Real.exp_le_exp]
    have h1 : 1 / ε ≤ s := by rw [div_le_iff₀ hε0]; linarith
    have h2 : -22 / ε = -22 * (1 / ε) := by ring
    rw [h2]
    push_cast
    nlinarith
  have log_height_abs_le_lem : 100 * s ^ 2 ≤ 2 ^ (18 * s) := by
    have h1 : s ^ 2 ≤ 2 ^ (2 * s) := by
      rw [pow_mul', pow_two, pow_two]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    have h_le_hyp_15174 : 1 ≤ s := by exact_mod_cast hs1
    calc 100 * s ^ 2 ≤ 2 ^ 7 * 2 ^ (2 * s) := Nat.mul_le_mul (by norm_num) h1
      _ = 2 ^ (7 + 2 * s) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (18 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_eq_hyp_6764 : 100 * (s : ℝ) ^ 2 ≤ 2 ^ (18 * s) := by exact_mod_cast log_height_abs_le_lem
  have hsq : 1 / (s : ℝ) ^ 2 ≤ ε ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  calc 1 / (2 : ℝ) ^ (50 * s) = 1 / (2 ^ (18 * s) * 2 ^ (32 * s)) := by
        rw [← pow_add]; ring_nf
    _ ≤ 1 / (100 * (s : ℝ) ^ 2 * 2 ^ (32 * s)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right h_eq_hyp_6764 (by positivity))
    _ = 1 / (s : ℝ) ^ 2 * (1 / 2 ^ (32 * s)) / 100 := by field_simp
    _ ≤ ε ^ 2 * Real.exp (-22 / ε) / 100 := by gcongr

theorem core_arithmetic_lt_lem_344 : IsArtinGaloisLePred140 := by
  intro s ε prop_fld_734 h_lt_hyp_750
  have hε0 : 0 < ε := by
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  exact @exp_le_lem_440 ε _ _ (exp_prop_lem_20 ε hε0 prop_fld_734) (exp_le_lem_222 s ε prop_fld_734 h_lt_hyp_750)

end Corollaries.SumProduct.ExplicitConstantsForm
