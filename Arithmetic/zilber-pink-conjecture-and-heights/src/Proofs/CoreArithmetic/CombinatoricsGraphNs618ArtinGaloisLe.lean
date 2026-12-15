module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618Trunc

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem CoreArithmeticNs3364.artin_galois_le_lem_2418 (sc : CoreArithmeticNs3364) : 0 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h2 := (sc.computable_exists_lem_38 P hP).2
  have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

namespace CoreArithmeticNs884

theorem MatrixLinearNs364.mono {L : CoreArithmeticNs884} {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {Lp : ℕ} {t : TowerConstants g Lp}
    {G₀ e₀ ε₀ : ℝ} (h : L.MatrixLinearNs364 c' sc g t G₀ e₀ ε₀) : L.MatrixLinearNs364 c sc g t G₀ e₀ ε₀ := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ val_fld_5822 hcc
  obtain ⟨⟨he, hτ⟩, hK, matrix_linear_eq_lem_5150, hβ, hlo, hΛ, hfl, h_step_hyp_14172, hY⟩ := h.exp_eventually_lem_18
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hβ
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := by nlinarith
  have h_exists_hyp_204 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_hyp_3552 hcc
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6
  refine { h with
    exp_eventually_lem_18 := ⟨⟨le_trans he hinv, hτ⟩, hK, matrix_linear_eq_lem_5150, le_trans deriv_coeff_nat_deg_le_lem_6 hβ, le_trans h_exists_hyp_204 hlo, le_trans h_exists_hyp_204 hΛ, hfl,
      ?_, hY⟩
    card_le_fld_26 := le_trans deriv_coeff_nat_deg_le_lem_6 h.card_le_fld_26
    prop_fld_1504 := le_trans (mul_le_mul_of_nonneg_left h_exists_hyp_204 (pow_nonneg sc.artin_galois_le_lem_2418 _)) h.prop_fld_1504 }
  intro P hP
  obtain ⟨h1, h2⟩ := h_step_hyp_14172 P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end CoreArithmeticNs884
end AnalyticZeroFree
