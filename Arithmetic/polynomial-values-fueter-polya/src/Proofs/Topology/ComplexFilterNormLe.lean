module
public import Proofs.Topology.ComplexEventuallyFilterLe2
public import Proofs.Topology.ComplexFilterNormLe2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma aux_le_lem_9894 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  nlinarith

private lemma exp_le_lem_165 : (108000 : ℝ) ≤ Real.exp 100 := by
  have h_step_27729 : (26 : ℝ) ≤ Real.exp 25 := by linarith [Real.add_one_le_exp (25 : ℝ)]
  have aux_sym_755 : Real.exp 100 = Real.exp 25 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [aux_sym_755]
  calc (108000 : ℝ) ≤ 26 ^ 4 := by norm_num
    _ ≤ Real.exp 25 ^ 4 := pow_le_pow_left₀ (by norm_num) h_step_27729 4

private lemma norm_eq_lem_105 (τ : ℍ) :
    ‖aux_sym_10519 τ‖ = ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ := by
  rw [aux_sym_10519, norm_div, norm_pow]

private lemma norm_exp_le_lem_2 (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖aux_sym_10519 τ‖ ≤ Real.exp (2 * π * τ.im + 100) := by
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := norm_le_lem_171 τ hτ
  rw [hinv] at hD
  have hE := norm_le_lem_82 τ hτ
  have aux_sym_3652 : ‖ModularForm.E₄ τ‖ ^ 3 ≤ 30 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hE 3
  have hpos : 0 < e⁻¹ / 4 := by positivity
  rw [norm_eq_lem_105, Real.exp_add, ← he]
  calc ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖
      ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (e⁻¹ / 4) :=
        div_le_div_of_nonneg_left (by positivity) hpos hD
    _ ≤ 30 ^ 3 / (e⁻¹ / 4) := div_le_div_of_nonneg_right aux_sym_3652 hpos.le
    _ = 108000 * e := by field_simp; norm_num
    _ ≤ Real.exp 100 * e := mul_le_mul_of_nonneg_right exp_le_lem_165 he0.le
    _ = e * Real.exp 100 := mul_comm _ _

private lemma norm_exp_le_lem_30 (τ : ℍ) (hτ : 2 ≤ τ.im) :
    Real.exp (2 * π * τ.im - 100) ≤ ‖aux_sym_10519 τ‖ := by
  have hτ' : 1 / 2 ≤ τ.im := by linarith
  set e := Real.exp (2 * π * τ.im) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (-2 * π * τ.im) = e⁻¹ := by
    rw [he, ← Real.exp_neg]; ring_nf
  have hD := norm_exp_le_lem_25 τ hτ'
  rw [hinv] at hD
  have h_step_19598 : 0 < ‖ModularForm.discriminant τ‖ := by
    have := norm_le_lem_171 τ hτ'
    exact lt_of_lt_of_le (by positivity) this
  have hE : 1 / 2 ≤ ‖ModularForm.E₄ τ‖ := by
    have h1 := norm_le_lem_56 τ hτ
    have h2 := norm_sub_norm_le (1 : ℂ) (ModularForm.E₄ τ)
    rw [norm_sub_rev] at h2
    simp only [norm_one] at h2
    linarith
  have aux_sym_3652 : (1 / 2 : ℝ) ^ 3 ≤ ‖ModularForm.E₄ τ‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hE 3
  have h_step_40367 : (32 : ℝ) ≤ Real.exp 100 := le_trans (by norm_num) exp_le_lem_165
  rw [norm_eq_lem_105, Real.exp_sub, ← he]
  calc e / Real.exp 100 ≤ e / 32 := div_le_div_of_nonneg_left he0.le (by norm_num) h_step_40367
    _ = (1 / 2) ^ 3 / (4 * e⁻¹) := by field_simp; norm_num
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / (4 * e⁻¹) := div_le_div_of_nonneg_right aux_sym_3652 (by positivity)
    _ ≤ ‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖ :=
        div_le_div_of_nonneg_left (by positivity) h_step_19598 hD

theorem aux_lem_20320 : normLogDef_3 := by
  intro τ hτ
  have hy := aux_le_lem_9894 hτ
  have hpi := Real.pi_pos
  have h_step_50108 := Real.pi_le_four
  have hnn : 0 ≤ log⁺ ‖aux_sym_10519 τ‖ := Real.posLog_nonneg
  rw [abs_le]
  constructor
  ·
    rcases lt_or_ge τ.im 2 with h2 | h2
    · nlinarith
    · have aux_sym_8976 := norm_exp_le_lem_30 τ h2
      have h_step_32107 : 0 < ‖aux_sym_10519 τ‖ := lt_of_lt_of_le (Real.exp_pos _) aux_sym_8976
      have aux_sym_5417 : 2 * π * τ.im - 100 ≤ Real.log ‖aux_sym_10519 τ‖ := by
        rw [← Real.log_exp (2 * π * τ.im - 100)]
        exact Real.log_le_log (Real.exp_pos _) aux_sym_8976
      have : Real.log ‖aux_sym_10519 τ‖ ≤ log⁺ ‖aux_sym_10519 τ‖ := by
        rw [Real.posLog_apply]; exact le_max_right _ _
      linarith
  ·
    have aux_sym_10764 := norm_exp_le_lem_2 τ hy
    have aux_sym_5417 : Real.log ‖aux_sym_10519 τ‖ ≤ 2 * π * τ.im + 100 := by
      rcases (norm_nonneg (aux_sym_10519 τ)).eq_or_lt with h0 | h0
      · rw [← h0, Real.log_zero]; nlinarith
      · rw [← Real.log_exp (2 * π * τ.im + 100)]
        exact Real.log_le_log h0 aux_sym_10764
    have : log⁺ ‖aux_sym_10519 τ‖ ≤ 2 * π * τ.im + 100 := by
      rw [Real.posLog_apply]
      exact max_le (by nlinarith) aux_sym_5417
    linarith

end AuxNs3019
