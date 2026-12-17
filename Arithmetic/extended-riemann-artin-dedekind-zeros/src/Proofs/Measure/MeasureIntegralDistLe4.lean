module

public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureDistNnreal8
public import Proofs.Measure.MeasureIntegralDistEq
public import Proofs.Measure.MeasurableMeasureIntegrable93
public import Proofs.Measure.MeasurableMeasureIntegrableLe31
public import Proofs.Measure.MeasureDistLogLe15
public import Proofs.Measure.MeasurableMeasureIntegrableEq50
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureFilterDistLe14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

variable {Γ : Type} [Fintype Γ]

private theorem integral_exp_le_of_prod_lem {N : ℕ} {u : Fin N → w.A.M.F} {R D c s : ℝ} (hu : ∀ i, IsRat w.d (u i) R D)
    (hn : ∀ i, aux_sym_2804 (u i) ≤ c)
    (h_step_54409 : ∫ t, Real.exp (s * t) ∂(aux_sym_4518 Finset.univ u).aux_decl_3 = ∏ i, ∫ t, Real.exp (s * t) ∂(u i).aux_decl_3)
    (hs : |s| * R ≤ 1) :
    ∫ t, Real.exp (s * t) ∂(aux_sym_4518 Finset.univ u).aux_decl_3 ≤ Real.exp (N * (s ^ 2 * c ^ 2)) := by
  have hm := aux_eq_lem_4943 w.A
  have aux_sym_3753 : ∀ i, ∫ t, Real.exp (s * t) ∂(u i).aux_decl_3 ≤ Real.exp (s ^ 2 * c ^ 2) := by
    intro i
    haveI := AuxNs3096.aux_lem_19987 hm (u i)
    refine AuxNs3096.integral_exp_le_lem_23 (AuxNs3096.aux_le_lem_7924 hm (hu i).range)
      (by rw [AuxNs3096.integral_eq_lem_53]; exact (hu i).mean) ?_ hs
    rw [← aux_sym_6440.integral_eq_lem_94]
    exact pow_le_pow_left₀ (aux_sym_6881 _) (hn i) 2
  rw [h_step_54409]
  calc ∏ i, ∫ t, Real.exp (s * t) ∂(u i).aux_decl_3 ≤ ∏ _i : Fin N, Real.exp (s ^ 2 * c ^ 2) :=
        Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun t => (Real.exp_pos _).le) fun i _ => aux_sym_3753 i
    _ = Real.exp (N * (s ^ 2 * c ^ 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]

set_option maxHeartbeats 800000 in
theorem log_sqrt_lem_5 {S S₁ δ : ℝ} (hr : AuxStruct74 S S₁ δ) {y : AuxStruct302 w Γ} {R D o ν : ℝ} {N : ℕ}
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : AuxNs243 y R D o) (hν : aux_sym_1607 y ≤ ν)
    (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    AuxNs243 (AuxStruct302.aux_decl_151 fun _ : Fin N => y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
      (N * D + S₁ ^ 5 * Real.log S) (Real.sqrt N * o + 1 / S₁) := by
  intro X₀ h_step_36059
  obtain ⟨X, hX, u, hu, hdu, h_step_13830, hrange, h_step_47938, hdist, h_step_54409⟩ := AuxNs3096.aux_sym_5050 h N X₀ h_step_36059
  refine aux_lem_8105 _ X hX ?_ X₀ h_step_36059
  have hm := aux_eq_lem_4943 w.A
  have hS := hr.fld_1307
  have hS₁ := hr.fld_2679
  have h_step_36512 := hr.fld_526
  have h_step_35064 := hr.fld_780
  have h_step_45509 : 0 < S₁ := by linarith
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_39859 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_step_45509]
    linarith [Real.exp_one_lt_d9]
  set B := aux_sym_4518 Finset.univ u with h_step_18648
  set Y := (AuxStruct302.aux_decl_151 fun _ : Fin N => y).Y X
  rcases Nat.eq_zero_or_pos N with aux_sym_6804 | h_step_7190
  ·
    subst aux_sym_6804
    have hB0 : B = 0 := by simp [h_step_18648, aux_sym_4518]
    refine ⟨B, ?_, ?_⟩
    · rw [hB0]
      exact (IsRat.aux_sym_256 w.aux_sym_8186).mono (by simp) (by simp; positivity)
    · have := hdist
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at this ⊢
      have : (0 : ℝ) ≤ 1 / S₁ := by positivity
      linarith
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast h_step_7190
  have h_step_28603 : 1 ≤ S₁ := by linarith
  have h_step_29422 : S₁ ≠ 0 := h_step_45509.ne'
  have h_step_53230 : (N : ℝ) ≠ 0 := by linarith
  have h_step_50534 : 1 ≤ Real.sqrt N := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hn1
  have h_step_49918 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have h_step_12408 : 0 ≤ R := (hu ⟨0, h_step_7190⟩).range.aux_le_lem_111 hm
  have h_step_6475 : 0 ≤ o := le_trans dist_nonneg (hdu ⟨0, h_step_7190⟩)
  have h_step_21363 : R ≤ Real.sqrt N := le_trans (le_abs_self R) (Real.abs_le_sqrt hN)
  set c := ν + o with hc
  have hnc : ∀ i, aux_sym_2804 (u i) ≤ c := fun i => by have := h_step_13830 i; linarith
  have hc1 : 0 < c + 1 := by linarith
  have hpos : 0 < Real.sqrt N * (c + 1) := mul_pos (by linarith) hc1
  set s : ℝ := 1 / (Real.sqrt N * (c + 1)) with h_step_2211
  have hs0 : 0 < s := by rw [h_step_2211]; exact one_div_pos.2 hpos
  have h_step_2664 : s * R ≤ 1 := by
    rw [h_step_2211, div_mul_eq_mul_div, one_mul, div_le_one hpos]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ Real.sqrt N by linarith) (show (0 : ℝ) ≤ c by linarith)]
  have hK : (N : ℝ) * (s ^ 2 * c ^ 2) ≤ 1 := by
    have h_step_38299 : (N : ℝ) * s ^ 2 = 1 / (c + 1) ^ 2 := by
      have h_step_40640 : c + 1 ≠ 0 := hc1.ne'
      rw [h_step_2211, div_pow, mul_pow, h_step_49918]
      field_simp
    calc (N : ℝ) * (s ^ 2 * c ^ 2) = c ^ 2 * (N * s ^ 2) := by ring
      _ = c ^ 2 / (c + 1) ^ 2 := by rw [h_step_38299]; ring
      _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
  have hp := integral_exp_le_of_prod_lem hu hnc (h_step_54409 s) (by rw [abs_of_pos hs0]; exact h_step_2664)
  have hq := integral_exp_le_of_prod_lem hu hnc (h_step_54409 (-s)) (by rw [abs_neg, abs_of_pos hs0]; exact h_step_2664)
  rw [neg_sq] at hq
  set T : ℝ := 9 * Real.sqrt N * (c + 1) * Real.log S₁ with h_step_53689
  have aux_sym_8200 : 1 ≤ Real.sqrt N * (c + 1) * Real.log S₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_50534 (by linarith)) h_step_39859
  have aux_sym_4786 : 0 ≤ T := by rw [h_step_53689]; linarith
  have h_step_53037 : s * T = 9 * Real.log S₁ := by
    rw [h_step_2211, h_step_53689, div_mul_eq_mul_div, one_mul, div_eq_iff hpos.ne']
    ring
  have h_step_23054 := AuxNs3096.dist_exp_le_of_integral_lem hm hrange hs0 hp hq T.toNNReal
  rw [Real.coe_toNNReal _ aux_sym_4786, h_step_53037] at h_step_23054
  have h_step_18018 : Real.exp (9 * Real.log S₁) = S₁ ^ 9 := by
    rw [show (9 : ℝ) * Real.log S₁ = ((9 : ℕ) : ℝ) * Real.log S₁ by norm_num, Real.exp_nat_mul,
      Real.exp_log h_step_45509]
  have h_step_2971 : Real.exp (N * (s ^ 2 * c ^ 2)) ≤ 3 :=
    le_trans (Real.exp_le_exp.2 hK) (by linarith [Real.exp_one_lt_d9])
  have h_step_42370 : (N : ℝ) * R ≤ S₁ ^ 2 := by
    have := mul_le_mul hN₁ hR h_step_12408 h_step_45509.le
    rw [sq]
    exact this
  have h_step_26616 : 0 ≤ (N : ℝ) * R := by positivity
  have h_step_14824 : 0 < S₁ ^ 9 := pow_pos h_step_45509 9
  set aux_sym_6854 := T.toNNReal with h_step_30236
  set ε := dist B (B.aux_decl_133 aux_sym_6854) with h_step_14735
  have hε2 : ε ^ 2 ≤ 6 / S₁ ^ 5 := by
    rw [Real.exp_neg, h_step_18018] at h_step_23054
    have hinv : 0 ≤ (S₁ ^ 9)⁻¹ := (inv_pos.2 h_step_14824).le
    calc ε ^ 2 ≤ (N * R) ^ 2 * (2 * Real.exp (N * (s ^ 2 * c ^ 2)) * (S₁ ^ 9)⁻¹) := h_step_23054
      _ ≤ (S₁ ^ 2) ^ 2 * (2 * 3 * (S₁ ^ 9)⁻¹) := by
          apply mul_le_mul (pow_le_pow_left₀ h_step_26616 h_step_42370 2) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) hinv
      _ = 6 / S₁ ^ 5 := by field_simp; ring
  have hε : ε ≤ 1 / (100 * S₁) := by
    have aux_sym_2439 : 0 ≤ 1 / (100 * S₁) := (one_div_pos.2 (by linarith)).le
    have aux_sym_5010 : 6 / S₁ ^ 5 ≤ (1 / (100 * S₁)) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (pow_pos h_step_45509 5) (by positivity)]
      have h3 : (6 * 10 ^ 4 : ℝ) ≤ S₁ ^ 3 := by
        have := le_self_pow₀ h_step_28603 (show 3 ≠ 0 by norm_num)
        linarith
      have h5 : S₁ ^ 5 = S₁ ^ 3 * S₁ ^ 2 := by ring
      rw [h5]
      nlinarith [mul_le_mul_of_nonneg_right h3 (pow_pos h_step_45509 2).le]
    by_contra hlt
    push_neg at hlt
    have h₁ := mul_self_lt_mul_self aux_sym_2439 hlt
    rw [← pow_two, ← pow_two] at h₁
    linarith
  obtain ⟨ω, hω⟩ := hr.aux_sym_7314
  have hΛ : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hω
  have h_step_48966 : D ≤ S := by
    rcases le_or_gt D 0 with hd | hd
    · linarith
    · have := mul_le_mul_of_nonneg_right hn1 hd.le
      linarith
  obtain ⟨v, aux_sym_6589, h_step_47838, -⟩ := aux_sym_9833.dist_log_le_of_finset_lem w.aux_sym_8186 ω hS (le_refl (1 / S))
    (by rw [div_le_one (by linarith)]; linarith) Finset.univ (by simp; linarith)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => by linarith) (fun _ _ => h_step_48966) hΛ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_6589
  have hz := IsRat.aux_decl_133 w.aux_sym_8186 aux_sym_6589 aux_sym_6854
  have d2 : dist (v.aux_decl_133 aux_sym_6854) (B.aux_decl_133 aux_sym_6854) ≤ 1 / S := by
    have := (aux_sym_6440.of_nnreal_lem_366 aux_sym_6854).dist_le_mul v B
    simp only [NNReal.coe_one, one_mul] at this
    linarith
  have h_step_27897 : |(v.aux_decl_133 aux_sym_6854).aux_sym_181| ≤ 1 / S + ε := by
    have h₁ := aux_sym_6440.dist_le_lem_339 hm (v.aux_decl_133 aux_sym_6854) B
    rw [h_step_47938, sub_zero] at h₁
    have h₂ := dist_triangle (v.aux_decl_133 aux_sym_6854) (B.aux_decl_133 aux_sym_6854) B
    rw [dist_comm (B.aux_decl_133 aux_sym_6854) B] at h₂
    linarith
  have d1 : dist (v.aux_decl_133 aux_sym_6854).aux_sym_2728 (v.aux_decl_133 aux_sym_6854) = |(v.aux_decl_133 aux_sym_6854).aux_sym_181| := by
    rw [dist_comm]
    exact AuxNs1028.AuxNs2793.dist_eq_lem_154 hm _
  have h_step_4953 : 100 * S₁ ≤ S := by
    have h₁ : 100 * S₁ ≤ S₁ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_45509.le
    have h₂ : S₁ ^ 2 ≤ S₁ ^ 8 := pow_le_pow_right₀ h_step_28603 (by norm_num)
    linarith
  have h_step_41095 : 1 / S ≤ 1 / (100 * S₁) := one_div_le_one_div_of_le (by linarith) h_step_4953
  have h_step_41736 : 1 / (100 * S₁) ≤ 1 / S₁ / 100 := by rw [div_div, mul_comm]
  have h_step_1022 : 1 / S₁ ≤ 1 := by rw [div_le_one h_step_45509]; linarith
  refine ⟨(v.aux_decl_133 aux_sym_6854).aux_sym_2728, hz.mono ?_ ?_, ?_⟩
  · rw [h_step_30236, Real.coe_toNNReal _ aux_sym_4786, h_step_53689]
    linarith
  · have hb : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) ≤ S₁ ^ 5 := by
      have h_step_20520 : (N : ℝ) * (N * R) ≤ S₁ * S₁ ^ 2 := mul_le_mul hN₁ h_step_42370 h_step_26616 h_step_45509.le
      have h_step_32488 : S₁ ≤ S₁ ^ 3 := le_self_pow₀ h_step_28603 (by norm_num)
      have h₀ : S₁ * S₁ ^ 2 = S₁ ^ 3 := by ring
      have h₁ : (N : ℝ) * (N * R + 1) ≤ 2 * S₁ ^ 3 := by
        have h₈ : (N : ℝ) * (N * R + 1) = N * (N * R) + N := by ring
        linarith only [h₈, h_step_20520, h₀, h_step_32488, hN₁]
      have hS2 : (4 * 10 ^ 5 : ℝ) ≤ S₁ ^ 2 := by
        have h₉ := le_self_pow₀ h_step_28603 (show 2 ≠ 0 by norm_num)
        linarith only [h₉, hS₁]
      have h₅ : S₁ ^ 5 = S₁ ^ 2 * S₁ ^ 3 := by ring
      have h₆ := mul_le_mul_of_nonneg_right hS2 (pow_pos h_step_45509 3).le
      have h₇ : 2 * 10 ^ 5 * (N : ℝ) * (N * R + 1) = 2 * 10 ^ 5 * (N * (N * R + 1)) := by ring
      rw [h₇, h₅]
      nlinarith only [h₁, h₆, pow_pos h_step_45509 3]
    have h₁₀ := mul_le_mul_of_nonneg_right hb h_step_39578
    linarith only [h₁₀]
  · have h₃ := dist_triangle4 (v.aux_decl_133 aux_sym_6854).aux_sym_2728 (v.aux_decl_133 aux_sym_6854) (B.aux_decl_133 aux_sym_6854) B
    have h₄ := dist_triangle (v.aux_decl_133 aux_sym_6854).aux_sym_2728 B Y
    rw [dist_comm (B.aux_decl_133 aux_sym_6854) B] at h₃
    linarith only [h₃, h₄, d1, d2, h_step_27897, hε, h_step_41095, h_step_41736, hdist, h_step_14735, (one_div_pos.2 h_step_45509).le]

end AuxNs207

end aux_sym_10207
