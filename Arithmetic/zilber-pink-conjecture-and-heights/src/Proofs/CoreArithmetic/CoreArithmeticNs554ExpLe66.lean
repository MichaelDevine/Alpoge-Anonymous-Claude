import Mathlib
import Proofs.AbelianHeights.ADefsMatrixLinearNs104
import Proofs.CoreArithmetic.CoreArithmeticNs554CoreArithmeticEq
import Proofs.PolynomialRings.CoreArithmeticNs554NormExists136
import Proofs.CoreArithmetic.CoreArithmeticNs4012CoreArithmeticEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs4012MatrixLinearMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554

open AbelianHeightsNs446.MatrixLinearNs1640

theorem exp_le_lem_66 (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (x : ℝ) (hx : x ≤ 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23) :
    x ≤ Real.exp (A.rho ℓ) := by
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h := Real.pow_div_factorial_le_exp (A.rho ℓ) (by unfold A.rho; positivity) 20
  have hf : ((Nat.factorial 20 : ℕ) : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [hf, A.rho] at h
  have h_le_hyp_4630 : (46000 : ℝ) ^ 17 ≤ (ℓ : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
  have h23 : 0 ≤ (ℓ : ℝ) ^ 23 := by positivity
  have e : ((ℓ : ℝ) ^ 2) ^ 20 = (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 := by ring
  rw [e] at h
  have : 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 ≤ (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 / 2432902008176640000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h_le_hyp_4630 h23
    nlinarith
  unfold A.rho
  linarith

theorem exp_le_lem_592 (ℓ n1 : ℕ) (hℓ : 46000 ≤ ℓ) (hlo : 2 * A.rho ℓ * CoreArithmeticNs1994 ℓ / A.abelianHeightsDef_498 ℓ ≤ n1)
    (hhi : (n1 : ℝ) ≤ 3 * A.rho ℓ * CoreArithmeticNs1994 ℓ / A.abelianHeightsDef_498 ℓ) :
    5 * ((2 * CoreArithmeticNs1994 ℓ : ℕ) : ℝ) * (24 * n1 * A.expDef_4 ℓ + 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ *
      Real.exp (Real.pi * n1 * A.abelianHeightsDef_498 ℓ)) / Real.sinh (Real.pi * n1 * A.abelianHeightsDef_498 ℓ)) +
      4 * A.MatrixLinearNs328 ℓ * A.core_arithmetic_le_lem_14 ℓ ^ (2 * CoreArithmeticNs1994 ℓ) ≤ Real.exp (-(14 / 10 * A.rho ℓ * CoreArithmeticNs1994 ℓ)) := by
  have h_le_hyp_13276 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [core_arithmetic_eq_lem_13492 ℓ h_le_hyp_13276] at hhi
  have hY : 0 < A.abelianHeightsDef_498 ℓ := by unfold A.abelianHeightsDef_498; positivity
  set q := A.rho ℓ * CoreArithmeticNs1994 ℓ with hq
  have h_step_hyp_14030 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := core_arithmetic_eq_lem_684 ℓ
  have polynomial_rings_eq_lem_1442 : 0 ≤ q := by rw [h_step_hyp_14030]; positivity
  have h_le_hyp_6496 : 2 * q ≤ n1 * A.abelianHeightsDef_498 ℓ := by
    have := (div_le_iff₀ hY).mp hlo
    rw [hq]; linarith
  set x := Real.pi * n1 * A.abelianHeightsDef_498 ℓ with hx
  have hx2 : 2 * Real.pi * q ≤ x := by
    rw [hx, mul_assoc]
    nlinarith [Real.pi_pos]
  have polynomial_rings_eq_lem_774 : 1 ≤ q := by
    rw [h_step_hyp_14030]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hS : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS0 : 0 < Real.sinh x := by linarith [Real.exp_pos x]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hε : A.expDef_4 ℓ = Real.exp (-(3 * q)) := by rw [A.expDef_4, hq]; ring_nf
  have h_exp_hyp_50 : A.MatrixLinearNs328 ℓ * Real.exp (-x) ≤ Real.exp (-(3 * q)) := by
    rw [A.MatrixLinearNs328, ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith [Real.pi_gt_three]
  have val_fld_2826 : 24 * n1 * A.expDef_4 ℓ + 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ * Real.exp x) / Real.sinh x ≤
      (72 * n1 + 48) * Real.exp (-(3 * q)) := by
    have hinv : 1 / Real.sinh x ≤ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ hS0, Real.exp_neg]
      have : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
      nlinarith [Real.exp_pos x, inv_pos.mpr (Real.exp_pos x)]
    have hnum : 0 ≤ 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ * Real.exp x) := by
      have : 0 < A.MatrixLinearNs328 ℓ := Real.exp_pos _
      have : 0 < A.expDef_4 ℓ := Real.exp_pos _
      positivity
    have h1 : 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ * Real.exp x) / Real.sinh x ≤
        12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ * Real.exp x) * (4 * Real.exp (-x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv hnum
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have e : 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ * Real.exp x) * (4 * Real.exp (-x)) =
        48 * (A.MatrixLinearNs328 ℓ * Real.exp (-x)) + 48 * n1 * A.expDef_4 ℓ * (Real.exp x * Real.exp (-x)) := by ring
    rw [e, h2] at h1
    rw [hε] at h1 ⊢
    nlinarith [Real.exp_pos (-(3 * q))]
  have hMr : A.MatrixLinearNs328 ℓ * A.core_arithmetic_le_lem_14 ℓ ^ (2 * CoreArithmeticNs1994 ℓ) = Real.exp (-(15 / 10 * q)) := by
    rw [A.MatrixLinearNs328, A.core_arithmetic_le_lem_14, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hq]
    push_cast
    ring
  set X := Real.exp (-(14 / 10 * A.rho ℓ * CoreArithmeticNs1994 ℓ)) with hX
  have h_step_hyp_61424 : 0 < X := Real.exp_pos _
  have matrix_linear_eq_lem_9940 : Real.exp (-(3 * q)) = X * Real.exp (-(16 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have h_exp_hyp_20 : Real.exp (-(15 / 10 * q)) = X * Real.exp (-(1 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hT : ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [CoreArithmeticNs1994, abelianHeightsDef_396]; push_cast; ring
  have s1 : Real.exp (-(1 / 10 * q)) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 * q)
    rw [h_step_hyp_14030] at this ⊢
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    norm_num
    nlinarith
  have s2 : 10 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q)) ≤ 1 / 2 := by
    have norm_le_lem_540 := Real.quadratic_le_exp_of_nonneg polynomial_rings_eq_lem_1442
    have h_exp_le_hyp_10 : Real.exp q ≤ Real.exp (16 / 10 * q) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : 10 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) * (72 * n1 + 48) ≤ 1 / 2 * (q ^ 2 / 2) := by
      rw [hT, h_step_hyp_14030]
      have h23 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
      have hn : 72 * (n1 : ℝ) + 48 ≤ 43200048 * (ℓ : ℝ) ^ 23 := by nlinarith
      have h_eq_hyp_32 : (46000 : ℝ) ^ 9 ≤ (ℓ : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
      have h_eq_hyp_7938 : 0 ≤ (ℓ : ℝ) ^ 28 := by positivity
      have h_le_hyp_14014 : 0 ≤ (ℓ : ℝ) ^ 51 := by positivity
      calc 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (72 * n1 + 48)
          ≤ 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (43200048 * (ℓ : ℝ) ^ 23) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 86400096 * 10 ^ 6 * (ℓ : ℝ) ^ 51 := by ring
        _ ≤ 10 ^ 10 * 46000 ^ 9 * (ℓ : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by norm_num) h_le_hyp_14014
        _ = 10 ^ 10 * ((ℓ : ℝ) ^ 51 * 46000 ^ 9) := by ring
        _ ≤ 10 ^ 10 * ((ℓ : ℝ) ^ 51 * (ℓ : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_eq_hyp_32 h_le_hyp_14014) (by norm_num)
        _ = 1 / 2 * ((2 * 10 ^ 5 * (ℓ : ℝ) ^ 30) ^ 2 / 2) := by ring
    linarith
  have h_eq_hyp_5220 : ((2 * CoreArithmeticNs1994 ℓ : ℕ) : ℝ) = 2 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [h_eq_hyp_5220, mul_assoc 4, hMr, h_exp_hyp_20]
  have h_lt_hyp_1728 : 0 ≤ ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlhs : 5 * (2 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ)) *
      (24 * n1 * A.expDef_4 ℓ + 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ * Real.exp x) / Real.sinh x) ≤
      X * (10 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
    calc 5 * (2 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ)) *
          (24 * n1 * A.expDef_4 ℓ + 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ * Real.exp x) / Real.sinh x)
        ≤ 5 * (2 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ)) * ((72 * n1 + 48) * Real.exp (-(3 * q))) :=
          mul_le_mul_of_nonneg_left val_fld_2826 (by positivity)
      _ = X * (10 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
          rw [matrix_linear_eq_lem_9940]; ring
  have : X * (10 * ((CoreArithmeticNs1994 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) +
      4 * (X * Real.exp (-(1 / 10 * q))) ≤ X := by
    have a := mul_le_mul_of_nonneg_left s2 h_step_hyp_61424.le
    have b := mul_le_mul_of_nonneg_left s1 h_step_hyp_61424.le
    linarith
  linarith

theorem core_arithmetic_eq_lem_13122 (h1s : A.IsDiffOnDiffExpLePred4) (h_step_hyp_30480 : A.IsDiffOnDiffNormLePred) (h3f : A.IsMvpolyPolyDiffOnLePred) : A.IsMvpolyPolyCoeffLePred8 := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi F IsPolyCoeffNatDegLePred6 h_step_hyp_40776 hg t s ht hs
  have hℓ := H.prop_fld_20
  have h_le_hyp_13276 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hdt, hds, hper, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h3f l Λ ℓ K1 ι l1 r H F IsPolyCoeffNatDegLePred6 h_step_hyp_40776
  have h_le_hyp_11368 : 1 ≤ A.abelianHeightsDef_498 ℓ := by
    unfold A.abelianHeightsDef_498
    exact one_le_pow₀ (by linarith)
  have h_step_hyp_56588 := hlo
  rw [core_arithmetic_eq_lem_25074 ℓ h_le_hyp_13276] at h_step_hyp_56588
  have h_eq_hyp_1618 := hhi
  rw [core_arithmetic_eq_lem_13492 ℓ h_le_hyp_13276] at h_eq_hyp_1618
  have hn1 : (1 : ℝ) ≤ n1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_hyp_47854 : 1 / (n1 : ℝ) ≤ A.abelianHeightsDef_498 ℓ := by
    have : 1 / (n1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
    linarith
  have h_lt_hyp_2170 : 0 < A.core_arithmetic_le_lem_14 ℓ := Real.exp_pos _
  have h_eq_hyp_2206 : A.core_arithmetic_le_lem_14 ℓ ≤ 1 / (n1 : ℝ) := by
    have h := exp_le_lem_66 ℓ hℓ n1 h_eq_hyp_1618
    rw [A.core_arithmetic_le_lem_14, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  have hrr1 : A.core_arithmetic_le_lem_14 ℓ ≤ 1 / 2 := by
    rw [A.core_arithmetic_le_lem_14]
    have hr1 : 1 ≤ A.rho ℓ := by
      unfold A.rho
      exact one_le_pow₀ (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : Real.exp (-A.rho ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hε0 : 0 ≤ A.expDef_4 ℓ := (Real.exp_pos _).le
  have hx0 : 0 < Real.pi * n1 * A.abelianHeightsDef_498 ℓ := by
    have := Real.pi_pos
    positivity
  have val_fld_2826 : 0 ≤ 24 * n1 * A.expDef_4 ℓ + 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ *
      Real.exp (Real.pi * n1 * A.abelianHeightsDef_498 ℓ)) / Real.sinh (Real.pi * n1 * A.abelianHeightsDef_498 ℓ) := by
    have hS := Real.sinh_pos_iff.mpr hx0
    have hM : 0 < A.MatrixLinearNs328 ℓ := Real.exp_pos _
    apply add_nonneg (by positivity)
    apply div_nonneg _ hS.le
    positivity
  have core_arithmetic_prop_lem_2390 : ∀ k : ℕ, k < 2 * CoreArithmeticNs1994 ℓ → ∀ t' : ℂ, |t'.im| ≤ 1 / (n1 : ℝ) →
      ‖A.mvpolyPolySuppDef_78 Λ ℓ F t' ((A.core_arithmetic_le_lem_14 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        ((2 * CoreArithmeticNs1994 ℓ : ℕ) : ℂ)))‖ ≤
      24 * n1 * A.expDef_4 ℓ + 12 * (A.MatrixLinearNs328 ℓ + n1 * A.expDef_4 ℓ * Real.exp (Real.pi * n1 * A.abelianHeightsDef_498 ℓ)) /
        Real.sinh (Real.pi * n1 * A.abelianHeightsDef_498 ℓ) := by
    intro k hk t' ht'
    have hsk := norm_le_lem_892 ℓ (2 * CoreArithmeticNs1994 ℓ) k
    exact h1s (fun t => A.mvpolyPolySuppDef_78 Λ ℓ F t ((A.core_arithmetic_le_lem_14 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) *
      Complex.I * (k : ℂ) / ((2 * CoreArithmeticNs1994 ℓ : ℕ) : ℂ)))) (A.abelianHeightsDef_498 ℓ) (A.MatrixLinearNs328 ℓ) (A.expDef_4 ℓ) n1 hodd h_step_hyp_47854 hε0
      (hdt _ hsk) (fun t _ => hper t _) (fun t ht => supp_coeff_le_of_mvpoly_poly_lem_80 t _ ht hsk)
      (fun j hj => hg j hj k hk) t' ht'
  have h_abs_le_hyp_172 : |t.im| ≤ 1 / (n1 : ℝ) := (Complex.abs_im_le_norm t).trans (ht.trans h_eq_hyp_2206)
  have htY : |t.im| ≤ A.abelianHeightsDef_498 ℓ := h_abs_le_hyp_172.trans h_step_hyp_47854
  have val_fld_2864 : 0 < 2 * CoreArithmeticNs1994 ℓ := by unfold CoreArithmeticNs1994 abelianHeightsDef_396; positivity
  have core_arithmetic_prop_lem_2588 := h_step_hyp_30480 (fun s => A.mvpolyPolySuppDef_78 Λ ℓ F t s) (A.MatrixLinearNs328 ℓ) _ (A.core_arithmetic_le_lem_14 ℓ) (2 * CoreArithmeticNs1994 ℓ) val_fld_2864 h_lt_hyp_2170 hrr1 val_fld_2826
    (hds t htY) (fun s hs => supp_coeff_le_of_mvpoly_poly_lem_80 t s htY hs) (fun j hj => core_arithmetic_prop_lem_2390 j hj t h_abs_le_hyp_172) s hs
  exact core_arithmetic_prop_lem_2588.trans (exp_le_lem_592 ℓ n1 hℓ hlo hhi)

theorem core_arithmetic_eq_lem_490 (h3f : A.IsMvpolyPolyDiffOnLePred) : A.IsMvpolyPolyCoeffLePred8 :=
  core_arithmetic_eq_lem_13122 AbelianHeightsNs446.MatrixLinearNs1640.core_arithmetic_eq_lem_15630 AbelianHeightsNs446.MatrixLinearNs1640.combinatorics_graph_eq_lem_1968 h3f

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs554
