import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs
import Proofs.General.ExpLogEq
import Proofs.MvPolynomial.MvpolyComplexNorm2
import Proofs.Calculus.ComplexDerivFilter4
import Proofs.Calculus.ComplexDerivFilter3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace aux_sym_8266.aux_sym_6392.AuxNs1058

open aux_sym_8266.aux_sym_6392

theorem exp_le_lem_29 (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (x : ℝ) (hx : x ≤ 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23) :
    x ≤ Real.exp (A.aux_sym_7793 ℓ) := by
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h := Real.pow_div_factorial_le_exp (A.aux_sym_7793 ℓ) (by unfold A.aux_sym_7793; positivity) 20
  have hf : ((Nat.factorial 20 : ℕ) : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [hf, A.aux_sym_7793] at h
  have h_step_16774 : (46000 : ℝ) ^ 17 ≤ (ℓ : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
  have h23 : 0 ≤ (ℓ : ℝ) ^ 23 := by positivity
  have e : ((ℓ : ℝ) ^ 2) ^ 20 = (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 := by ring
  rw [e] at h
  have : 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 ≤ (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 / 2432902008176640000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h_step_16774 h23
    nlinarith
  unfold A.aux_sym_7793
  linarith

theorem aux_le_lem_9194 (ℓ n1 : ℕ) (hℓ : 46000 ≤ ℓ) (hlo : 2 * A.aux_sym_7793 ℓ * aux_sym_5232 ℓ / A.aux_sym_6285 ℓ ≤ n1)
    (hhi : (n1 : ℝ) ≤ 3 * A.aux_sym_7793 ℓ * aux_sym_5232 ℓ / A.aux_sym_6285 ℓ) :
    5 * ((2 * aux_sym_5232 ℓ : ℕ) : ℝ) * (24 * n1 * A.aux_decl_401 ℓ + 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ *
      Real.exp (Real.pi * n1 * A.aux_sym_6285 ℓ)) / Real.sinh (Real.pi * n1 * A.aux_sym_6285 ℓ)) +
      4 * A.aux_sym_1090 ℓ * A.aux_sym_74 ℓ ^ (2 * aux_sym_5232 ℓ) ≤ Real.exp (-(14 / 10 * A.aux_sym_7793 ℓ * aux_sym_5232 ℓ)) := by
  have h_step_47870 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [aux_eq_lem_8664 ℓ h_step_47870] at hhi
  have hY : 0 < A.aux_sym_6285 ℓ := by unfold A.aux_sym_6285; positivity
  set q := A.aux_sym_7793 ℓ * aux_sym_5232 ℓ with hq
  have h_step_12378 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := aux_eq_lem_536 ℓ
  have aux_sym_2439 : 0 ≤ q := by rw [h_step_12378]; positivity
  have h_step_23296 : 2 * q ≤ n1 * A.aux_sym_6285 ℓ := by
    have := (div_le_iff₀ hY).mp hlo
    rw [hq]; linarith
  set x := Real.pi * n1 * A.aux_sym_6285 ℓ with hx
  have hx2 : 2 * Real.pi * q ≤ x := by
    rw [hx, mul_assoc]
    nlinarith [Real.pi_pos]
  have aux_sym_1386 : 1 ≤ q := by
    rw [h_step_12378]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hS : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS0 : 0 < Real.sinh x := by linarith [Real.exp_pos x]
  have aux_sym_1930 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hε : A.aux_decl_401 ℓ = Real.exp (-(3 * q)) := by rw [A.aux_decl_401, hq]; ring_nf
  have h_step_14710 : A.aux_sym_1090 ℓ * Real.exp (-x) ≤ Real.exp (-(3 * q)) := by
    rw [A.aux_sym_1090, ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith [Real.pi_gt_three]
  have aux_sym_4735 : 24 * n1 * A.aux_decl_401 ℓ + 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ * Real.exp x) / Real.sinh x ≤
      (72 * n1 + 48) * Real.exp (-(3 * q)) := by
    have hinv : 1 / Real.sinh x ≤ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ hS0, Real.exp_neg]
      have : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
      nlinarith [Real.exp_pos x, inv_pos.mpr (Real.exp_pos x)]
    have hnum : 0 ≤ 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ * Real.exp x) := by
      have : 0 < A.aux_sym_1090 ℓ := Real.exp_pos _
      have : 0 < A.aux_decl_401 ℓ := Real.exp_pos _
      positivity
    have h1 : 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ * Real.exp x) / Real.sinh x ≤
        12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ * Real.exp x) * (4 * Real.exp (-x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv hnum
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have e : 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ * Real.exp x) * (4 * Real.exp (-x)) =
        48 * (A.aux_sym_1090 ℓ * Real.exp (-x)) + 48 * n1 * A.aux_decl_401 ℓ * (Real.exp x * Real.exp (-x)) := by ring
    rw [e, h2] at h1
    rw [hε] at h1 ⊢
    nlinarith [Real.exp_pos (-(3 * q))]
  have hMr : A.aux_sym_1090 ℓ * A.aux_sym_74 ℓ ^ (2 * aux_sym_5232 ℓ) = Real.exp (-(15 / 10 * q)) := by
    rw [A.aux_sym_1090, A.aux_sym_74, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hq]
    push_cast
    ring
  set X := Real.exp (-(14 / 10 * A.aux_sym_7793 ℓ * aux_sym_5232 ℓ)) with hX
  have h_step_54353 : 0 < X := Real.exp_pos _
  have aux_sym_7858 : Real.exp (-(3 * q)) = X * Real.exp (-(16 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have h_step_6506 : Real.exp (-(15 / 10 * q)) = X * Real.exp (-(1 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hT : ((aux_sym_5232 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [aux_sym_5232, aux_sym_4818]; push_cast; ring
  have s1 : Real.exp (-(1 / 10 * q)) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 * q)
    rw [h_step_12378] at this ⊢
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    norm_num
    nlinarith
  have s2 : 10 * ((aux_sym_5232 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q)) ≤ 1 / 2 := by
    have aux_sym_5010 := Real.quadratic_le_exp_of_nonneg aux_sym_2439
    have h_step_2838 : Real.exp q ≤ Real.exp (16 / 10 * q) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have aux_sym_8159 : 10 * ((aux_sym_5232 ℓ : ℕ) : ℝ) * (72 * n1 + 48) ≤ 1 / 2 * (q ^ 2 / 2) := by
      rw [hT, h_step_12378]
      have h23 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
      have hn : 72 * (n1 : ℝ) + 48 ≤ 43200048 * (ℓ : ℝ) ^ 23 := by nlinarith
      have h_step_256 : (46000 : ℝ) ^ 9 ≤ (ℓ : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
      have h_step_45654 : 0 ≤ (ℓ : ℝ) ^ 28 := by positivity
      have h_step_50676 : 0 ≤ (ℓ : ℝ) ^ 51 := by positivity
      calc 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (72 * n1 + 48)
          ≤ 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (43200048 * (ℓ : ℝ) ^ 23) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 86400096 * 10 ^ 6 * (ℓ : ℝ) ^ 51 := by ring
        _ ≤ 10 ^ 10 * 46000 ^ 9 * (ℓ : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by norm_num) h_step_50676
        _ = 10 ^ 10 * ((ℓ : ℝ) ^ 51 * 46000 ^ 9) := by ring
        _ ≤ 10 ^ 10 * ((ℓ : ℝ) ^ 51 * (ℓ : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_256 h_step_50676) (by norm_num)
        _ = 1 / 2 * ((2 * 10 ^ 5 * (ℓ : ℝ) ^ 30) ^ 2 / 2) := by ring
    linarith
  have h_step_30236 : ((2 * aux_sym_5232 ℓ : ℕ) : ℝ) = 2 * ((aux_sym_5232 ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [h_step_30236, mul_assoc 4, hMr, h_step_6506]
  have h_step_41466 : 0 ≤ ((aux_sym_5232 ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlhs : 5 * (2 * ((aux_sym_5232 ℓ : ℕ) : ℝ)) *
      (24 * n1 * A.aux_decl_401 ℓ + 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ * Real.exp x) / Real.sinh x) ≤
      X * (10 * ((aux_sym_5232 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
    calc 5 * (2 * ((aux_sym_5232 ℓ : ℕ) : ℝ)) *
          (24 * n1 * A.aux_decl_401 ℓ + 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ * Real.exp x) / Real.sinh x)
        ≤ 5 * (2 * ((aux_sym_5232 ℓ : ℕ) : ℝ)) * ((72 * n1 + 48) * Real.exp (-(3 * q))) :=
          mul_le_mul_of_nonneg_left aux_sym_4735 (by positivity)
      _ = X * (10 * ((aux_sym_5232 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
          rw [aux_sym_7858]; ring
  have : X * (10 * ((aux_sym_5232 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) +
      4 * (X * Real.exp (-(1 / 10 * q))) ≤ X := by
    have a := mul_le_mul_of_nonneg_left s2 h_step_54353.le
    have b := mul_le_mul_of_nonneg_left s1 h_step_54353.le
    linarith
  linarith

theorem aux_lem_16977 (h1s : A.complexDerivNormDef_16) (h_step_26893 : A.complexDerivDistDef_5) (h3f : A.numberFieldMvpolyRingHomDef_7) : A.numberFieldMvpolyRingHomDef_11 := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi F aux_sym_8921 h_step_36023 hg t s ht hs
  have hℓ := H.aux_sym_464
  have h_step_47870 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hdt, hds, hper, aux_sym_7917⟩ := h3f l Λ ℓ K1 ι l1 r H F aux_sym_8921 h_step_36023
  have h_step_40752 : 1 ≤ A.aux_sym_6285 ℓ := by
    unfold A.aux_sym_6285
    exact one_le_pow₀ (by linarith)
  have h_step_50089 := hlo
  rw [aux_eq_lem_16170 ℓ h_step_47870] at h_step_50089
  have h_step_9441 := hhi
  rw [aux_eq_lem_8664 ℓ h_step_47870] at h_step_9441
  have hn1 : (1 : ℝ) ≤ n1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_42335 : 1 / (n1 : ℝ) ≤ A.aux_sym_6285 ℓ := by
    have : 1 / (n1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
    linarith
  have h_step_53053 : 0 < A.aux_sym_74 ℓ := Real.exp_pos _
  have h_step_12771 : A.aux_sym_74 ℓ ≤ 1 / (n1 : ℝ) := by
    have h := exp_le_lem_29 ℓ hℓ n1 h_step_9441
    rw [A.aux_sym_74, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  have hrr1 : A.aux_sym_74 ℓ ≤ 1 / 2 := by
    rw [A.aux_sym_74]
    have hr1 : 1 ≤ A.aux_sym_7793 ℓ := by
      unfold A.aux_sym_7793
      exact one_le_pow₀ (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : Real.exp (-A.aux_sym_7793 ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hε0 : 0 ≤ A.aux_decl_401 ℓ := (Real.exp_pos _).le
  have hx0 : 0 < Real.pi * n1 * A.aux_sym_6285 ℓ := by
    have := Real.pi_pos
    positivity
  have aux_sym_4735 : 0 ≤ 24 * n1 * A.aux_decl_401 ℓ + 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ *
      Real.exp (Real.pi * n1 * A.aux_sym_6285 ℓ)) / Real.sinh (Real.pi * n1 * A.aux_sym_6285 ℓ) := by
    have hS := Real.sinh_pos_iff.mpr hx0
    have hM : 0 < A.aux_sym_1090 ℓ := Real.exp_pos _
    apply add_nonneg (by positivity)
    apply div_nonneg _ hS.le
    positivity
  have aux_sym_6716 : ∀ k : ℕ, k < 2 * aux_sym_5232 ℓ → ∀ t' : ℂ, |t'.im| ≤ 1 / (n1 : ℝ) →
      ‖A.mvpolyComplexCoeffDef_17 Λ ℓ F t' ((A.aux_sym_74 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        ((2 * aux_sym_5232 ℓ : ℕ) : ℂ)))‖ ≤
      24 * n1 * A.aux_decl_401 ℓ + 12 * (A.aux_sym_1090 ℓ + n1 * A.aux_decl_401 ℓ * Real.exp (Real.pi * n1 * A.aux_sym_6285 ℓ)) /
        Real.sinh (Real.pi * n1 * A.aux_sym_6285 ℓ) := by
    intro k hk t' ht'
    have hsk := complex_norm_le_lem_117 ℓ (2 * aux_sym_5232 ℓ) k
    exact h1s (fun t => A.mvpolyComplexCoeffDef_17 Λ ℓ F t ((A.aux_sym_74 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) *
      Complex.I * (k : ℂ) / ((2 * aux_sym_5232 ℓ : ℕ) : ℂ)))) (A.aux_sym_6285 ℓ) (A.aux_sym_1090 ℓ) (A.aux_decl_401 ℓ) n1 hodd h_step_42335 hε0
      (hdt _ hsk) (fun t _ => hper t _) (fun t ht => aux_sym_7917 t _ ht hsk)
      (fun j hj => hg j hj k hk) t' ht'
  have h_step_35603 : |t.im| ≤ 1 / (n1 : ℝ) := (Complex.abs_im_le_norm t).trans (ht.trans h_step_12771)
  have htY : |t.im| ≤ A.aux_sym_6285 ℓ := h_step_35603.trans h_step_42335
  have aux_sym_4786 : 0 < 2 * aux_sym_5232 ℓ := by unfold aux_sym_5232 aux_sym_4818; positivity
  have aux_sym_7381 := h_step_26893 (fun s => A.mvpolyComplexCoeffDef_17 Λ ℓ F t s) (A.aux_sym_1090 ℓ) _ (A.aux_sym_74 ℓ) (2 * aux_sym_5232 ℓ) aux_sym_4786 h_step_53053 hrr1 aux_sym_4735
    (hds t htY) (fun s hs => aux_sym_7917 t s htY hs) (fun j hj => aux_sym_6716 j hj t h_step_35603) s hs
  exact aux_sym_7381.trans (aux_le_lem_9194 ℓ n1 hℓ hlo hhi)

theorem aux_lem_825 (h3f : A.numberFieldMvpolyRingHomDef_7) : A.numberFieldMvpolyRingHomDef_11 :=
  aux_lem_16977 aux_sym_8266.aux_sym_6392.aux_lem_20209 aux_sym_8266.aux_sym_6392.aux_lem_10881 h3f

end aux_sym_8266.aux_sym_6392.AuxNs1058
