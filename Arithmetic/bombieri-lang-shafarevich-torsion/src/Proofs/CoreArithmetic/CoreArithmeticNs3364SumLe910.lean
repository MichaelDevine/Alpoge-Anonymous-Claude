import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34

theorem sum_le_lem_910 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Heights.mass_2 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Heights.mass_2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

theorem fin_place_log_le_lem {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ Heights.mass_2 n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ

theorem CoreArithmeticNs104.sum_le_lem_824 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CoreArithmeticNs104 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.affineHeight z a ∧ K.affineHeight z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.prop_fld_2326
  unfold CoreArithmeticNs104.affineHeight
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (fin_place_log_le_lem hκ _) (hz α).1, ?_⟩
  calc ∑ α, Heights.mass_2 n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (sum_le_lem_910 hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]

theorem core_arithmetic_eq_lem_23182 : IsCoreArithmeticEqPred1494 := by
  intro core_arithmetic_prop_lem_3032 h_le_hyp_15198 h_eq_zero_hyp_4 A d n S b C J t Q hpre
  have hN : (coreArithmeticDef_2936 S b J t Q).CoreArithmeticNs1444 := h_eq_zero_hyp_4 S b C J t Q hpre
  obtain ⟨h_step_hyp_47672, -, hlt, val_prod_le_lem_4, -⟩ := h_le_hyp_15198 S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_step_hyp_34918, _⟩ := core_arithmetic_prop_lem_3032.rep
  obtain ⟨_, h_step_hyp_62672⟩ := core_arithmetic_prop_lem_3032.core_arithmetic_eq_lem_19302
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.core_arithmetic_le_lem_3718
  have h_lt_hyp_742 : (0 : ℝ) < Q := hN.core_arithmetic_le_lem_6550
  have h_step_hyp_59906 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.core_arithmetic_le_lem_4584
  have matrix_linear_le_lem_796 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.convex_measure_le_lem_26
  have h_step_hyp_55770 : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.core_arithmetic_le_lem_48
  have h_step_hyp_6364 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.witt_subspace_le_of_submodule_lem_4
  have h_eq_hyp_9364 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.core_arithmetic_le_lem_16 hx hij
  have h_step_hyp_36808 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.core_arithmetic_eq_lem_16542 x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.prop_fld_270
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have h_lt_hyp_462 : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.core_arithmetic_eventually_lem_60
  have h_lt_hyp_600 : (0 : ℝ) < J := by linarith
  have h_le_hyp_4022 : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with h_log_abs_hyp_20
  set s : ℝ := ∑ x, (a x : ℝ) with h_step_hyp_2560
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h_le_hyp_532 : s ≤ (Q : ℝ) ^ 28 := hsum
  have h_step_hyp_45786 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (h_step_hyp_55770 hi).trans ht
  have h_card_le_hyp_260 : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have core_arithmetic_mem_lem_832 : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul h_card_le_hyp_260 hN.core_arithmetic_le_lem_5030 (Nat.cast_nonneg n) (h_step_hyp_59906 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := h_step_hyp_45786 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
  have hst : s ≤ t ^ 3 := h_le_hyp_532.trans ((h_step_hyp_45786 28 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)))
  obtain ⟨y, cardDef_78, h_step_hyp_26126, -, hD, h_step_hyp_11990⟩ :=
    h_step_hyp_62672 S b C J t Z z 0 a hpre.num hpre.matrix_linear_mem_of_mvpoly_poly_lem_134 hz (Real.rpow_nonneg h_lt_hyp_600.le _) core_arithmetic_mem_lem_832 hst
  have h_sum_hyp_8 : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) h_lt_hyp_462 (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [matrix_linear_le_lem_796 28]) h_lt_hyp_462 (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (h_step_hyp_59906 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (h_step_hyp_59906 200) (h_step_hyp_59906 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [h_step_hyp_59906 88]
        _ ≤ (Q : ℝ) ^ 200 := h_step_hyp_6364 (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ h_le_hyp_4022
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have h_le_hyp_7028 : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      h_step_hyp_47672.trans ((le_self_pow₀ core_arithmetic_eq_lem_1284 (by omega : b + 30 ≠ 0)).trans val_prod_le_lem_4)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h_lt_hyp_600]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h_lt_hyp_600.le _)
  have h_step_hyp_35344 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.prop_fld_598 _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (coreArithmeticDef_2936 S b J t Q).sum_le_lem_824 z a h_step_hyp_35344
  set X : ℝ := L ^ 2 * J with h_step_hyp_53260
  have h_step_hyp_61424 : 0 ≤ X := by positivity
  have h_le_hyp_11190 : (coreArithmeticDef_2936 S b J t Q).affineHeight z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.core_arithmetic_le_lem_758
    calc (coreArithmeticDef_2936 S b J t Q).affineHeight z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h_le_hyp_532 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [h_step_hyp_53260]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (h_step_hyp_59906 29).le h_step_hyp_61424]
  have h_le_hyp_15132 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have h_le_hyp_5012 : d.D y ≤ (coreArithmeticDef_2936 S b J t Q).affineHeight z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (coreArithmeticDef_2936 S b J t Q).affineHeight z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (coreArithmeticDef_2936 S b J t Q).affineHeight z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (h_step_hyp_59906 100) h_le_hyp_15132) h_le_hyp_11190 hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h_step_hyp_36808 X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h_step_hyp_61424 (h_step_hyp_59906 71) ((h_step_hyp_45786 71 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)))
    have matrix_linear_eq_lem_9940 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := h_eq_hyp_9364 h_step_hyp_61424 (by norm_num)
    have matrix_linear_eq_lem_662 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h_step_hyp_61424 (h_step_hyp_59906 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (coreArithmeticDef_2936 S b J t Q).affineHeight z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have h_le_hyp_12380 : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have h_le_hyp_13810 : 1 ≤ t ^ 29 := one_le_pow₀ core_arithmetic_eq_lem_1284
    have h_coeff_eq_hyp_4 : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right h_le_hyp_4022 h_le_hyp_13810) h_le_hyp_12380
    have h_le_hyp_4116 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [h_step_hyp_59906 29]
        _ ≤ (Q : ℝ) ^ 30 := h_step_hyp_6364 (by norm_num)
        _ ≤ t := h_step_hyp_45786 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)
    have h_step_hyp_47216 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self h_step_hyp_61424 (matrix_linear_le_lem_796 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left h_step_hyp_61424 (matrix_linear_le_lem_796 29)
    calc d.D y ≤ (coreArithmeticDef_2936 S b J t Q).affineHeight z a + X / (Q : ℝ) ^ 60 := h_le_hyp_5012
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [h_step_hyp_53260]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h_le_hyp_4022) h_lt_hyp_600.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul h_le_hyp_12380 h_coeff_eq_hyp_4 h_le_hyp_4022 (Real.rpow_nonneg h_lt_hyp_600.le _)) h_lt_hyp_600.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h_lt_hyp_600, ← Real.rpow_add_one h_lt_hyp_600.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have val_fld_5152 : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)).trans val_prod_le_lem_4)
  refine ⟨y, ⟨h_step_hyp_26126, hD1⟩, ⟨⟨cardDef_78, h_step_hyp_26126.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact val_fld_5152
  · have h_step_hyp_30420 : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact h_sum_hyp_8
    refine h_step_hyp_34918 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ h_step_hyp_11990 h_step_hyp_30420 ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h_le_hyp_7028
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (coreArithmeticDef_2936 S b J t Q).affineHeight z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [h_step_hyp_53260]; ring
    rw [this]
    exact h_le_hyp_5012

end Arithmetic2.E.CoreArithmeticNs3364
