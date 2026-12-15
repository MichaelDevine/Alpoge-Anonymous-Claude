import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart15
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticEq

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem fin_place_log_le_lem {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ Heights.mass_2 n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ

private theorem sum_le_lem_910 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Heights.mass_2 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [Heights.mass_2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

namespace CombinatoricsGraphNs514
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (K : CombinatoricsGraphNs514 d n)

private theorem sum_le_lem_848 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0)
    {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.logHeightFinrankDef_6 z a ∧ K.logHeightFinrankDef_6 z a ≤ B * (n * K.level.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.level.prop_fld_2326
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (fin_place_log_le_lem hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs : 0 ≤ ∑ j, (a (α, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc Heights.mass_2 n K.level.κ (fun j => a (α, j)) * z α
      ≤ (n * K.level.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        mul_le_mul (sum_le_lem_910 hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B * (n * K.level.κ) * ∑ j, (a (α, j) : ℝ) := by ring

end CombinatoricsGraphNs514

namespace CoreArithmeticNs490
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {S : CoreArithmeticNs1672 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem core_arithmetic_prop_lem_2318 (h : CoreArithmeticNs490 S b C J t Q) :
    (coreArithmeticDef_2792 S b J t Q).CardSumStruct6 := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.core_arithmetic_eq_lem_8706
  obtain ⟨h_step_hyp_47672, -, hlt, val_prod_le_lem_4, -⟩ := h.polynomial_rings_prop_of_finrank_lem
  obtain ⟨-, h_step_hyp_196⟩ := CoreArithmeticNs3958.core_arithmetic_eq_lem_16104
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_step_hyp_34918, _⟩ := CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  have h_lt_hyp_2086 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hU.core_arithmetic_le_lem_914
  have h_step_hyp_28956 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hU.core_arithmetic_le_lem_3050
  have h_le_hyp_14782 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hU.core_arithmetic_le_lem_3370
  have h_step_hyp_28728 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hU.core_arithmetic_le_lem_2876 hx hij
  have h_step_hyp_30110 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a →
      (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hU.core_arithmetic_eq_lem_23080 x e
  have h_step_hyp_45786 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hU.core_arithmetic_le_lem_2596 hi).trans h.prop_fld_270
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := (h_step_hyp_28956 0).trans (h_step_hyp_45786 0 (by norm_num))
  have h_lt_hyp_462 : 0 < t := by linarith
  have hJ1 : 1 ≤ J := hU.core_arithmetic_eventually_lem_60
  have h_lt_hyp_600 : 0 < J := by linarith
  set L : ℝ := (S.lam : ℝ)
  have h_le_hyp_4022 : 0 ≤ L := S.lam.2
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h_le_hyp_532 : s ≤ (Q : ℝ) ^ 28 := hsum
  have core_arithmetic_mem_lem_832 : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := calc
    (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.core_arithmetic_le_lem_3926 (Nat.cast_nonneg n) (h_lt_hyp_2086 15).le
    _ = (Q : ℝ) ^ 16 := by ring
    _ ≤ t ^ 7 := (h_step_hyp_45786 16 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
  have hst : s ≤ t ^ 3 :=
    h_le_hyp_532.trans ((h_step_hyp_45786 28 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)))
  obtain ⟨y, cardDef_78, h_step_hyp_26126, -, hD, h_step_hyp_11990⟩ :=
    h_step_hyp_196 S b C J t Z z 0 a h.num h.matrix_linear_mem_of_mvpoly_poly_lem_134 hz (Real.rpow_nonneg h_lt_hyp_600.le _) core_arithmetic_mem_lem_832 hst
  have h_sum_hyp_8 : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * s / t :=
      div_le_div_of_nonneg_left (by positivity) h_lt_hyp_462 (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
      div_le_div_of_nonneg_left (by positivity) h_lt_hyp_462 (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
    have h3 : (4 * s + (1 + s)) / t ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ h_lt_hyp_462 (h_lt_hyp_2086 60)]
      calc (4 * s + (1 + s)) * (Q : ℝ) ^ 60 ≤ 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 := by
            gcongr; linarith [h_step_hyp_28956 28]
        _ = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ (Q : ℝ) ^ 89 := by linarith [h_le_hyp_14782 (by norm_num : 88 < 89), h_lt_hyp_2086 88]
        _ ≤ 1 * t := by rw [one_mul]; exact h_step_hyp_45786 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have h_le_hyp_7028 : 100 * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : 100 ≤ J ^ (1 / 6 : ℝ) := calc
      (100 : ℝ) ≤ t := by linarith
      _ ≤ t ^ (b + 30) := le_self_pow₀ core_arithmetic_eq_lem_1284 (by omega)
      _ ≤ J ^ (1 / 10 : ℝ) := val_prod_le_lem_4
      _ ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h_lt_hyp_600]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h_lt_hyp_600.le _)
  set K := coreArithmeticDef_2792 S b J t Q
  have h_step_hyp_35344 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.prop_fld_598 _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.sum_le_lem_848 z a h_step_hyp_35344
  set X : ℝ := L ^ 2 * J with hX
  have h_step_hyp_61424 : 0 ≤ X := by positivity
  have h_le_hyp_11190 : K.logHeightFinrankDef_6 z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hU.core_arithmetic_le_lem_2000
    calc K.logHeightFinrankDef_6 z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h_le_hyp_532 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by ring
      _ ≤ (Q : ℝ) ^ 29 * X := by nlinarith [h_lt_hyp_2086 29]
  have h_le_hyp_5012 : d.D y ≤ K.logHeightFinrankDef_6 z a + X / (Q : ℝ) ^ 60 := by
    have h_le_hyp_15132 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.prop_fld_270)
    have e1 : 3 / √t * K.logHeightFinrankDef_6 z a ≤ 3 * (X / (Q : ℝ) ^ 71) := calc
      3 / √t * K.logHeightFinrankDef_6 z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (h_lt_hyp_2086 100) h_le_hyp_15132) h_le_hyp_11190 hg0
            (by positivity)
      _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
      _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h_step_hyp_30110 X (by norm_num : 100 = 71 + 29)]
    have e2 : X / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h_step_hyp_61424 (h_lt_hyp_2086 71)
        ((h_step_hyp_45786 71 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)))
    have matrix_linear_eq_lem_9940 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 :=
      h_step_hyp_28728 h_step_hyp_61424 (by norm_num)
    have matrix_linear_eq_lem_662 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h_step_hyp_61424 (h_lt_hyp_2086 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * K.logHeightFinrankDef_6 z a + X / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have h_coeff_eq_hyp_4 : L ≤ J ^ (1 / 10 : ℝ) :=
      (le_mul_of_one_le_right h_le_hyp_4022 (one_le_pow₀ core_arithmetic_eq_lem_1284)).trans hlt
    have h_le_hyp_4116 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
      2 * (Q : ℝ) ^ 29 ≤ (Q : ℝ) ^ 30 := by
          linarith [h_le_hyp_14782 (by norm_num : 29 < 30), h_lt_hyp_2086 29]
      _ ≤ t ^ 29 := (h_step_hyp_45786 30 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))
    have h_step_hyp_47216 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
      (div_le_self h_step_hyp_61424 (h_step_hyp_28956 60)).trans (le_mul_of_one_le_left h_step_hyp_61424 (h_step_hyp_28956 29))
    calc d.D y ≤ 2 * (Q : ℝ) ^ 29 * L * L * J := by rw [hX] at h_le_hyp_11190 h_step_hyp_47216 h_le_hyp_5012; nlinarith
      _ ≤ t ^ 29 * L * L * J := by gcongr
      _ = (L * t ^ 29) * L * J := by ring
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h_lt_hyp_600, ← Real.rpow_add_one h_lt_hyp_600.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨h_step_hyp_26126, hD1⟩, ⟨⟨cardDef_78, h_step_hyp_26126.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)).trans val_prod_le_lem_4)
  · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine h_step_hyp_34918 S Z _ y _ _ _ _ _ _ h_step_hyp_11990 ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) :=
            mul_le_mul_of_nonneg_left h_sum_hyp_8 h_le_hyp_4022
        _ = L / (Q : ℝ) ^ 60 := mul_one_div L _
    · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h_le_hyp_7028
    · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.logHeightFinrankDef_6 z a + L / (Q : ℝ) ^ 60 * L * J
    calc d.D y ≤ K.logHeightFinrankDef_6 z a + X / (Q : ℝ) ^ 60 := h_le_hyp_5012
      _ = K.logHeightFinrankDef_6 z a + L / (Q : ℝ) ^ 60 * L * J := by rw [hX]; ring

end CoreArithmeticNs490

end ExplicitBounds.CoreArithmeticNs3364
