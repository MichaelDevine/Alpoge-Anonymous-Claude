import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart15
import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178
import Proofs.CoreArithmetic.CoreArithmeticNs2066CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticEq

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

private theorem core_arithmetic_le_lem_4100 {t lam P R : ℝ} {b : ℕ} (hb : 20 ≤ b) (hP : 1 ≤ P)
    (ht : 8 * P ≤ t) (val_fld_4140 : t ^ b ≤ lam) (hR : R ≤ t ^ (b + 16)) :
    2 + √(12 * R + 8) ≤ lam / P := by
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have hP0 : 0 < P := by linarith
  have val_prod_le_lem_4 : 0 ≤ t ^ b := by positivity
  have h_norm_lt_hyp_22 : 1 ≤ t ^ (b + 16) := one_le_pow₀ core_arithmetic_eq_lem_1284
  have hsq : t ^ (b + 16) * t ^ 4 ≤ t ^ b * t ^ b := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
  have h2 : (8 * P) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
  have h4 : 80 * P ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_le_mul h2 h2 (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hP : 1 ≤ P ^ 2) (sq_nonneg P)]
  have h_eq_hyp_6070 : (12 * R + 8) * (2 * P) ^ 2 ≤ lam ^ 2 := by
    have h5 : t ^ b * t ^ b ≤ lam * lam := mul_le_mul val_fld_4140 val_fld_4140 val_prod_le_lem_4 (val_prod_le_lem_4.trans val_fld_4140)
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ t ^ (b + 16))]
  have hs : √(12 * R + 8) ≤ lam / (2 * P) :=
    Real.sqrt_le_iff.2 ⟨by have := val_prod_le_lem_4.trans val_fld_4140; positivity,
      by rw [div_pow, le_div_iff₀ (by positivity)]; exact h_eq_hyp_6070⟩
  have hl : 2 ≤ lam / (2 * P) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [le_self_pow₀ core_arithmetic_eq_lem_1284 (by omega : b ≠ 0)]
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem core_arithmetic_le_lem_4726 {lam P n k : ℝ} (hP : 0 < P) (hk : 0 < k)
    (hnk : n * (4 * P ^ 2) ≤ k) (val_fld_4140 : 2 * P ≤ lam) : 1 + lam * √(n / k) ≤ lam / P := by
  have hs : √(n / k) ≤ 1 / (2 * P) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_div_iff₀ hk (by positivity)]
    nlinarith
  have h1 : lam * √(n / k) ≤ lam / (2 * P) :=
    (mul_le_mul_of_nonneg_left hs (by linarith)).trans_eq (mul_one_div _ _)
  have h2 : 1 ≤ lam / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : lam / P = lam / (2 * P) + lam / (2 * P) := by field_simp; ring
  linarith

private theorem core_arithmetic_le_lem_2950 {m X k R τ e : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hX : X / k ≤ R)
    (hR : 0 ≤ R) (hτ : τ ≤ 1) (he : 2 + √(12 * R + 8) ≤ e) :
    2 * m + √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * e := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : 4 * m * (R + 1) * τ / k ≤ 4 * m ^ 2 * (R + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have a : 0 ≤ 4 * m * (R + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hτ a, mul_le_mul_of_nonneg_left hm a,
      mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 4 * m ^ 2 * (R + 1))]
  have h2 : m ^ 2 * (8 * (X / k) + 4) ≤ m ^ 2 * (8 * R + 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hsq : √(m ^ 2 * (8 * (X / k) + 4) + 4 * m * (R + 1) * τ / k) ≤ m * √(12 * R + 8) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith⟩
  nlinarith

private theorem exp_le_lem_510 {t J H x : ℝ} (ht : 4000 ≤ t) (matrix_eq_zero_lem_168 : 1 ≤ J)
    (matrix_linear_eq_lem_5150 : Real.exp (-t) ≤ J⁻¹) (hH : H ≤ t) (hx : x ≤ -t ^ 2) :
    H * Real.exp x ≤ J ^ (-1 / 2 : ℝ) := by
  have h1 : H * Real.exp x ≤ Real.exp t * Real.exp (-t ^ 2) :=
    mul_le_mul (hH.trans (by linarith [Real.add_one_le_exp t])) (Real.exp_le_exp.2 hx)
      (Real.exp_nonneg _) (Real.exp_nonneg _)
  have h2 : Real.exp t * Real.exp (-t ^ 2) ≤ Real.exp (-t) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : J⁻¹ ≤ J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (by norm_num)
  linarith

private theorem core_arithmetic_le_of_exp_lem_12 {u : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 ≤ J) (hu : (u : ℝ) ≤ Real.exp J) :
    ht ((u : ℤ), 1) ≤ J ^ (3 / 2 : ℝ) := by
  have h1 : ht ((u : ℤ), 1) ≤ J := by
    simp only [ht, Int.natAbs_natCast, Int.natAbs_one, Nat.cast_max, Nat.cast_one]
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_right _ _))]
    exact max_le hu (Real.one_le_exp (by linarith))
  calc ht ((u : ℤ), 1) ≤ J := h1
    _ = J ^ (1 : ℝ) := (Real.rpow_one J).symm
    _ ≤ J ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (by norm_num)

namespace CoreArithmeticNs490
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {S : CoreArithmeticNs1672 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem witt_subspace_prop_lem_460 (h : CoreArithmeticNs490 S b C J t Q) :
    (coreArithmeticDef_2792 S b J t Q).ExpStruct2 := by
  obtain ⟨-, -, h_step_hyp_17404, -, cardDef_78, -, -, h_step_hyp_55878, -⟩ := CoreArithmeticNs2066.core_arithmetic_eq_lem_22246
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_hyp_34918, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_60222,
    -⟩ := CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_41158, -, -, -, -, h_step_hyp_41084, -⟩ := core_arithmetic_eq_lem_12288
  have hN := h.core_arithmetic_eq_lem_8706
  obtain ⟨h_step_hyp_47672, -, -, -, matrix_linear_eq_lem_5150⟩ := h.polynomial_rings_prop_of_finrank_lem
  set K := coreArithmeticDef_2792 S b J t Q
  have h_le_hyp_14782 : (100 : ℝ) ≤ Q := hN.core_arithmetic_le_lem_5358
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by linarith
  have h_lt_hyp_320 : (0 : ℝ) < (Q : ℝ) ^ 60 := by positivity
  have h_step_hyp_45786 : ∀ i, i ≤ 200 → (Q : ℝ) ^ i ≤ t := fun i hi =>
    (pow_le_pow_right₀ h_step_hyp_9322 hi).trans h.prop_fld_270
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have h_le_hyp_14672 : (K.k : ℝ) = (Q : ℝ) ^ 122 := by simp [K, coreArithmeticDef_2792]
  have core_arithmetic_eq_lem_17526 : (K.k : ℝ) ≤ t := h_le_hyp_14672 ▸ h_step_hyp_45786 122 (by norm_num)
  have core_arithmetic_eq_lem_1694 : 2 ≤ K.k := hN.nodes.1
  have h_lt_hyp_660 : 0 < K.k := by omega
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ K.k := by exact_mod_cast h_lt_hyp_660
  have hJ1 : (1 : ℝ) ≤ J := hN.core_arithmetic_eventually_lem_60
  have hρ : (K.ρ₀ : ℝ) ≤ t ^ (b + 16) := Nat.floor_le (by positivity)
  have val_fld_4140 : t ^ b ≤ K.coreArithmeticDef_152 := by
    change t ^ b ≤ (S.lam : ℝ)
    rw [h.num.lam]
    exact Nat.le_ceil _
  have hE : K.mvpolyPolyFinrankDef 60 = K.coreArithmeticDef_152 / (Q : ℝ) ^ 60 := rfl
  have h_dvd_hyp_98 : 8 * (Q : ℝ) ^ 60 ≤ t := by
    have e : (Q : ℝ) ^ 61 = (Q : ℝ) ^ 60 * Q := by ring
    nlinarith [h_step_hyp_45786 61 (by norm_num)]
  have h_eq_hyp_322 : 2 + √(12 * (K.ρ₀ : ℝ) + 8) ≤ K.mvpolyPolyFinrankDef 60 :=
    hE ▸ core_arithmetic_le_lem_4100 h.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_910 (one_le_pow₀ h_step_hyp_9322) h_dvd_hyp_98 val_fld_4140 hρ
  have h_sum_hyp_8 : K.mvpolyPolyFinrankDef 60 + 1 + K.coreArithmeticDef_152 * √(n / K.k) ≤ 2 * K.mvpolyPolyFinrankDef 60 := by
    have hnk : (n : ℝ) * (4 * ((Q : ℝ) ^ 60) ^ 2) ≤ K.k := by
      have hn : (n : ℝ) ≤ Q := hN.core_arithmetic_le_lem_3926
      have h_lt_hyp_664 : (0 : ℝ) < (Q : ℝ) ^ 120 := by positivity
      rw [h_le_hyp_14672, show ((Q : ℝ) ^ 60) ^ 2 = (Q : ℝ) ^ 120 by ring,
        show (Q : ℝ) ^ 122 = (Q : ℝ) ^ 120 * (Q * Q) by ring]
      nlinarith [mul_le_mul hn (by linarith : (4 : ℝ) ≤ Q) (by norm_num) (by linarith)]
    have val_prod_le_lem_4 : t ≤ t ^ b := le_self_pow₀ core_arithmetic_eq_lem_1284 (by have := h.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_910; omega)
    have h2 : 2 * (Q : ℝ) ^ 60 ≤ K.coreArithmeticDef_152 := by linarith
    have := core_arithmetic_le_lem_4726 h_lt_hyp_320 (by positivity) hnk h2
    rw [hE]
    linarith
  intro σ _ _ Z z α γ a y core_arithmetic_prop_lem_2620
  have hfin : A.ConvexMeasureReductionNs2 y := core_arithmetic_prop_lem_2620.rep.1.1
  obtain ⟨F⟩ := h_step_hyp_17404 Z z α γ y K.ρ₀ K.k K.k (fun v : Fin K.k => -((v : ℕ) : ℤ) - 1) 0 core_arithmetic_prop_lem_2620.val_fld_160
    core_arithmetic_prop_lem_2620.ne (fun v w e => Fin.ext (by simpa using e))
    (fun v => by have := v.isLt; rw [abs_le]; constructor <;> omega) h_lt_hyp_660 hfin core_arithmetic_prop_lem_2620.card_eq_lem_318.1
  have h_step_hyp_7150 : ∀ u : ℕ, F.MatrixLinearNs106 ((u : ℤ), 1) := fun u =>
    ⟨isCoprime_one_right, one_ne_zero, fun v => by dsimp only; omega⟩
  have hsum : ∑ x, (a x : ℝ) ≤ t ^ 3 :=
    core_arithmetic_prop_lem_2620.sum_le.trans ((h_step_hyp_45786 28 (by norm_num)).trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num)))
  have hnum := fun (u : ℕ) (hu : (u : ℝ) ≤ Real.exp J) =>
    CoreArithmeticNs2066.core_arithmetic_eq_lem_9074 F S b C J t a _ _ _ ((u : ℤ), 1) h.num h.matrix_linear_mem_of_mvpoly_poly_lem_134 h.core_arithmetic_le_lem_538 core_arithmetic_prop_lem_2620.ne core_arithmetic_prop_lem_2620.val_fld_160.1 hfin
      core_arithmetic_prop_lem_2620.rep.2 hsum core_arithmetic_prop_lem_2620.abs_lt_lem_508 ⟨h_lt_hyp_660, core_arithmetic_eq_lem_17526.trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))⟩
      (core_arithmetic_eq_lem_17526.trans (le_self_pow₀ core_arithmetic_eq_lem_1284 (by norm_num))) hρ core_arithmetic_prop_lem_2620.card_eq_lem_318.2 (h_step_hyp_7150 u) (core_arithmetic_le_of_exp_lem_12 hJ1 hu)
  refine ⟨fun u => F.IsAbsExistsPred8 ((u : ℤ), 1), fun u hu => ?_, ?_⟩
  · have val_fld_2332 : z γ - z α ≤ -t ^ 2 := by
      have := core_arithmetic_prop_lem_2620.abelian_heights_eq_lem_3072
      change z γ + t ^ 2 ≤ z α at this
      linarith
    have hπ : (K.k : ℝ) * Real.exp (z γ - z α) ≤ K.π := exp_le_lem_510 h_step_hyp_47672 hJ1 matrix_linear_eq_lem_5150 core_arithmetic_eq_lem_17526 val_fld_2332
    obtain ⟨-, hD, -, hrep⟩ := hnum u hu
    have fib := cardDef_78 F S ((u : ℤ), 1) hfin (h_step_hyp_7150 u)
    have h_eq_hyp_5202 := h_step_hyp_60222 S _ _ _ _ _ _ (K.k : ℝ≥0) hrep
    rw [smul_inv_smul₀ (by exact_mod_cast h_lt_hyp_660.ne' : (K.k : ℝ≥0) ≠ 0)] at h_eq_hyp_5202
    refine ⟨⟨fib.1, fib.2.1.mono (by have := hN.nodes.2.1; omega), hD.trans ?_⟩, ?_⟩
    · change J ^ 2 ≤ ((2 : ℕ) : ℝ) * J ^ 2
      push_cast
      nlinarith [sq_nonneg J]
    · refine h_step_hyp_34918 S _ _ _ _ _ _ _ _ _ h_eq_hyp_5202 ?_ ?_ ?_
      · rw [NNReal.coe_natCast]
        exact mul_le_mul_of_nonneg_left h_sum_hyp_8 (Nat.cast_nonneg _)
      · push_cast
        linarith
      · change ((1 : ℕ) : ℝ) * J ^ 6 + J ^ 5 ≤ ((2 : ℕ) : ℝ) * J ^ 6
        push_cast
        linarith [pow_le_pow_right₀ hJ1 (by norm_num : 5 ≤ 6)]
  · obtain ⟨τ₀, h_le_hyp_8702, h_step_hyp_28184, h_step_hyp_26058⟩ := h_step_hyp_55878 F S hfin core_arithmetic_eq_lem_1694 fun v => by omega
    have h_le_hyp_7034 : F.matrixLinearDef_434 S ≤ J ^ (3 / 2 : ℝ) := (hnum 0 (by simpa               using (Real.exp_pos J).le)).1
    have h_step_hyp_56812 := h_step_hyp_41084 S τ₀ (J ^ (3 / 2 : ℝ)) 1 h_le_hyp_8702 one_pos fun s          => (h_step_hyp_28184 s).trans h_le_hyp_7034
    have hμ : 2 * J ^ (3 / 2 : ℝ) / 1 ≤ K.μ := by
      have h1 : J ^ (3 / 2 : ℝ) ≤ J ^ 2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      have h2 : (2 : ℝ) ≤ J ^ 4 :=
        le_trans (by linarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_718]) (le_self_pow₀ hJ1                (by norm_num))
      change _ ≤ J ^ 6
      rw [div_one, show J ^ 6 = J ^ 2 * J ^ 4 by ring]
      nlinarith [sq_nonneg J]
    have hX : norm_integral_eq_of_measurable_lem (F.IsAbsExistsPred8 (0, 1)).matrix_linear_eq_lem_3254 / K.k ≤ K.ρ₀ := by
      rw [div_le_iff₀ (by positivity)]
      have := CoreArithmeticNs1568.matrix_linear_le_lem_668 (cardDef_78 F S (0, 1) hfin (h_step_hyp_7150 0)).2.1
      push_cast at this
      linarith
    refine h_step_hyp_41158 S _ _ _ _ h_step_hyp_56812 hμ fun q _ hq m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have core_arithmetic_eq_lem_15176 : padicValInt (q : ℕ) (((q : ℕ) ^ m : ℕ) : ℤ) = m := by
        have := Fact.mk q.2
        rw [padicValInt.of_nat, padicValNat.prime_pow]
      have hs := h_step_hyp_26058 q ((q : ℕ) ^ m) (pow_pos q.2.pos m)
      simp only [core_arithmetic_eq_lem_15176, NNReal.coe_natCast] at hs
      exact hs.trans (core_arithmetic_le_lem_2950 (Nat.one_le_cast.2 hm) schemes_curves_mem_lem_272 hX                     (Nat.cast_nonneg _) hq h_eq_hyp_322)

end CoreArithmeticNs490

end ExplicitBounds.CoreArithmeticNs3364
