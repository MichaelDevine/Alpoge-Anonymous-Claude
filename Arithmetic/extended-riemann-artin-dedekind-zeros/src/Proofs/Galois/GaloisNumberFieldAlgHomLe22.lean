module

public import Proofs.General.AuxLeLemmas196

@[expose] public section

open scoped NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2327

open aux_sym_10207 aux_sym_10207.AuxNs214 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_sym_5624 (w₀ : AuxNs1686 L) (ϖ : 𝓞 L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (h_step_10314 : β₀ ≤ 1 / 100) (C : ℝ)
    {ϑ δ : ℝ} (aux_sym_4395 : 0 < ϑ) (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W aux_sym_5425 K₀ : ℝ, 0 ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ((N * n * M * ((aux_sym_74 n + 1) * 2 ^ aux_sym_3966 A x) : ℕ) : ℝ) ≤ 61 * K₀ →
    (2 : ℝ) ^ aux_sym_3966 A x / (64 * n) * auxDef_741 (Fintype.card (L ≃ₐ[ℚ] L)) n * W -
        Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (aux_sym_74 n + 1) * (4 * n) ≤ aux_sym_5425 →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ lq h_step_225 : ℝ, x ^ 2 ≤ lq → lq ≤ 2 * x ^ 2 → x ^ 2 ≤ h_step_225 →
    h_step_225 ≤ lq + aux_decl_411 w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      aux_sym_1499 (aux_sym_3966 A x) (64 * n) (aux_sym_2818 N n M)
          (logDef_116 (Fintype.card (L ≃ₐ[ℚ] L)) n (aux_sym_2818 N n M)
            (h * W * h_step_225 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (intermediateFieldAlgHomDef_23 w₀ ϖ) eL) (x ^ c₀) ≤
        h * aux_sym_5425 * lq + K₀ * h * n ^ 2 *
          (1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + aux_decl_411 w₀ ϖ + |intermediateFieldAlgHomDef_23 w₀ ϖ| + 1) * Real.log n +
            δ * Real.log x) := by
  classical
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := by exact_mod_cast Fintype.card_pos
  have aux_sym_7610 : 0 ≤ aux_decl_411 w₀ ϖ := by
    unfold aux_decl_411
    have : 0 ≤ Real.log (max (intermediateFieldAlgHomDef_12 w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hc0 : 0 < 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) := by positivity
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) aux_sym_4395).bound hc0)
  refine ⟨max (max x₁ 3) (max (max (Real.exp (1 / ϑ))
    ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488))))
    (max ((4 * A + 28) / (δ / 488)) (5 * |intermediateFieldAlgHomDef_23 w₀ ϖ| / (δ / 488)))), ?_⟩
  intro x hx n hn1 hxn h_step_31443 N M hN hM hPa W aux_sym_5425 K₀ h_step_30850 h_step_32225 hK h_step_16388 h h_step_23650 h_step_52184 lq h_step_225 h_step_22283 h_step_34006
    h_step_29727 h_step_52685 ν h_step_12390 h_step_38248 eL h_step_1559 h_step_26331
  have hxa := le_trans (le_max_left _ _) hx
  have hxb := le_trans (le_max_right _ _) hx
  have h_step_37100 : x₁ ≤ x := le_trans (le_max_left _ _) hxa
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hxa
  have hxc := le_trans (le_max_left _ _) hxb
  have hxd := le_trans (le_max_right _ _) hxb
  have hxe : Real.exp (1 / ϑ) ≤ x := le_trans (le_max_left _ _) hxc
  have h_step_41488 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) / (128 * (δ / 488)) ≤ x :=
    le_trans (le_max_right _ _) hxc
  have hxA : (4 * A + 28) / (δ / 488) ≤ x := le_trans (le_max_left _ _) hxd
  have h_step_48453 : 5 * |intermediateFieldAlgHomDef_23 w₀ ϖ| / (δ / 488) ≤ x := le_trans (le_max_right _ _) hxd
  rw [div_le_iff₀ (by positivity)] at h_step_41488 hxA h_step_48453
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_step_51966 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have h_step_19894 : 1 / ϑ ≤ Real.log x := by
    rw [← Real.log_exp (1 / ϑ)]; exact Real.log_le_log (Real.exp_pos _) hxe
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have aux_sym_1930 : (0 : ℝ) < n := by linarith
  have h_step_31351 : 1 ≤ Real.log n := by
    have h1 : Real.log (x ^ ϑ) ≤ Real.log n := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxn
    rw [Real.log_rpow hx0] at h1
    have h2 : ϑ * (1 / ϑ) ≤ ϑ * Real.log x := mul_le_mul_of_nonneg_left h_step_19894 aux_sym_4395.le
    rw [mul_one_div_cancel aux_sym_4395.ne'] at h2
    linarith
  have hlo : 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3 ≤ δ / 488 * n := by
    have h1 := hx₁ x h_step_37100
    have aux_sym_7858 : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), aux_sym_7858] at h1
    have h2 : Real.log x ^ 3 ≤ 32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n :=
      (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left hxn hc0.le))
    calc 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log x ^ 3
        ≤ 13 / 32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (32 * (δ / 488) / (13 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)) * n) := by gcongr
      _ = δ / 488 * n := by field_simp
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hN hn1) hM : 1 * 1 * 1 ≤ N * n * M)
  have h_step_32314 : ((N * n * M : ℕ) : ℝ) ≤ x ^ c₀ := by
    refine hPa.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
    linarith [le_abs_self aQ]
  have hxS : x ≤ x ^ c₀ := by
    conv_lhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ])
  have h_step_6786 : 1024 * x ^ 7 ≤ (2 : ℝ) ^ aux_sym_3966 A x := by
    have h1 := aux_le_lem_4640 hA hx1
    have h2 : x ^ (7 : ℝ) ≤ x ^ (2 * A + 7) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h3 : x ^ (7 : ℝ) = x ^ (7 : ℕ) := by exact_mod_cast Real.rpow_natCast x 7
    rw [h3] at h2; linarith
  have hg : (aux_sym_3966 A x : ℝ) ≤ (4 * A + 25) * x := by
    have h1 := aux_le_lem_10571 hA hx1
    have h2 : Real.logb 2 x ≤ 2 * x := by
      rw [Real.logb]
      have aux_sym_7560 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h_step_13788 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
      rw [div_le_iff₀ (by linarith)]
      have h4 := mul_lt_mul_of_pos_left aux_sym_7560 (by linarith : (0 : ℝ) < 2 * x)
      linarith only [h4, h_step_13788]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * A + 7)
    linarith only [h1, h3, hx1]
  have hg0 : (0 : ℝ) ≤ (aux_sym_3966 A x : ℝ) := Nat.cast_nonneg _
  have hnp : ((auxDef_741 (Fintype.card (L ≃ₐ[ℚ] L)) n : ℕ) : ℝ) =
      26 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * n * (50 * n + 1) := by
    have h2 : aux_sym_74 n * (aux_sym_74 n + 1) / 2 = 25 * n * (50 * n + 1) := by
      unfold aux_sym_74; exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
    unfold auxDef_741; rw [h2]; unfold aux_sym_74; push_cast; ring
  have h_step_27993 : ((aux_sym_2818 N n M : NNReal) : ℝ) = (Real.sqrt ((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold aux_sym_2818
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (by linarith) _), Real.rpow_neg (by linarith),
      Real.sqrt_eq_rpow]
  unfold aux_sym_1499 logDef_116
  rw [h_step_27993, hnp]
  rw [hnp] at h_step_16388
  simp only [div_inv_eq_mul]
  simp only [aux_sym_74, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow]
    at h_step_16388 hK hP1 h_step_32314 h_step_32225 ⊢
  have hss : Real.sqrt ((N : ℝ) * n * M) * Real.sqrt ((N : ℝ) * n * M) = (N : ℝ) * n * M :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt ((N : ℝ) * n * M) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hP1
  generalize hcc : intermediateFieldAlgHomDef_23 w₀ ϖ = cc at *
  generalize h_step_28209 : aux_decl_411 w₀ ϖ = aux_sym_7829 at *
  generalize hsg : Real.sqrt ((N : ℝ) * n * M) = s at *
  generalize h_step_38128 : (N : ℝ) * n * M = P at *
  generalize aux_sym_4448 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d at *
  generalize h_step_7668 : (2 : ℝ) ^ aux_sym_3966 A x = T at *
  generalize h_step_52683 : x ^ c₀ = S at *
  generalize hgg : (aux_sym_3966 A x : ℝ) = g at *
  generalize aux_sym_6613 : (n : ℝ) = m at *
  clear hx hxa hxb hxc hxd hx₁ hc0 h_step_27993 hxe h_step_19894 h_step_37100 h_step_31443
  have hm : (1 : ℝ) ≤ m := hn
  have hm0 : (0 : ℝ) < m := by linarith only [hm]
  have hs0 : (0 : ℝ) < s := by linarith only [hs1]
  have hP0 : (0 : ℝ) < P := by linarith only [hP1]
  have aux_sym_6653 : (0 : ℝ) < d := by linarith only [aux_sym_1538]
  have aux_sym_4786 : (0 : ℝ) < T := by have := pow_pos hx0 7; linarith only [this, h_step_6786]
  have hS1 : (1 : ℝ) ≤ S := by linarith only [hxS, hx1]
  have hS0 : (0 : ℝ) < S := by linarith only [hS1]
  have aux_sym_8602 : (0 : ℝ) < h := by linarith only [h_step_23650]
  have h_step_49658 : (0 : ℝ) ≤ lq := by have := pow_pos hx0 2; linarith only [this, h_step_22283]
  have h_step_7412 : 0 ≤ Real.log m := by linarith only [h_step_31351]
  have hsP : s ≤ P := by
    have := mul_le_mul_of_nonneg_left hs1 hs0.le; linarith only [this, hss]
  have hε : (0 : ℝ) < δ / 488 := by positivity
  have aux_sym_8407 : h * lq * (d * P * (50 * m + 1) * (4 * m)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    have h_step_13333 : x ≤ x ^ 5 := le_self_pow₀ hx1 (by norm_num)
    have aux_sym_5270 : d ≤ 128 * (δ / 488) * x ^ 5 := by
      have := mul_le_mul_of_nonneg_right h_step_13333 (by positivity : (0 : ℝ) ≤ 128 * (δ / 488))
      linarith only [this, h_step_41488]
    have aux_sym_1224 : 8 * x ^ 2 * d ≤ 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) :=
      mul_le_mul_of_nonneg_left aux_sym_5270 (by positivity)
    have h_step_1827 : 1024 * x ^ 7 * (δ / 488) ≤ T * (δ / 488) := mul_le_mul_of_nonneg_right h_step_6786 hε.le
    have h_step_44426 : 8 * x ^ 2 * (128 * (δ / 488) * x ^ 5) = 1024 * x ^ 7 * (δ / 488) := by ring
    have aux_sym_4229 : lq * d ≤ 2 * x ^ 2 * d := mul_le_mul_of_nonneg_right h_step_34006 aux_sym_6653.le
    have h_step_11393 : T * (δ / 488) ≤ T * (δ / 488) * m := le_mul_of_one_le_right (by positivity) hm
    have aux_sym_3657 : lq * d * 4 ≤ T * (δ / 488) * m := by linarith only [aux_sym_1224, h_step_1827, h_step_44426, aux_sym_4229, h_step_11393]
    calc h * lq * (d * P * (50 * m + 1) * (4 * m))
        = (h * P * (50 * m + 1) * m) * (lq * d * 4) := by ring
      _ ≤ (h * P * (50 * m + 1) * m) * (T * (δ / 488) * m) :=
          mul_le_mul_of_nonneg_left aux_sym_3657 (by positivity)
      _ = P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by ring
  have h_step_4308 : 0 ≤ aux_sym_7829 * m + Real.log x ^ 3 :=
    add_nonneg (mul_nonneg aux_sym_7610 hm0.le) (pow_nonneg (by linarith only [h_step_51966]) 3)
  have aux_sym_6691 : 13 / 32 * d * (50 * m + 1) * T * h * W * (aux_sym_7829 * m + Real.log x ^ 3) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (13 / 32 * d * aux_sym_7829 + δ / 488) := by
    have aux_sym_3055 : 13 / 32 * d * (50 * m + 1) * T * h * W * (aux_sym_7829 * m + Real.log x ^ 3) ≤
        13 / 32 * d * (50 * m + 1) * T * h * (P * m) * (aux_sym_7829 * m + Real.log x ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_32225 (by positivity)) h_step_4308
    have aux_sym_2416 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m)
    linarith only [aux_sym_3055, aux_sym_2416]
  have hTs : T / (64 * m) * s ≤ P * (50 * m + 1) * T * m ^ 2 := by
    have t1 : T / (64 * m) ≤ T := div_le_self aux_sym_4786.le (by linarith only [hm])
    have t2 : 1 ≤ (50 * m + 1) * m ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith only [hm]) (one_le_pow₀ hm)
    calc T / (64 * m) * s ≤ T * P := mul_le_mul t1 hsP hs0.le aux_sym_4786.le
      _ ≤ T * P * ((50 * m + 1) * m ^ 2) := le_mul_of_one_le_right (by positivity) t2
      _ = P * (50 * m + 1) * T * m ^ 2 := by ring
  have hY : S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 ≤ δ / 488 * h := by
    have p1 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have p2 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have aux_sym_838 : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have aux_sym_2364 : S ^ 48 ≤ S ^ 50 := pow_le_pow_right₀ hS1 (by norm_num)
    have aux_sym_1323 : g * S ^ 46 ≤ (4 * A + 25) * S * S ^ 46 :=
      mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hxS (by linarith only [hA])))
        (by positivity)
    have q0 : x * (δ / 488) ≤ δ / 488 * S := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hxS hε.le
    have aux_sym_1492 : (4 * A + 28) * S ^ 47 ≤ δ / 488 * S * S ^ 47 :=
      mul_le_mul_of_nonneg_right (hxA.trans q0) (by positivity)
    have e1 : (4 * A + 25) * S * S ^ 46 = (4 * A + 25) * S ^ 47 := by ring
    have e2 : δ / 488 * S * S ^ 47 = δ / 488 * S ^ 48 := by ring
    have aux_sym_4257 : δ / 488 * S ^ 48 ≤ δ / 488 * h := mul_le_mul_of_nonneg_left (aux_sym_2364.trans h_step_52184) hε.le
    linarith only [p1, p2, aux_sym_838, aux_sym_1323, aux_sym_1492, aux_sym_4257, e1, e2]
  have h_step_33655 : 0 ≤ S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46 := by positivity
  have aux_sym_9087 : T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (δ / 488) := by
    calc _ ≤ (P * (50 * m + 1) * T * m ^ 2) * (δ / 488 * h) :=
          mul_le_mul hTs hY h_step_33655 (by positivity)
      _ = _ := by ring
  have hy1 : 1 ≤ 2 * h * S ^ 5 * s := by
    have h0 : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have h1 : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le h_step_23650 h0
    have h2 : 1 ≤ h * S ^ 5 * s := one_le_mul_of_one_le_of_one_le h1 hs1
    linarith only [h2]
  have h_step_54353 : 0 ≤ h * s * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 * s) :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (Real.log_nonneg hy1))
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ 4050 * d * m ^ 4 := by
    have hdm : 1 ≤ d * m ^ 4 := one_le_mul_of_one_le_of_one_le aux_sym_1538 (one_le_pow₀ hm)
    nlinarith only [sq_nonneg (ν - (3 * eL + 2)), mul_nonneg h_step_1559 (by linarith only [h_step_26331] : (0 : ℝ) ≤ 1 - eL), h_step_26331, h_step_1559, h_step_38248, hdm]
  have hr : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt aux_sym_8602.le
  have h_step_4531 : S ^ 25 ≤ Real.sqrt h := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ S ^ 25)]
    exact Real.sqrt_le_sqrt (by calc (S ^ 25) ^ 2 = S ^ 50 := by ring
                                   _ ≤ h := h_step_52184)
  have h_step_16264 : Real.log (2 * h * S ^ 5 * s) ≤ 2 * (Real.sqrt h * S ^ 4) := by
    have hy0 : 0 < 2 * h * S ^ 5 * s := by linarith only [hy1]
    have l1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
    rw [Real.log_sqrt hy0.le] at l1
    have aux_sym_1247 : Real.sqrt (2 * h * S ^ 5 * s) ≤ Real.sqrt h * S ^ 4 := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt h * S ^ 4)]
      apply Real.sqrt_le_sqrt
      have e : (Real.sqrt h * S ^ 4) ^ 2 = h * S ^ 8 := by
        rw [mul_pow, Real.sq_sqrt aux_sym_8602.le]; ring
      rw [e]
      have u0 : 2 * s ≤ S * S := mul_le_mul (by linarith only [hxS, hx3] : (2 : ℝ) ≤ S) (hsP.trans h_step_32314) hs0.le hS0.le
      have u1 := mul_le_mul_of_nonneg_left u0 (by positivity : (0 : ℝ) ≤ S ^ 5)
      have aux_sym_8753 : S ^ 7 ≤ S ^ 8 := pow_le_pow_right₀ hS1 (by norm_num)
      have aux_sym_10939 : S ^ 5 * (S * S) = S ^ 7 := by ring
      have u4 := mul_le_mul_of_nonneg_left (show S ^ 5 * (2 * s) ≤ S ^ 8 by linarith only [u1, aux_sym_8753, aux_sym_10939]) aux_sym_8602.le
      linarith only [u4]
    linarith only [l1, aux_sym_1247]
  have h_step_49397 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤ δ / 488 * h := by
    have v1 : |cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s)) ≤
        |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_16264 (by positivity)) (abs_nonneg _)
    have v2 : 2 * |cc| ≤ δ / 488 * S := by
      have := mul_le_mul_of_nonneg_right hxS hε.le
      linarith only [this, h_step_48453, abs_nonneg cc]
    have v3 : S ^ 10 ≤ Real.sqrt h := (pow_le_pow_right₀ hS1 (by norm_num)).trans h_step_4531
    have aux_sym_5719 : 2 * |cc| * S ^ 9 ≤ δ / 488 * S ^ 10 := by
      have := mul_le_mul_of_nonneg_right v2 (by positivity : (0 : ℝ) ≤ S ^ 9)
      calc 2 * |cc| * S ^ 9 ≤ δ / 488 * S * S ^ 9 := this
        _ = δ / 488 * S ^ 10 := by ring
    have aux_sym_3314 : δ / 488 * S ^ 10 * Real.sqrt h ≤ δ / 488 * Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v3 hε.le) (Real.sqrt_nonneg h)
    have v6 := mul_le_mul_of_nonneg_right aux_sym_5719 (Real.sqrt_nonneg h)
    have hr' : δ / 488 * Real.sqrt h * Real.sqrt h = δ / 488 * h := by rw [mul_assoc, hr]
    have aux_sym_1340 : |cc| * (S ^ 5 * (2 * (Real.sqrt h * S ^ 4))) = 2 * |cc| * S ^ 9 * Real.sqrt h := by ring
    linarith only [v1, aux_sym_3314, v6, hr', aux_sym_1340]
  have h_step_6105 : T / (64 * m) * s * (|cc| * (S ^ 5 * Real.log (2 * h * S ^ 5 * s))) ≤
      P * (50 * m + 1) * T * m ^ 2 * (δ / 488 * h) :=
    mul_le_mul hTs h_step_49397 (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg hy1)))
      (by positivity)
  have h_step_54153 : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) ≤
      P * (50 * m + 1) * T * h * m ^ 2 * (81 / 64 * d * |cc|) := by
    have aux_sym_7014 : T / (64 * m) * s * (|cc| * (h * s * (ν + 3 * eL + 2) ^ 2)) =
        T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) := by rw [← hss]; ring
    have aux_sym_619 : T * P * |cc| * h * (ν + 3 * eL + 2) ^ 2 / (64 * m) ≤
        T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) := by gcongr
    have aux_sym_2634 : T * P * |cc| * h * (4050 * d * m ^ 4) / (64 * m) =
        4050 / 64 * (T * P * |cc| * h * d * m ^ 3) := by field_simp
    have aux_sym_6603 : 0 ≤ T * P * |cc| * h * d * m ^ 2 := by positivity
    rw [aux_sym_7014]; linarith only [aux_sym_619, aux_sym_2634, aux_sym_6603]
  have h_step_1201 : 13 / 32 * d * (50 * m + 1) * T * W ≤ aux_sym_5425 + d * P * (50 * m + 1) * (4 * m) := by
    have e : T / (64 * m) * (26 * d * m * (50 * m + 1)) * W = 13 / 32 * d * (50 * m + 1) * T * W := by
      field_simp; ring
    linarith only [h_step_16388, e]
  have m1 := mul_le_mul_of_nonneg_left h_step_1201 (by positivity : (0 : ℝ) ≤ h * lq)
  have aux_sym_1112 := mul_le_mul_of_nonneg_left h_step_52685
    (by positivity : (0 : ℝ) ≤ 13 / 32 * d * (50 * m + 1) * T * h * W)
  have h_step_45548 := mul_le_mul_of_nonneg_right (le_abs_self cc) h_step_54353
  have h_step_9935 := mul_le_mul_of_nonneg_left h_step_45548 (by positivity : (0 : ℝ) ≤ T / (64 * m) * s)
  have f1 := mul_le_mul_of_nonneg_left h_step_31351 (by positivity : (0 : ℝ) ≤ d * aux_sym_7829)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) h_step_7412) aux_sym_6653.le
  have aux_sym_2616 := mul_le_mul_of_nonneg_left h_step_31351 (by positivity : (0 : ℝ) ≤ d * |cc|)
  have aux_sym_9157 := mul_le_mul_of_nonneg_left h_step_51966 hε.le
  have g1 : 0 ≤ d * aux_sym_7829 * Real.log m := mul_nonneg (by positivity) h_step_7412
  have g2 : 0 ≤ d * |C| * Real.log m := mul_nonneg (by positivity) h_step_7412
  have aux_sym_8244 : 0 ≤ d * |cc| * Real.log m := mul_nonneg (by positivity) h_step_7412
  have aux_sym_10718 : 0 ≤ d * Real.log m := mul_nonneg aux_sym_6653.le h_step_7412
  have aux_sym_1654 : 0 ≤ δ * Real.log x := mul_nonneg hδ.le (by linarith)
  have aux_sym_5944 : 13 / 32 * d * aux_sym_7829 + 13 / 32 * d * C * Real.log m + 81 / 64 * d * |cc| +
      13 / 32000 * δ * Real.log x + 4 * (δ / 488) ≤
      (1000 * d * (|C| + aux_sym_7829 + |cc| + 1) * Real.log m + δ * Real.log x) / 61 := by
    linarith only [f1, f2, aux_sym_2616, aux_sym_9157, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654]
  have hWp : 0 ≤ 1000 * d * (|C| + aux_sym_7829 + |cc| + 1) * Real.log m + δ * Real.log x :=
    add_nonneg (mul_nonneg (by positivity) h_step_7412) aux_sym_1654
  have aux_sym_10909 := mul_le_mul_of_nonneg_left aux_sym_5944 (by positivity : (0 : ℝ) ≤ P * (50 * m + 1) * T * h * m ^ 2)
  have hB : P * (50 * m + 1) * T * h * m ^ 2 / 61 ≤ K₀ * h * m ^ 2 := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ h * m ^ 2)
    linarith only [this]
  have aux_sym_3926 := mul_le_mul_of_nonneg_right hB hWp
  have aux_sym_7858 : 13 / 32 * d * (50 * m + 1) * T *
      (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) =
      P * (50 * m + 1) * T * h * m ^ 2 *
        (13 / 32 * d * C * Real.log m + 13 / 32000 * δ * Real.log x) := by
    field_simp; ring
  have h_step_52723 : s ≠ 0 := hs0.ne'
  have h_step_54061 : m ≠ 0 := hm0.ne'
  calc _ = 13 / 32 * d * (50 * m + 1) * T * (h * W * h_step_225) +
        13 / 32 * d * (50 * m + 1) * T *
          (P * h * m ^ 2 * (C * Real.log m + δ / (1000 * d) * Real.log x)) +
        T / (64 * m) * s * (S ^ 30 + S ^ 31 + S ^ 40 + g * S ^ 46) +
        T / (64 * m) * s * (cc * (h * s * (ν + 3 * eL + 2) ^ 2 +
          S ^ 5 * Real.log (2 * h * S ^ 5 * s))) := by
        field_simp; ring
    _ ≤ _ := by
        linarith only [m1, aux_sym_1112, aux_sym_8407, aux_sym_6691, aux_sym_7858, aux_sym_9087, h_step_9935, h_step_54153, h_step_6105, aux_sym_10909, aux_sym_3926]

end aux_sym_10207.AuxNs214.AuxNs2327
