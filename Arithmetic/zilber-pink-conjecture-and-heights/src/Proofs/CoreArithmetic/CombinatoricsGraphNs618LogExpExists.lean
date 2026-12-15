module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs680

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

set_option maxHeartbeats 800000 in
theorem log_exp_exists_lem (κ : ℕ) (hκ : 10 ≤ κ) :
    ∃ c c' : ℕ, 3 * κ ≤ c ∧ ∀ (m : ℕ) (ℓ : ℝ) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (L : ℕ),
      c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc.Y ≤ 4 * sc.lo → ConvexMeasureNs326 c' sc g →
      Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
      (m : ℝ) ^ c' ≤ Real.exp (L * g.η) →
      4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η) →
      (m : ℝ) ^ c' ≤ sc.T →
      ∃ (h k : ℕ) (S G : ℝ),
        ConvexMeasureNs680 κ sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) ∧
        S ^ 3 ≤ (m : ℝ) ^ c' ∧ sc.τ ≤ tau_2 S ∧ sc.e ≤ ((m : ℝ) ^ 30)⁻¹ ∧
        (∀ matrix_linear_exists_lem_1364 : ℕ, sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ matrix_linear_exists_lem_1364 → Real.log matrix_linear_exists_lem_1364 ≤ m * ℓ ^ 2 →
          ConvexMeasureNs1712 κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) (2 * m) matrix_linear_exists_lem_1364) ∧
        (∀ q : ℕ, sc.Y * (g.β * sc.T) ^ c' ≤ q → Real.log q ≤ m * ℓ ^ 2 →
          ConvexMeasureNs1712 κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) 1 q) := by
  refine ⟨40 * κ + 2, 10 ^ 7 * κ ^ 3, by omega, ?_⟩
  intro m ℓ sc g L abs_eq_lem_1044 h_le_hyp_12394 hn h_eq_hyp_9586 hR h_log_hyp_74 h_mem_hyp_1648 h_cont_hyp_6 hη h_le_hyp_3356 htop hT
  obtain ⟨⟨he, h_mem_hyp_2884⟩, hK, h_le_hyp_7728, h_step_hyp_55652, hlo, hΛ, hfl, h_step_hyp_14172, h_mem_hyp_2592⟩ := hR
  set c' := 10 ^ 7 * κ ^ 3 with hc'
  set a := 40 * κ * κ + 40 * κ + 4 with ha
  have core_arithmetic_eq_lem_1694 : 100 ≤ κ * κ := by nlinarith
  have prop_fld_1940 : 1000 ≤ κ * κ * κ := by nlinarith
  have h_step_hyp_49716 : c' = 10 ^ 7 * (κ * κ * κ) := by rw [hc']; ring
  have polynomial_rings_eq_lem_774 : (40 * κ + 1) * κ ≤ c' := by rw [h_step_hyp_49716]; nlinarith
  have norm_le_lem_540 : a + (a + 40 * κ) * κ ≤ c' := by rw [h_step_hyp_49716, ha]; nlinarith
  have hq3 : 2000 * κ * 1000 ≤ c' := by rw [h_step_hyp_49716]; nlinarith
  have hq4 : 40 * κ * 20 ≤ c' := by rw [h_step_hyp_49716]; nlinarith
  have h_le_hyp_872 : a + 3 ≤ c' := by nlinarith
  have h_lt_hyp_44 : 40 * κ * 3 ≤ c' := by nlinarith
  have h_step_hyp_9584 : 40 * κ + 2 + 3 ≤ c' := by nlinarith
  have h_le_hyp_11334 : 10 ^ 6 ≤ c' := by rw [h_step_hyp_49716]; nlinarith
  have h_le_hyp_6612 : 40 * κ * κ ≤ c' := by rw [h_step_hyp_49716]; nlinarith
  have h_le_hyp_1042 : 40 * κ + 4 ≤ a := by rw [ha]; nlinarith
  have h_le_hyp_7122 : 40 * κ * κ ≤ a := by rw [ha]; nlinarith
  have hmN : 10 ^ 6 ≤ m := le_trans h_le_hyp_11334 abs_eq_lem_1044
  have hm : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hmN
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_48596 : (m : ℝ) ≤ (m : ℝ) ^ c' := le_self_pow₀ hm1 (by omega)
  have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := h_step_hyp_48596.trans hT
  have h_step_hyp_6634 : ∀ p q : ℕ, p ≤ q → (m : ℝ) ^ p ≤ sc.T ^ q := fun p q hpq =>
    (pow_le_pow_left₀ hm0.le h_le_hyp_7224 p).trans (pow_le_pow_right₀ val_fld_5822 hpq)
  have h_prime_mem_hyp_6 : ∀ p : ℕ, p ≤ c' → sc.T ^ p ≤ g.β := fun p hp => (pow_le_pow_right₀ val_fld_5822 hp).trans h_step_hyp_55652
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := g.val_fld_5168
  set B := g.β * sc.T with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have hB0 : (0 : ℝ) < B := by linarith
  have h_step_hyp_44922 : sc.T ≤ B := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_2972
  have h_abs_le_hyp_60 : (m : ℝ) ≤ B := h_le_hyp_7224.trans h_step_hyp_44922
  have h_eq_hyp_7758 : ∀ p : ℕ, p ≤ c' → B ^ p ≤ B ^ c' := fun p hp => pow_le_pow_right₀ hB1 hp
  have coeff_ne_zero_of_val_lem : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := coeff_ne_zero_of_val_lem
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := ((sc.computable_exists_lem_38 P₀ hP₀).1).trans (sc.computable_exists_lem_38 P₀ hP₀).2
  have h_le_hyp_15048 : 0 < sc.lo := lt_of_lt_of_le (by positivity) hlo
  have h_log_le_hyp_1030 : (c' : ℝ) * Real.log B ≤ ℓ := by
    rw [← Real.log_pow]
    calc Real.log (B ^ c') ≤ Real.log sc.Y := Real.log_le_log (by positivity) (hlo.trans h_le_hyp_11400)
      _ ≤ ℓ := h_log_hyp_74
  have h_log_le_hyp_1212 : 1 ≤ Real.log B := by
    have h1 : Real.exp 1 ≤ B := by linarith [Real.exp_one_lt_d9, sc.artin_galois_le_lem_1846]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) h1
  have h_le_hyp_11486 : (10 : ℝ) ^ 6 ≤ (c' : ℝ) := by exact_mod_cast h_le_hyp_11334
  have h_le_hyp_3560 : 200 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left h_log_le_hyp_1212 (by positivity : (0 : ℝ) ≤ c')
    linarith
  have h_log_hyp_370 : ∀ p : ℕ, p ≤ c' → (p : ℝ) * Real.log B ≤ ℓ := fun p hp =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)).trans h_log_le_hyp_1030
  set ev := Real.exp ((L : ℝ) * g.η) with matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_step_hyp_13654 : 0 < ev := Real.exp_pos _
  have h_eventually_hyp_214 : (m : ℝ) ^ c' ≤ ev := h_le_hyp_3356
  set wd := g.β * ev * (m : ℝ) ^ (40 * κ + 2) with h_deriv_hyp_20
  have h_eq_hyp_7906 : 0 < wd := mul_pos (mul_pos h_ne_zero_hyp_1696 h_step_hyp_13654) (pow_pos hm0 _)
  have h_eq_hyp_3876 : ev ≤ Real.exp (g.K * g.η) := by
    have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm1)
        (one_le_pow₀ (n := 40 * κ + 2) hm1)
      linarith
    have h2 : g.β * ev ≤ g.β * Real.exp (g.K * g.η) :=
      calc g.β * ev = g.β * ev * 1 := by ring
        _ ≤ g.β * ev * (4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * ((m : ℝ) ^ 2 * wd) := by rw [h_deriv_hyp_20]; ring
        _ ≤ _ := htop
    exact le_of_mul_le_mul_left h2 h_ne_zero_hyp_1696
  have h_le_hyp_6394 : ev ≤ sc.T := h_eq_hyp_3876.trans h_le_hyp_7728
  have h_step_hyp_13008 : 4 * ((m : ℝ) ^ 2 * wd) ≤ B := htop.trans (mul_le_mul_of_nonneg_left h_le_hyp_7728 h_ne_zero_hyp_1696.le)
  set S := (m : ℝ) ^ (40 * κ) with hS
  have hS0 : 0 < S := pow_pos hm0 _
  have h_le_hyp_5492 : (m : ℝ) ≤ S := le_self_pow₀ hm1 (by omega)
  have hSB : S ≤ B ^ (40 * κ) := pow_le_pow_left₀ hm0.le h_abs_le_hyp_60 _
  have hX : 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B ^ (40 * κ + 1) :=
    calc 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B * B ^ (40 * κ) :=
          mul_le_mul h_step_hyp_13008 hSB hS0.le hB0.le
      _ = B ^ (40 * κ + 1) := by ring
  have hXκ : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ B ^ c' := by
    refine (pow_le_pow_left₀ (by positivity) hX κ).trans ?_
    rw [← pow_mul]
    exact h_eq_hyp_7758 _ polynomial_rings_eq_lem_774
  have h_log_hyp_372 : Real.log S ≤ ℓ := by
    rw [hS, Real.log_pow]
    refine le_trans ?_ (h_log_hyp_370 (40 * κ) (by omega))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm0 h_abs_le_hyp_60) (by positivity)
  set G := B ^ (2000 * κ) with hG
  have h_log_le_hyp_990 : Real.log G ≤ ℓ := by
    rw [hG, Real.log_pow]
    exact h_log_hyp_370 _ (by omega)
  set k := m ^ a with hk
  have h_le_hyp_14672 : (k : ℝ) = (m : ℝ) ^ a := by rw [hk]; push_cast; ring
  have hA1 : m ^ 6 < 2 ^ (Nat.log 2 (m ^ 6) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hA2 : 2 ^ Nat.log 2 (m ^ 6) ≤ m ^ 6 := Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega))
  have val_fld_2980 : 2 ^ (Nat.log 2 (m ^ 6) + 1) ≤ 2 * m ^ 6 := by rw [pow_succ]; linarith
  refine ⟨Nat.log 2 (m ^ 6) + 1, k, S, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_step_hyp_19120 : S ^ κ ≤ (k : ℝ) := by
      rw [h_le_hyp_14672, hS, ← pow_mul]
      exact pow_le_pow_right₀ hm1 h_le_hyp_7122
    have h_lt_hyp_200 : ∀ P ∈ sc.ω.S, (0 : ℝ) < (P : ℝ) := fun P hP =>
      lt_of_lt_of_le h_le_hyp_15048 (sc.computable_exists_lem_38 P hP).1
    exact
      { artin_galois_eq_lem_2404 := ⟨by linarith, by
            rw [hS, hG, ← pow_mul]
            calc (m : ℝ) ^ (40 * κ * 50) ≤ B ^ (40 * κ * 50) := pow_le_pow_left₀ hm0.le h_abs_le_hyp_60 _
              _ = B ^ (2000 * κ) := by ring,
          h_log_le_hyp_990.trans (h_mem_hyp_1648.trans h_le_hyp_5492), by
            rw [hG, ← pow_mul]
            exact (h_eq_hyp_7758 _ hq3).trans hΛ⟩
        m_ge := hm
        prop_fld_920 := h_le_hyp_3560
        prop_fld_428 := by
          have h1 : 200 * ℓ ≤ ℓ ^ 2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right h_le_hyp_3560 (by linarith)
          calc (200 * ℓ) ^ κ ≤ (ℓ ^ 2) ^ κ := pow_le_pow_left₀ (by linarith) h1 κ
            _ = ℓ ^ (2 * κ) := by rw [← pow_mul]
            _ ≤ ℓ ^ (40 * κ + 2) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ m := h_cont_hyp_6
        prop_fld_1102 := hκ
        prop_fld_1016 := le_refl _
        log_le_fld_66 := h_log_hyp_372
        log_le_fld_86 := h_log_le_hyp_990
        log_le_fld_20 := fun P hP => (Real.log_le_log (h_lt_hyp_200 P hP) (sc.computable_exists_lem_38 P hP).2).trans h_log_hyp_74
        thin := by
          intro P hP
          obtain ⟨h1, h2⟩ := h_step_hyp_14172 P hP
          refine ⟨h1, h2.trans ?_⟩
          have hST : S ^ κ ≤ sc.T ^ c' := by
            rw [hS, ← pow_mul]
            exact h_step_hyp_6634 _ _ h_le_hyp_6612
          have hinv : (sc.T ^ c')⁻¹ ≤ (S ^ κ)⁻¹ := inv_anti₀ (pow_pos hS0 _) hST
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        prop_fld_48 := hXκ.trans (hlo.trans hfl.le)
        prop_fld_366 := hXκ.trans hΛ
        prop_fld_36 := (pow_le_pow_left₀ (by positivity) h_step_hyp_13008 4).trans (pow_le_pow_right₀ hB1 (by omega))
        prop_fld_2196 := by
          show (S * ev) ^ κ ≤ g.β
          have h1 : S * ev ≤ sc.T ^ (40 * κ + 1) := by
            rw [pow_succ]
            exact mul_le_mul (h_step_hyp_6634 _ _ le_rfl) h_le_hyp_6394 h_step_hyp_13654.le (by positivity)
          refine (pow_le_pow_left₀ (by positivity) h1 κ).trans ?_
          rw [← pow_mul]
          exact h_prime_mem_hyp_6 _ polynomial_rings_eq_lem_774
        artin_galois_le_lem_1336 := h_step_hyp_19120
        prop_fld_1614 := by
          show 2 * ((m : ℝ) * wd) ≤ (k : ℝ) * (g.β * ev)
          rw [h_le_hyp_14672]
          have h1 : 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) ≤ (m : ℝ) ^ a :=
            calc 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 4) := by ring
              _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm1 h_le_hyp_1042
          calc 2 * ((m : ℝ) * wd) = 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [h_deriv_hyp_20]; ring
            _ ≤ (m : ℝ) ^ a * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        prop_fld_1096 := by
          show 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ev
          rw [h_le_hyp_14672]
          calc 8 * (m : ℝ) ^ a * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ a * (m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                  (by positivity)
            _ = (m : ℝ) ^ (a + 3) := by ring
            _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 h_le_hyp_872
            _ ≤ ev := h_eventually_hyp_214
        prop_fld_940 := by
          show 6 * ((m : ℝ) ^ 2 * wd) ≤ ev * (g.β * ev)
          have h1 : 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) ≤ ev :=
            calc 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 2 + 3) := by ring
              _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 h_step_hyp_9584
              _ ≤ ev := h_eventually_hyp_214
          calc 6 * ((m : ℝ) ^ 2 * wd) = 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [h_deriv_hyp_20]; ring
            _ ≤ ev * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        prop_fld_1894 := by
          show (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
          rw [h_le_hyp_14672, hS]
          calc (m : ℝ) ^ a * ((m : ℝ) ^ a * (m : ℝ) ^ (40 * κ)) ^ κ
              = (m : ℝ) ^ (a + (a + 40 * κ) * κ) := by ring
            _ ≤ sc.T ^ (a + (a + 40 * κ) * κ) := h_step_hyp_6634 _ _ le_rfl
            _ ≤ g.β := h_prime_mem_hyp_6 _ norm_le_lem_540
        prop_fld_1486 := le_refl _
        top_le := htop
        prop_fld_1322 := hη.trans (inv_anti₀ (pow_pos hm0 _) (pow_le_pow_right₀ hm1 (by omega)))
        ideal_prime_card_le_lem_2 := by exact_mod_cast hA1.le
        core_arithmetic_le_lem_2526 := by exact_mod_cast val_fld_2980
        core_arithmetic_lt_lem_774 := by
          rcases Nat.eq_zero_or_pos L with h0 | h0
          · exfalso
            have h1 : ev = 1 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h0]; simp
            have h2 : (m : ℝ) ≤ 1 := h_step_hyp_48596.trans (h_eventually_hyp_214.trans h1.le)
            linarith
          · exact h0 }
  · rw [hS, ← pow_mul]
    exact pow_le_pow_right₀ hm1 h_lt_hyp_44
  · show sc.τ ≤ S⁻¹ ^ 20
    have he0 := sc.polynomial_rings_lt_lem_40
    have h_ideal_eq_hyp_18 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]
      linarith [sc.tot_deg_le_lem_36, (div_le_one val_fld_2864).mpr val_fld_5822, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_ideal_eq_hyp_18 (by norm_num)
      _ ≤ sc.e := div_le_self he0.le val_fld_5822
      _ ≤ (sc.T ^ c')⁻¹ := he
      _ ≤ (S ^ 20)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [hS, ← pow_mul]
          exact h_step_hyp_6634 _ _ hq4
      _ = S⁻¹ ^ 20 := by rw [inv_pow]
  · exact he.trans (inv_anti₀ (by positivity) (h_step_hyp_6634 _ _ (by omega)))
  · intro matrix_linear_exists_lem_1364 hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have h_step_hyp_49020 := (sc.computable_exists_lem_38 P hP).2
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    refine le_trans ?_ hq
    exact mul_le_mul (pow_le_pow_left₀ hP0 h_step_hyp_49020 _) hXκ (by positivity)
      (pow_nonneg (by linarith [h_le_hyp_15048, h_le_hyp_11400]) _)
  · intro q hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have h_step_hyp_49020 := (sc.computable_exists_lem_38 P hP).2
    refine le_trans ?_ hq
    rw [pow_one]
    exact mul_le_mul h_step_hyp_49020 hXκ (by positivity) (by linarith [h_le_hyp_15048])

end AnalyticZeroFree
