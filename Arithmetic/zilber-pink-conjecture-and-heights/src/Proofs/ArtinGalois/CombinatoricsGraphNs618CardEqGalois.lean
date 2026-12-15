module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpMem
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLePart3
public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative

open Real Filter

theorem card_eq_of_galois_lem_2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) :
    (Fintype.card w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
  have h1 := Module.finrank_eq_card_basis w.ω
  rw [NumberField.RingOfIntegers.rank] at h1
  have h2 := IsGalois.card_aut_eq_finrank ℚ L
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), h2, ← h1]

theorem core_arithmetic_eq_lem_13904 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : IsConvexMeasureLtPred54 L := by
  unfold IsConvexMeasureLtPred54 IsLogPrimeCardEventuallyPred
  intro hW hH h_step_hyp_9172 hC hR h_step_hyp_19436 δ hδ hδ2
  obtain ⟨c, c', IsSumEqPred54, cH, hc, C, h_step_hyp_146⟩ := log_exp_mem_of_galois_lem L hH h_step_hyp_9172 hC hR h_step_hyp_19436
  obtain ⟨A, hA1, hP⟩ := log_prime_exists_of_galois_lem L hW c c' IsSumEqPred54 cH hc
  refine ⟨(A : ℝ), by exact_mod_cast hA1, fun B => ?_⟩
  obtain ⟨D, hD⟩ := hP ⌈B⌉₊
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hD
  have hb : 0 < 1 / 2 - δ := by linarith
  have diff_on_diff_exists_lem_8 := (isLittleO_log_rpow_rpow_atTop ((2 * c + 8 : ℕ) : ℝ) hb).bound one_pos
  have h12 := (tendsto_rpow_atTop hb).eventually_ge_atTop 12
  have h_step_hyp_25644 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
    ((2 : ℝ) ^ (2 * A - 1))
  refine ⟨|C| * |D| ^ (2 * c + 8) + 24 * (8 * ⌈B⌉₊ + 10), ?_⟩
  filter_upwards [diff_on_diff_exists_lem_8, h12, h_step_hyp_25644, eventually_ge_atTop (max (Real.exp 1) ((m₀ : ℝ) ^ 2)),
    eventually_ge_atTop (4 : ℝ)] with x hxl hx12 h_le_hyp_11284 hx h_le_hyp_7894
  intro q hq h_mem_hyp_18 h_step_hyp_45578 σ
  have he1 : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have h_le_hyp_11662 : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) he1
  have hx0 : 0 < x := by linarith
  have h_le_hyp_11550 : 1 ≤ log x := by rw [Real.le_log_iff_exp_le hx0]; exact he1
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx1
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  have hsr : √x = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow x
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have det_eq_lem_132 : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt h_le_hyp_7894
  have h_step_hyp_62116 : (m : ℝ) ≤ x := by nlinarith
  have h_step_hyp_5502 : (m : ℝ) ≤ 2 * √x := by linarith
  have h_le_hyp_9072 : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h_le_hyp_2606 : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt h_le_hyp_11662
    exact_mod_cast h.trans polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hqp : q.Prime := hq.1
  let q₀ : Nat.Primes := ⟨q, hqp⟩
  have hq₀ : ((q₀ : ℕ) : ℝ) = (q : ℝ) := rfl
  have norm_le_lem_540 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := by linarith
  have hxA : x ^ (A : ℝ) = √x ^ (2 * A) := by
    rw [Real.rpow_natCast, pow_mul, sq_sqrt hx0.le]
  have hlo : (m : ℝ) ^ (2 * A - 1) ≤ q₀ := by
    rw [hq₀]
    refine le_trans ?_ (le_trans (le_of_eq hxA.symm) h_mem_hyp_18)
    have hA' : 2 * A = (2 * A - 1) + 1 := by omega
    calc (m : ℝ) ^ (2 * A - 1) ≤ (2 * √x) ^ (2 * A - 1) := pow_le_pow_left₀ hm0.le h_step_hyp_5502 _
      _ = (2 : ℝ) ^ (2 * A - 1) * √x ^ (2 * A - 1) := mul_pow _ _ _
      _ ≤ √x * √x ^ (2 * A - 1) :=
          mul_le_mul_of_nonneg_right (hsr ▸ h_le_hyp_11284) (pow_nonneg hs0 _)
      _ = √x ^ (2 * A) := by rw [← pow_succ', ← hA']
  have hxB : x ^ B ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by
    calc x ^ B ≤ x ^ ((⌈B⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil B)
      _ = x ^ ⌈B⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((m : ℝ) ^ 2) ^ ⌈B⌉₊ := pow_le_pow_left₀ hx0.le h_le_hyp_9072 _
      _ = (m : ℝ) ^ (2 * ⌈B⌉₊) := (pow_mul _ _ _).symm
  have hhi : (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by rw [hq₀]; exact h_step_hyp_45578.trans hxB
  obtain ⟨w, P, h_step_hyp_19884⟩ := hm₀ m h_le_hyp_2606 q₀ hq hlo hhi
  have hw1 : (q : ℝ) * (1 - 6 / (m : ℝ)) ≤ Real.exp (P.Lp * P.g.η) := P.exp_le_fld_10.1
  have core_arithmetic_exists_lem_718 : Real.exp (P.Lp * P.g.η) ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) := P.exp_le_fld_10.2
  have hxd : x * x ^ (-δ) = x ^ (1 / 2 - δ) * √x := by
    rw [hsr, ← rpow_add hx0, show (1 : ℝ) / 2 - δ + 1 / 2 = 1 + -δ by ring, rpow_add hx0, rpow_one]
  have core_arithmetic_eq_lem_23628 : (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 6 * m) := by
    field_simp
  have h4 : (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 4 * m) := by
    field_simp
  have h_le_hyp_15020 : ((m : ℝ) - √x) * ((m : ℝ) + √x) ≤ 1 * ((m : ℝ) + √x) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h_le_hyp_3382 : (m : ℝ) ^ 2 - 4 * m ≤ x := by nlinarith
  have h_le_hyp_12986 : x - x * x ^ (-δ) ≤ (m : ℝ) ^ 2 - 6 * m := by
    rw [hxd]
    have h_step_hyp_56896 : 12 * √x ≤ x ^ (1 / 2 - δ) * √x := mul_le_mul_of_nonneg_right hx12 hs0
    linarith
  have h_le_hyp_2652 : ((q : ℝ) * x) ^ 2 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg polynomial_rings_eq_lem_1442 hx0.le) (mul_le_mul_of_nonneg_left h_le_hyp_9072 polynomial_rings_eq_lem_1442) 2
  refine ⟨((q : ℝ) * (m : ℝ) ^ 2) ^ 2, h_le_hyp_2652, Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2, ?_, ?_, ?_⟩
  · calc (q : ℝ) * x * (1 - x ^ (-δ)) = q * (x - x * x ^ (-δ)) := by ring
      _ ≤ q * ((m : ℝ) ^ 2 - 6 * m) := mul_le_mul_of_nonneg_left h_le_hyp_12986 polynomial_rings_eq_lem_1442
      _ = (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 := core_arithmetic_eq_lem_23628.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
  · calc Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right core_arithmetic_exists_lem_718 (sq_nonneg _)
      _ = q * ((m : ℝ) ^ 2 - 4 * m) := h4
      _ ≤ q * x := mul_le_mul_of_nonneg_left h_le_hyp_3382 polynomial_rings_eq_lem_1442
  have h_coeff_eq_hyp_48 : ∀ p, 0 ≤ idealDiscrPrimeDef L σ p ∧ idealDiscrPrimeDef L σ p ≤ 1 := fun p =>
    ⟨(AnalyticZeroFree.discr_prime_lt_lem L).1 σ p,
      le_trans (Finset.single_le_sum (fun c _ => (AnalyticZeroFree.discr_prime_lt_lem L).1 c p) (Finset.mem_univ σ))
        ((AnalyticZeroFree.discr_prime_lt_lem L).2.1 p)⟩
  have val_fld_588 : 1 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * (m : ℝ) ^ 2 := by
      calc (1 : ℝ) ≤ 2 * 1 := by norm_num
        _ ≤ (q : ℝ) * (m : ℝ) ^ 2 := mul_le_mul norm_le_lem_540 (one_le_pow₀ hm1) zero_le_one polynomial_rings_eq_lem_1442
    exact one_le_pow₀ h1
  have matrix_linear_mem_of_ideal_lem_42 := prime_sum_le_lem_22 (x' := Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2) h_coeff_eq_hyp_48 hx1 polynomial_rings_eq_of_mvpoly_poly_lem_560 hms val_fld_588
  have hat : ∑ p ∈ Finset.Iic ⌊((q : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, idealDiscrPrimeDef L σ p * Real.log p *
          (integralDef_44 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integralDef_44 (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q + C * P.ℓ ^ (2 * c + 8) / m := h_step_hyp_146 w m q₀ P σ
  rw [card_eq_of_galois_lem_2 w] at hat
  have h_le_hyp_12394 : 2 ≤ P.ℓ := P.prop_fld_1668
  have h_le_hyp_4900 : 0 ≤ P.ℓ ^ (2 * c + 8) := pow_nonneg (by linarith) _
  have h_step_hyp_42786 : P.ℓ ≤ |D| * log x :=
    h_step_hyp_19884.trans (mul_le_mul (le_abs_self D) (log_le_log hm0 h_step_hyp_62116) (log_nonneg hm1) (abs_nonneg D))
  have hL : log x ^ (2 * c + 8) ≤ x ^ (1 / 2 - δ) := by
    have h_step_hyp_15620 : 0 ≤ log x := by linarith
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg h_step_hyp_15620 _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have deriv_coeff_nat_deg_le_lem_6 : P.ℓ ^ (2 * c + 8) ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 8) ≤ (|D| * log x) ^ (2 * c + 8) := pow_le_pow_left₀ (by linarith) h_step_hyp_42786 _
      _ = |D| ^ (2 * c + 8) * log x ^ (2 * c + 8) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hsplit : ∀ a : ℝ, a * x ^ (1 / 2 - δ) / √x = a * x ^ (-δ) := by
    intro a
    rw [hsr, mul_div_assoc, ← rpow_sub hx0, show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
  have h_ne_zero_hyp_1960 : 0 < √x := by linarith
  have val_fld_2826 : C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by
    calc C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * P.ℓ ^ (2 * c + 8) / √x :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h_le_hyp_4900) hm0.le).trans
            (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) h_le_hyp_4900) h_ne_zero_hyp_1960 polynomial_rings_eq_of_mvpoly_poly_lem_560)
      _ ≤ |C| * (|D| ^ (2 * c + 8) * x ^ (1 / 2 - δ)) / √x := by gcongr
      _ = |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by rw [← mul_assoc, hsplit]
  have hqm : (q : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := h_step_hyp_45578.trans hxB
  have h_zmod_ne_zero_hyp_6 : log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ (4 * ⌈B⌉₊ + 4) * log x := by
    have h_prod_le_hyp_14 : ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by
      calc ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ ((m : ℝ) ^ (2 * ⌈B⌉₊) * (m : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hqm (sq_nonneg _)) 2
        _ = (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by ring
    calc log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ log ((m : ℝ) ^ (4 * ⌈B⌉₊ + 4)) :=
          log_le_log (by linarith) h_prod_le_hyp_14
      _ = (4 * ⌈B⌉₊ + 4) * log m := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (4 * ⌈B⌉₊ + 4) * log x := mul_le_mul_of_nonneg_left (log_le_log hm0 h_step_hyp_62116) (by positivity)
  have h_eq_hyp_1922 : log x ≤ x ^ (1 / 2 - δ) := (le_self_pow₀ h_le_hyp_11550 (by omega)).trans hL
  have val_fld_1674 : 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := by
    calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
          24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) / √x := by
          refine div_le_div_of_nonneg_right ?_ hs0
          have hB0 : (0 : ℝ) ≤ ⌈B⌉₊ := Nat.cast_nonneg _
          have hb' : (8 * (⌈B⌉₊ : ℝ) + 10) * log x = 2 * ((4 * ⌈B⌉₊ + 4) * log x) + 2 * log x := by ring
          have ha : 2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2 ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * log x := by
            rw [hb']
            linarith
          have hb2 : (8 * (⌈B⌉₊ : ℝ) + 10) * log x ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ) :=
            mul_le_mul_of_nonneg_left h_eq_hyp_1922 (by positivity)
          calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) ≤
                24 * ((8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ)) := by linarith
            _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) := by ring
      _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := hsplit _
  linarith

end AnalyticZeroFree.Field.Quantitative
