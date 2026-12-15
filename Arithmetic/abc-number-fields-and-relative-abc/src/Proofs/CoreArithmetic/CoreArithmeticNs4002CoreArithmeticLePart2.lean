import Proofs.CoreArithmetic.CoreArithmeticNs216SchemesCurvesNs262Part2
import Proofs.CoreArithmetic.EConvexMeasureNs412Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CoreArithmeticNs4002
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs216

theorem core_arithmetic_le_lem_1592 {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (m : ℕ) : J ^ ((m : ℝ) / 20) =
    (J ^ (1 / 20 : ℝ)) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul matrix_eq_zero_lem_168]; congr 1; ring

theorem core_arithmetic_prop_lem_1954 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : ConvexMeasureNs412 d n)
    {Z : σ → convexMeasureDef_52} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p m m' : ℝ}
    (h : MatrixLinearCommNs S Z a y e p m) (he : e ≤ e') (hm : m ≤ m') : MatrixLinearCommNs S Z a y e' p m' := by
  obtain ⟨B, hB, hq⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h_le_hyp_15198 E hE => (hq P hP h_le_hyp_15198 E hE).trans he⟩

theorem matrix_linear_prop_of_matrix_lem {A : MatrixLinearNs110} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_52} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SchemesCurvesNs262 Z α γ y ρ k N H π') {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n)
    (b C : ℕ)
    (J t X : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ)
    (hN : CombinatoricsGraphNs S b J t) (hB : ContainsSpecialLinear n b C S.c₀ J t) (h_step_hyp_61424 : 0 ≤ X) (h_step_hyp_11428 : X ≤ t)
    (ha : ∑ x, (a x : ℝ) ≤ X ^ 3) (core_arithmetic_exists_lem_758 : 0 < k) (h_step_hyp_880 : (k : ℝ) ≤ X ^ 9) (hH : (H : ℝ) ≤ X ^ 10)
    (hρ : (ρ : ℝ) ≤ X ^ (b + 16)) (hD : d.D y ≤ J ^ (5 / 4 : ℝ)) (primeSpectrumIdealPrimeDef : ht s ≤ J ^ (3 / 2 : ℝ))
    (h_sum_hyp_258 : mass_2 n S.κ (fun j => a (α, j)) - mass_2 n S.κ (fun j => a (γ, j)) ≤ n * S.κ)
    (hfin : d.D (F.convex_measure_eq_lem_120 s) ≤ F.witt_subspace_eq_lem_40 S + (k * ρ : ℝ) ^ 2 * ht s)
    (hrep : ∀ T : ℝ, ht s + Real.log (H + 1) ≤ T → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin →
      MatrixLinearCommNs S (convexMeasureDef_476 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 s)
        ((k * e + √(4 * (k * ρ) * S.η)) / k +
            √(2 * (mass_2 n S.κ (fun j => a (α, j)) - mass_2 n S.κ (fun j => a (γ, j))
          + S.val_fld_3810 k (∑ x, (a x : ℝ))) / k)) (p - π')
              (m + 4 * (k * ρ) * F.witt_subspace_eq_lem_40 S / S.η + 2 * (k + 1) * T)) :
    F.witt_subspace_eq_lem_40 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.convex_measure_eq_lem_120 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      MatrixLinearCommNs S (convexMeasureDef_476 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.convex_measure_eq_lem_120 s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5) := by
  have h_le_hyp_14126 : (20 : ℝ) ≤ J := hB.combinatorics_graph_le_lem_480
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
  have h_le_hyp_9176 : (20 : ℝ) ≤ t := by
    have h1 := hB.prop_fld_270.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ) with h_step_hyp_27284
  have hu0 : 0 ≤ u := Real.rpow_nonneg h_lt_hyp_1466 _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j : ℕ, J ^ ((j : ℝ) / 20) = u ^ j := fun j => core_arithmetic_le_lem_1592 h_lt_hyp_1466 j
  have h_supp_ne_hyp : J = u ^ 20 := by rw [← deriv_coeff_nat_deg_le_lem_6 20]; norm_num
  have h_step_hyp_42530 : J ^ (5 / 4 : ℝ) = u ^ 25 := by rw [← deriv_coeff_nat_deg_le_lem_6 25]; norm_num
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← deriv_coeff_nat_deg_le_lem_6 30]; norm_num
  have h_step_hyp_56758 : J ^ (1 / 10 : ℝ) = u ^ 2 := by rw [← deriv_coeff_nat_deg_le_lem_6 2]; norm_num
  have hJ2 : J ^ 2 = u ^ 40 := by rw [h_supp_ne_hyp]; ring
  have h_step_hyp_44514 : J ^ 5 = u ^ 100 := by rw [h_supp_ne_hyp]; ring
  have h_lt_hyp_822 : J ^ 10 = u ^ 200 := by rw [h_supp_ne_hyp]; ring
  have h_eq_hyp_6070 : t ^ (10 * (b + 30)) ≤ u ^ 20 := by rw [← h_supp_ne_hyp]; exact hB.prop_fld_18
  have val_prod_le_lem_4 : t ^ (b + 30) ≤ u ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ u ^ 20 := h_eq_hyp_6070
        _ = (u ^ 2) ^ 10 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have htu : t ^ 25 ≤ u := by
    have hb20 : 20 ≤ b := hB.prop_fld_530
    have h1 : (t ^ 25) ^ 20 ≤ u ^ 20 := by
      calc (t ^ 25) ^ 20 = t ^ 500 := by ring
        _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
        _ ≤ u ^ 20 := h_eq_hyp_6070
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have h_ne_hyp_304 : ∀ j : ℕ, j ≤ 25 → t ^ j ≤ u := fun j hj => (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hj).trans htu
  have h_le_hyp_12772 : (20 : ℝ) ≤ u := by
    have := h_ne_hyp_304 1 (by norm_num); rw [pow_one] at this; linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_step_hyp_24928 : ∀ i j : ℕ, i ≤ j → u ^ i ≤ u ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have h_le_hyp_15196 : ∀ j : ℕ, X ^ j ≤ t ^ j := fun j => pow_le_pow_left₀ h_step_hyp_61424 h_step_hyp_11428 j
  have h_le_hyp_568 : (0 : ℝ) ≤ k := k.cast_nonneg
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ := ρ.cast_nonneg
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ H := H.cast_nonneg
  have hku : (k : ℝ) ≤ u := h_step_hyp_880.trans ((h_le_hyp_15196 9).trans (h_ne_hyp_304 9 (by norm_num)))
  have h_le_hyp_12138 : (H : ℝ) ≤ u := hH.trans ((h_le_hyp_15196 10).trans (h_ne_hyp_304 10 (by norm_num)))
  have hau : ∑ x, (a x : ℝ) ≤ u := ha.trans ((h_le_hyp_15196 3).trans (h_ne_hyp_304 3 (by norm_num)))
  have h_step_hyp_39216 : (k : ℝ) * ρ ≤ u ^ 2 := by
    calc (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) :=
          mul_le_mul (h_step_hyp_880.trans (h_le_hyp_15196 9)) (hρ.trans (h_le_hyp_15196 (b + 16))) h_lt_hyp_894 (by positivity)
      _ = t ^ (b + 25) := by ring
      _ ≤ t ^ (b + 30) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
      _ ≤ u ^ 2 := val_prod_le_lem_4
  have hP0 : (0 : ℝ) ≤ (k : ℝ) * ρ := by positivity
  have h_eq_hyp_3330 : 0 ≤ Real.log (2 * H * (k * ρ)) := by
    have := Real.log_natCast_nonneg (2 * H * (k * ρ)); push_cast at this; exact this
  have hlg : Real.log (2 * H * (k * ρ)) ≤ 2 * u * u ^ 2 := by
    calc Real.log (2 * H * (k * ρ)) ≤ 2 * H * (k * ρ) := Real.log_le_self (by positivity)
      _ ≤ 2 * u * u ^ 2 := by gcongr
  have hc₀ : S.c₀ * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ)) ≤ 2 * u ^ 8 := by
    have h1 := mul_le_mul_of_nonneg_right hN.c₀ (mul_nonneg (sq_nonneg ((k : ℝ) * ρ)) h_eq_hyp_3330)
    have h2 : t ^ 2 * (((k : ℝ) * ρ) ^ 2 * Real.log (2 * H * (k * ρ))) ≤
        u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) := by
      gcongr
      exact h_ne_hyp_304 2 (by norm_num)
    have h3 : u * ((u ^ 2) ^ 2 * (2 * u * u ^ 2)) = 2 * u ^ 8 := by ring
    linarith
  have h_le_hyp_5516 : (k : ℝ) * d.D y ≤ u ^ 26 := by
    calc (k : ℝ) * d.D y ≤ k * u ^ 25 := mul_le_mul_of_nonneg_left (hD.trans h_step_hyp_42530.le) h_le_hyp_568
      _ ≤ u * u ^ 25 := mul_le_mul_of_nonneg_right hku (by positivity)
      _ = u ^ 26 := by ring
  have h_le_hyp_7490 : F.witt_subspace_eq_lem_40 S ≤ u ^ 30 := by
    unfold SchemesCurvesNs262.witt_subspace_eq_lem_40
    have a1 := h_step_hyp_24928 26 29 (by norm_num)
    have a2 := h_step_hyp_24928 8 29 (by norm_num)
    have a3 : 3 * u ^ 29 ≤ u ^ 30 := by
      have : u ^ 30 = u * u ^ 29 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h_le_hyp_7034 : F.witt_subspace_eq_lem_40 S ≤ J ^ (3 / 2 : ℝ) := h32 ▸ h_le_hyp_7490
  have hts' : ht s ≤ u ^ 30 := h32 ▸ primeSpectrumIdealPrimeDef
  have h_step_hyp_26934 : d.D (F.convex_measure_eq_lem_120 s) ≤ J ^ 2 := by
    rw [hJ2]
    have h1 : ((k : ℝ) * ρ) ^ 2 * ht s ≤ (u ^ 2) ^ 2 * u ^ 30 := by
      calc ((k : ℝ) * ρ) ^ 2 * ht s ≤ ((k : ℝ) * ρ) ^ 2 * u ^ 30 :=
            mul_le_mul_of_nonneg_left hts' (sq_nonneg _)
        _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    have h2 : (u ^ 2) ^ 2 * u ^ 30 = u ^ 34 := by ring
    have a1 := h_step_hyp_24928 30 39 (by norm_num)
    have a2 := h_step_hyp_24928 34 39 (by norm_num)
    have a3 : 2 * u ^ 39 ≤ u ^ 40 := by
      have : u ^ 40 = u * u ^ 39 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h_le_hyp_6802 : ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) := by rw [h_step_hyp_56758]; push_cast; exact h_step_hyp_39216
  have hu2 : 20 * u ≤ u ^ 200 := by
    have : 20 * u ≤ u * u := mul_le_mul_of_nonneg_right h_le_hyp_12772 hu0
    have h2 := h_step_hyp_24928 2 200 (by norm_num)
    calc 20 * u ≤ u * u := this
      _ = u ^ 2 := by ring
      _ ≤ u ^ 200 := h2
  have matrix_linear_eq_lem_7668 : (u ^ 200 : ℝ) ≤ S.pmin := by rw [← h_lt_hyp_822]; exact hN.pmin
  have hp1 : 2 * k + 8 ≤ S.pmin := by
    have : ((2 * k + 8 : ℕ) : ℝ) ≤ S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hp2 : 2 * H < S.pmin := by
    have : ((2 * H : ℕ) : ℝ) < S.pmin := by push_cast; linarith
    exact_mod_cast this
  have hR := hrep _ le_rfl ⟨hp1, hp2⟩
  refine ⟨h_le_hyp_7034, h_step_hyp_26934, h_le_hyp_6802, core_arithmetic_prop_lem_1954 S hR ?_ ?_⟩
  ·
    have h_lt_hyp_660 : (0 : ℝ) < k := Nat.cast_pos.mpr core_arithmetic_exists_lem_758
    have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr core_arithmetic_exists_lem_758
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_supp_ne_hyp, inv_pow, ← pow_mul]
    have hr : √(4 * (k * ρ) * S.η) ≤ 1 := by
      rw [Real.sqrt_le_one, hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have := h_step_hyp_24928 3 40 (by norm_num)
      have : 4 * u ^ 2 ≤ u ^ 3 := by
        have : u ^ 3 = u * u ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hδ : ((k : ℝ) * e + √(4 * (k * ρ) * S.η)) / k ≤ e + 1 := by
      rw [div_le_iff₀ h_lt_hyp_660]
      have h1 : (e + 1) * (k : ℝ) = k * e + k := by ring
      rw [h1]
      linarith only [hr, schemes_curves_mem_lem_272]
    obtain ⟨-, hκκ', -, hκ'⟩ := hN.ackermannBound
    obtain ⟨-, hcb⟩ := hN.val_fld_3810 k (∑ x, (a x : ℝ))
        (hku.trans (by rw [h_supp_ne_hyp]; simpa using h_step_hyp_24928 1 20 (by norm_num)))
      (Finset.sum_nonneg fun x _ => (a x).coe_nonneg)
          (hau.trans (by rw [h_supp_ne_hyp]; simpa using h_step_hyp_24928 1 20 (by norm_num)))
    have hL2 : (0 : ℝ) ≤ (S.lam : ℝ) ^ 2 := sq_nonneg _
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
    have prop_fld_1452 : 0 ≤ (n : ℝ) * (S.lam : ℝ) ^ 2 := mul_nonneg core_arithmetic_le_lem_1142 hL2
    have hc1 : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
      gcongr; nlinarith only [h_le_hyp_9176]
    have norm_le_lem_26 : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (hκκ'.trans hκ') core_arithmetic_le_lem_1142
    have hμ : 2 * (mass_2 n S.κ (fun j => a (α, j)) - mass_2 n S.κ (fun j => a (γ, j)) + S.val_fld_3810 k
        (∑ x, (a x : ℝ)))
        ≤ (S.lam : ℝ) ^ 2 * n := by
      linarith only [h_sum_hyp_258, hcb, hc1, norm_le_lem_26, prop_fld_1452]
    have hsq : √(2 * (mass_2 n S.κ (fun j => a (α, j)) - mass_2 n S.κ (fun j => a (γ, j))
          + S.val_fld_3810 k (∑ x, (a x : ℝ))) / k) ≤ S.lam * √(n / k) := by
      calc _ ≤ √((S.lam : ℝ) ^ 2 * n / k) := Real.sqrt_le_sqrt (by gcongr)
        _ = √((S.lam : ℝ) ^ 2 * (n / k)) := by rw [mul_div_assoc]
        _ = S.lam * √(n / k) := by rw [Real.sqrt_mul (by positivity),
                                     Real.sqrt_sq (S.lam.coe_nonneg)]
    linarith only [hδ, hsq]
  ·
    rw [h_step_hyp_44514]
    have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, h_supp_ne_hyp, inv_pow, ← pow_mul]
    have h1 : 4 * ((k : ℝ) * ρ) * F.witt_subspace_eq_lem_40 S / S.η ≤ 4 * u ^ 72 := by
      rw [hη, div_inv_eq_mul]
      calc 4 * ((k : ℝ) * ρ) * F.witt_subspace_eq_lem_40 S * u ^ 40 ≤ 4 * ((k : ℝ) * ρ) * u ^ 30 * u ^ 40 := by gcongr
        _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
        _ = 4 * u ^ 72 := by ring
    have diff_on_diff_exists_lem_8 : Real.log ((H : ℝ) + 1) ≤ H := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity); linarith only [this]
    have hT : ht s + Real.log ((H : ℝ) + 1) ≤ 2 * u ^ 30 := by
      have := h_step_hyp_24928 1 30 (by norm_num); rw [pow_one] at this; linarith only [this, hts', diff_on_diff_exists_lem_8, h_le_hyp_12138]
    have h2 : 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤ 8 * u ^ 31 := by
      calc 2 * ((k : ℝ) + 1) * (ht s + Real.log ((H : ℝ) + 1)) ≤
            2 * ((k : ℝ) + 1) * (2 * u ^ 30) := by gcongr
        _ ≤ 2 * (u + u) * (2 * u ^ 30) := by gcongr
        _ = 8 * u ^ 31 := by ring
    have a1 := h_step_hyp_24928 72 99 (by norm_num)
    have a2 := h_step_hyp_24928 31 99 (by norm_num)
    have a3 : 12 * u ^ 99 ≤ u ^ 100 := by
      have : u ^ 100 = u * u ^ 99 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith only [h_le_hyp_12772]) (by positivity)
    linarith only [h1, h2, a1, a2, a3]

end Arithmetic2.E.CoreArithmeticNs216.CombinatoricsGraphNs812.CoreArithmeticNs4002
