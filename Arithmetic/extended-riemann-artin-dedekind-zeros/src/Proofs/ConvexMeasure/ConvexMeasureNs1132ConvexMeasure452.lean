module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.FilterLogAbsLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1132

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private def convexMeasureDef_452 (sc : CoreArithmeticNs3364) (h_step_hyp_47444 : sc.T ^ 3 ≤ sc.G) (he : sc.e ≤ (sc.T ^ 5)⁻¹) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := sc.e * sc.T ^ 2
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := by
    have h1 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
    have h3 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ h1 (by norm_num)
    linarith [sc.log_le_fld_60]
  artin_galois_le_lem_1846 := by
    have h1 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
    exact h1.trans (le_self_pow₀ (by linarith) (by norm_num))
  polynomial_rings_le_lem_1844 := h_step_hyp_47444
  polynomial_rings_lt_lem_40 := mul_pos sc.polynomial_rings_lt_lem_40 (by have := sc.artin_galois_le_lem_1846; positivity)
  tot_deg_le_lem_36 := by
    have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
    rw [show sc.T ^ 5 = sc.T ^ 3 * sc.T ^ 2 by ring, mul_inv] at he
    have h2 : 0 < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ 3)⁻¹ * (sc.T ^ 2)⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right he h2.le
      _ = 1 / sc.T ^ 3 := by field_simp
  core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244
  prop_fld_2020 := by
    have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
    have e1 : sc.e * sc.T ^ 2 / sc.T ^ 3 = sc.e / sc.T := by field_simp
    rw [e1]
    exact sc.prop_fld_2020
  prop_fld_1558 := by
    have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
    have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844, sc.artin_galois_le_lem_1846]
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ val_fld_5822
    have hd : sc.G / (sc.e * sc.T ^ 2) ≤ sc.G / sc.e := by
      apply div_le_div_of_nonneg_left h_ne_zero_hyp_1506 sc.polynomial_rings_lt_lem_40
      nlinarith [sc.polynomial_rings_lt_lem_40]
    exact le_trans (pow_le_pow_left₀ (div_nonneg h_ne_zero_hyp_1506 (mul_pos sc.polynomial_rings_lt_lem_40 (by positivity)).le) hd 20) sc.prop_fld_1558

private theorem convex_measure_eq_lem_6176 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc sc' : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc' q a) (h : J'.Y = J.Y) :
    J'.toArtinGaloisNs814.toConvexMeasureNs1988 = J.toArtinGaloisNs814.toConvexMeasureNs1988 := by
  unfold AnalyticZeroFree.CombinatoricsGraphNs232.ArtinGaloisNs814.toConvexMeasureNs1988
  congr 1

private theorem convex_measure_le_lem_3894 (sc sc' : CoreArithmeticNs3364) (h : sc'.T = sc.T ^ 3) : ConvexMeasureNs1482.tendstoDef sc' 5 = ConvexMeasureNs1482.tendstoDef sc 4 := by
  have val_fld_2864 : 0 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  unfold ConvexMeasureNs1482.tendstoDef
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]
  norm_num

theorem log_abs_le_of_inj_lem_18 (hH : IsExpGaloisExistsPred) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (B : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) →
      dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B o) (X o)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
        ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
  obtain ⟨C₁, c₁, hS⟩ := log_abs_le_of_inj_lem_32 hH
  refine ⟨C₁, 3 * c₁ + 62, ?_⟩
  intro C c hC hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 h_step_hyp_45532 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q _ hQ h_step_hyp_55370 J B X hBX
  obtain ⟨⟨he, h_mem_hyp_2884⟩, hK, h_le_hyp_7728, h_step_hyp_55652, h_le_hyp_10894, h_mem_hyp_2684, hlo, h_step_hyp_14172, hY⟩ := hE.exp_eventually_lem_18
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_step_hyp_19836 : ∀ k, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ val_fld_5822 hk
  have h_le_hyp_2834 : ∀ k, k ≤ c → sc.e ≤ (sc.T ^ k)⁻¹ := fun k hk =>
    he.trans (inv_anti₀ (by positivity) (h_step_hyp_19836 k hk))
  have h_step_hyp_36490 : ∀ x : ℝ, 1 ≤ x → ∀ k, 3 * k ≤ c → (x ^ 3) ^ k ≤ x ^ c := by
    intro x hx k hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have h_le_hyp_14958 : (g.β * sc.T ^ 3) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 := by
      rw [mul_pow]
      have : g.β ≤ g.β ^ 3 := le_self_pow₀ h_le_hyp_2972 (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    exact (pow_le_pow_left₀ (by positivity) h1 c₁).trans (h_step_hyp_36490 _ h_le_hyp_5008 c₁ (by omega))
  have h_step_hyp_47444 : sc.T ^ 3 ≤ sc.G := by
    have h1 : sc.T ^ 3 ≤ (g.β * sc.T) ^ 3 :=
      pow_le_pow_left₀ val_fld_2864.le (by nlinarith) 3
    exact h1.trans ((pow_le_pow_right₀ h_le_hyp_5008 (by omega : 3 ≤ c)).trans hE.matrix_linear_mem_of_mvpoly_poly_lem_134)
  have h_le_hyp_5278 : sc.e ≤ (sc.T ^ 5)⁻¹ := h_le_hyp_2834 5 (by omega)
  set sc' := convexMeasureDef_452 sc h_step_hyp_47444 h_le_hyp_5278 with h_step_hyp_35390
  have hT' : sc'.T = sc.T ^ 3 := rfl
  have matrix_linear_eq_zero_lem_1192 : sc'.e = sc.e * sc.T ^ 2 := rfl
  have h_ideal_eq_hyp_18 : ∀ k, 3 * k + 2 ≤ c → sc.e * sc.T ^ 2 ≤ ((sc.T ^ 3) ^ k)⁻¹ := by
    intro k hk
    have h1 := h_le_hyp_2834 (3 * k + 2) (by omega)
    have h2 : (0 : ℝ) < sc.T ^ 2 := by positivity
    calc sc.e * sc.T ^ 2 ≤ (sc.T ^ (3 * k + 2))⁻¹ * sc.T ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
      _ = ((sc.T ^ 3) ^ k)⁻¹ := by
        rw [pow_add, ← pow_mul, mul_inv]
        field_simp
  have h_step_hyp_28946 : ConvexMeasureNs1330 c₁ sc' g := by
    refine ⟨⟨⟨?_, h_mem_hyp_2884⟩, ?_, ?_, ?_, ?_, ?_, hlo, ?_, hY⟩, ?_, ?_, ?_⟩
    · exact h_ideal_eq_hyp_18 c₁ (by omega)
    · show (g.K : ℝ) ≤ sc.T ^ 3
      exact hK.trans (le_self_pow₀ val_fld_5822 (by norm_num))
    · show Real.exp (g.K * g.η) ≤ sc.T ^ 3
      exact h_le_hyp_7728.trans (le_self_pow₀ val_fld_5822 (by norm_num))
    · show (sc.T ^ 3) ^ c₁ ≤ g.β
      exact (h_step_hyp_36490 _ val_fld_5822 c₁ (by omega)).trans h_step_hyp_55652
    · exact h_le_hyp_14958.trans h_le_hyp_10894
    · exact h_le_hyp_14958.trans h_mem_hyp_2684
    · show sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ c₁)⁻¹
      intro P hP
      obtain ⟨h1, h2⟩ := h_step_hyp_14172 P hP
      refine ⟨h1, h2.trans ?_⟩
      have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
      have hi : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ 3) ^ c₁)⁻¹ :=
        inv_anti₀ (by positivity) (h_step_hyp_36490 _ val_fld_5822 c₁ (by omega))
      nlinarith
    · exact h_le_hyp_14958.trans hE.matrix_linear_mem_of_mvpoly_poly_lem_134
    · show sc.G ^ c₁ ≤ sc.ω.Λ
      have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
      exact (pow_le_pow_right₀ val_fld_2938 (by omega : c₁ ≤ c)).trans hE.prop_fld_1558
    · obtain ⟨h1, h2, h3⟩ := hE.polynomial_rings_exists_lem_300
      refine ⟨?_, ?_, ?_⟩
      · show (10 : ℝ) ^ 5000 ≤ sc.T ^ 3
        exact h1.trans (le_self_pow₀ val_fld_5822 (by norm_num))
      · show (sc.n : ℝ) * Real.log sc.Y ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ)
        exact h2.trans (Real.rpow_le_rpow val_fld_2864.le (le_self_pow₀ val_fld_5822 (by norm_num)) (by norm_num))
      · show sc.e * sc.T ^ 2 ≤ (sc.T ^ 3) ^ (-20 : ℝ)
        rw [Real.rpow_neg (by positivity), show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h_ideal_eq_hyp_18 20 (by omega)
  have h_step_hyp_7606 : ConvexMeasureNs2232 C₁ c₁ sc' g ε Θ r κ m N ϖ i₀ kl val_fld_1420 := by
    refine { h_step_hyp_45532 with core_arithmetic_le_lem_4586 := ?_, prop_fld_538 := ?_, convex_measure_le_lem_1188 := ?_ }
    · exact le_trans (by exact_mod_cast hC) h_step_hyp_45532.core_arithmetic_le_lem_4586
    · show Θ ^ c₁ ≤ sc.T ^ 3
      have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [h_step_hyp_45532.core_arithmetic_le_lem_686]
      exact ((pow_le_pow_right₀ h_le_hyp_10286 (by omega : c₁ ≤ c)).trans h_step_hyp_45532.prop_fld_538).trans (le_self_pow₀ val_fld_5822 (by norm_num))
    · show ((C₁ : ℝ) / ε) ^ r * (sc.T ^ 3) ^ c₁ ≤ N
      have hε := h_step_hyp_45532.ε_pos
      have h1 : ((C₁ : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le) r
      have h2 := h_step_hyp_36490 _ val_fld_5822 c₁ (by omega)
      exact le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) h_step_hyp_45532.convex_measure_le_lem_1188
  have hQ' : ∀ i, IsMatrixLinearNePred4 * sc'.T ^ c₁ ≤ Q i := by
    intro i
    show IsMatrixLinearNePred4 * (sc.T ^ 3) ^ c₁ ≤ Q i
    rcases le_or_gt 0 IsMatrixLinearNePred4 with h0 | h0
    · exact (mul_le_mul_of_nonneg_left (h_step_hyp_36490 _ val_fld_5822 c₁ (by omega)) h0).trans (hQ i)
    · have : IsMatrixLinearNePred4 * (sc.T ^ 3) ^ c₁ < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
      exact this.le.trans (Nat.cast_nonneg _)
  have h_log_le_hyp_1100 : ∀ i, Real.log (Q i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    show Real.log (Q i) ≤ (sc.T ^ 3) ^ (1 / 1000 : ℝ) / 2
    have h := Real.rpow_le_rpow val_fld_2864.le (le_self_pow₀ val_fld_5822 (by norm_num) : sc.T ≤ sc.T ^ 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    linarith [h_step_hyp_55370 i]
  have matrix_eq_zero_lem_168 : ∀ α : MatrixLinearNs1586 κ m, ∃ J' : w.ConvexMeasureNs1206 sc' (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α), J'.Y = (J α).Y := by
    intro α
    refine AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (J α) rfl rfl rfl rfl ?_ ?_ le_rfl le_rfl (J α).hat
    · show sc.T ≤ sc.T ^ 3
      exact le_self_pow₀ val_fld_5822 (by norm_num)
    · show sc.e ≤ sc.e * sc.T ^ 2
      exact le_mul_of_one_le_right sc.polynomial_rings_lt_lem_40.le (one_le_pow₀ val_fld_5822)
  choose J' hJ' using matrix_eq_zero_lem_168
  have sumDef_588 : (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) = (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) :=
    funext fun α => convex_measure_eq_lem_6176 (J α) (J' α) (hJ' α)
  have key := hS w sc' g h_step_hyp_28946 ε Θ r κ m N ϖ i₀ kl val_fld_1420 h_step_hyp_7606 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q hQ' h_log_le_hyp_1100 J' B X hBX
  rw [sumDef_588, convex_measure_le_lem_3894 sc sc' hT'] at key
  rw [dist_comm]
  exact key

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1132
