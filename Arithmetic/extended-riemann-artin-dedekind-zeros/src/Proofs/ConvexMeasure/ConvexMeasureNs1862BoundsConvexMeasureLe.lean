module

public import Proofs.ConvexMeasure.ConvexMeasureNs1862ExpEq
public import Proofs.ConvexMeasure.ConvexMeasureHelpersNsHelpersConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs866LogLeZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1862

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureHelpersNs


section Bounds

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private lemma convex_measure_le_lem_3760 {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ X : towerBound → Γ, MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem (y.Y X) ≤ B) : PolynomialRingsNs52.coreArithmeticDef_414 y ≤ B := by
  by_cases hX : ∃ X : towerBound → Γ, MatrixLinearNs1134 X
  · obtain ⟨X, h_det_hyp_82⟩ := hX
    rw [PolynomialRingsNs52.matrix_linear_exists_lem_1344 y X h_det_hyp_82]
    exact h X h_det_hyp_82
  · simp [PolynomialRingsNs52.coreArithmeticDef_414, hX, hB]

private lemma convex_measure_le_of_zmod_lem_116 {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (J : w.ConvexMeasureNs1206 sc q a) {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem (J.Y X) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
  have h := ConvexMeasureNs1482.ConvexMeasureNs866.convex_measure_le_of_zmod_lem_172 hT J hX
  have val_fld_2864 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have hs : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]
    norm_num
  have h0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg val_fld_2864 _
  nlinarith [convex_measure_eq_zero_lem_728 (J.Y X)]

private lemma card_le_lem_1160 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {B M : ℝ} (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) (c : σ → ℝ≥0) (hc : ∀ α, (c α : ℝ) ≤ M)
    (hF : ∀ α (Z : towerBound → Γ α), MatrixLinearNs1134 Z → norm_integral_eq_of_measurable_lem ((F α).Y Z) ≤ B) (X : towerBound → ∀ α, Γ α) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (c α) (F α)).Y X) ≤ Fintype.card σ * (M * B) := by
  show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun α => (c α) • (F α).Y fun o => X o α) ≤ _
  refine (sum_le_lem_1362 _ _).trans ?_
  have h_step_hyp_7040 := ((convex_measure_iff_lem_316 (E := fun α o => X o α)).mp hX).1
  calc ∑ α, norm_integral_eq_of_measurable_lem (c α • (F α).Y fun o => X o α) ≤ ∑ _α : σ, M * B := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [convex_measure_eq_lem_6884]
        exact mul_le_mul (hc α) (hF α _ (h_step_hyp_7040 α)) (convex_measure_eq_zero_lem_728 _) (le_trans (NNReal.coe_nonneg _) (hc α))
    _ = Fintype.card σ * (M * B) := by simp

private lemma exp_le_lem_82 (m i : ℕ) : (((m : ℝ≥0) - (i : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := by
  have h : (m : ℝ≥0) - (i : ℝ≥0) ≤ m := tsub_le_self
  exact_mod_cast h

private lemma convex_measure_prop_lem_288 {sc : CoreArithmeticNs3364} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) (v : Node2)
    (X : towerBound → MatrixLinearNs796 (κ := κ) Q) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_134 (κ := κ) J v).Y X) ≤ (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ))) := by
  cases v with
  | some b =>
    exact card_le_lem_1160 (fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988) (fun α => (m : ℝ≥0) - (α.2 : ℕ))
      (fun α => exp_le_lem_82 m α.2) (fun α Z IsConvexMeasureExistsPred82 => convex_measure_le_of_zmod_lem_116 hT (J α.2) IsConvexMeasureExistsPred82) (fun o => combinatorics_graph_eq_lem_26 b (X o))
      (PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 b)) X hX)
  | none =>
    exact card_le_lem_1160 (fun α : MatrixLinearNs1586 κ m => (J (Fin.rev α.2)).toArtinGaloisNs814.toConvexMeasureNs1988)
      (fun α => (m : ℝ≥0) - (α.2 : ℕ)) (fun α => exp_le_lem_82 m α.2)
      (fun α Z IsConvexMeasureExistsPred82 => convex_measure_le_of_zmod_lem_116 hT (J (Fin.rev α.2)) IsConvexMeasureExistsPred82) (fun o => bijZmodDef (X o))
      (PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem bij_zmod_eq_lem_4) X hX)

private lemma convex_measure_prop_of_log_inj_lem_18 {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0}
    {i₀ kl val_fld_1420 C c : ℕ} (hS : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420) (h_le_hyp_862 : (40 : ℝ) ≤ ϖ)
    (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) {IsMatrixLinearNePred4 : ℝ}
    (h_abs_hyp_42 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (diff_on_diff_exists_lem_8 : Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2) (R : ℕ)
    (X : towerBound → MatrixLinearNs2330 𝓔 N) (h_det_hyp_82 : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem ((matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
  have hΘ := hS.core_arithmetic_le_lem_686
  have h_lt_hyp_78 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have h_le_hyp_2576 : 1 ≤ κ := by
    rw [hS.prop_fld_498]
    exact Nat.one_le_iff_ne_zero.mpr (by
      have := hS.ε_pos
      exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have h_step_hyp_14068 : 0 ≤ IsMatrixLinearNePred4 :=
    le_trans (abs_nonneg _) (h_abs_hyp_42 (X (Classical.arbitrary towerBound)) (⟨0, h_le_hyp_2576⟩, 0))
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.val_fld_5624
  have h_log_eq_hyp_6 : Real.log (2 * IsMatrixLinearNePred4 + 1) ≤ 2 * Θ ^ 2 := by
    rcases le_or_gt IsMatrixLinearNePred4 1 with h1 | h1
    · have : Real.log (2 * IsMatrixLinearNePred4 + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
    · have h3 : Real.log (2 * IsMatrixLinearNePred4 + 1) ≤ Real.log 3 + Real.log IsMatrixLinearNePred4 := by
        rw [← Real.log_mul (by norm_num) (by linarith)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h4 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      nlinarith
  have h_le_hyp_12128 : (0 : ℝ) < Fintype.card (MatrixLinearNs2330 𝓔 N) := by
    have : Nonempty (MatrixLinearNs2330 𝓔 N) := ⟨X (Classical.arbitrary towerBound)⟩
    exact_mod_cast Fintype.card_pos
  have hL : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ 4 * Θ ^ 4 := by
    have hc := card_le_of_inj_abs_lem 𝓔 hinj h_abs_hyp_42 h_step_hyp_14068
    have h1 : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * IsMatrixLinearNePred4 + 1) := by
      rw [← Real.log_pow]
      exact Real.log_le_log h_le_hyp_12128 hc
    have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
      push_cast
      nlinarith
    have h3 : 0 ≤ Real.log (2 * IsMatrixLinearNePred4 + 1) := Real.log_nonneg (by linarith)
    calc Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * IsMatrixLinearNePred4 + 1) := h1
      _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 h_log_eq_hyp_6 h3 (by positivity)
      _ = 4 * Θ ^ 4 := by ring
  have hsq : √(Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N))) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hF : ∀ v (Y : towerBound → MatrixLinearNs2330 𝓔 N), MatrixLinearNs1134 Y → norm_integral_eq_of_measurable_lem ((convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
    intro v Y hY
    refine (convex_measure_prop_lem_1314 v (convexMeasureDef_790 𝓔 N) Y hY).trans ?_
    calc (m : ℝ) * √(Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
          mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
      _ = 2 * Θ ^ 3 := by ring
  have hH := convex_measure_le_lem_3208 h_lt_hyp_78 R (fun v => convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) hF X h_det_hyp_82
  have h_eq_hyp_4572 : norm_integral_eq_of_measurable_lem ((matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R).Y X) ≤ norm_integral_eq_of_measurable_lem ((MatrixLinearNs2814 (w := w) 𝓔 N ϖ R).Y X) :=
    convex_measure_le_lem_4114 _ h_det_hyp_82.1 ((MatrixLinearNs2814 (w := w) 𝓔 N ϖ R).fix X h_det_hyp_82)
  have hb : norm_integral_eq_of_measurable_lem ((matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
    have h_le_hyp_12202 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
      rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
      linarith
    have : norm_integral_eq_of_measurable_lem ((MatrixLinearNs2814 (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
    have h_le_hyp_2042 : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
    have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
    linarith
  exact hb

private lemma convex_measure_le_lem_1570 {sc : CoreArithmeticNs3364} {Θ a b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) (hΘ : 100 ≤ Θ)
    (deriv_coeff_nat_deg_le_lem_6 : Θ ^ 2916 ≤ sc.T) (ha : a ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2) (hb : b ≤ Θ ^ 4) :
    ConvexMeasureNs1482.tendstoDef sc 5 * (1 + a + b) ≤ 1 := by
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have prop_fld_1586 : Θ ≤ sc.T ^ (1 / 2916 : ℝ) := by
    have h1 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) ≤ sc.T ^ (1 / 2916 : ℝ) :=
      Real.rpow_le_rpow (by positivity) deriv_coeff_nat_deg_le_lem_6 (by norm_num)
    have h2 : (Θ ^ 2916 : ℝ) ^ (1 / 2916 : ℝ) = Θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660]
      norm_num
    linarith
  have h_eq_hyp_6708 : ∀ k : ℕ, Θ ^ k ≤ sc.T ^ ((k : ℝ) / 2916) := by
    intro k
    have h1 : Θ ^ k ≤ (sc.T ^ (1 / 2916 : ℝ)) ^ k := pow_le_pow_left₀ h_le_hyp_6660 prop_fld_1586 k
    have h2 : (sc.T ^ (1 / 2916 : ℝ)) ^ k = sc.T ^ ((k : ℝ) / 2916) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]
      congr 1
      ring
    linarith
  set x := sc.T ^ (1 / 486 : ℝ) with hx
  have h3 : Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
    have h1 := h_eq_hyp_6708 3
    have h2 : sc.T ^ (((3 : ℕ) : ℝ) / 2916) * sc.T ^ (1 / 2000 : ℝ) ≤ x := by
      rw [← Real.rpow_add h_lt_hyp_1728]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h4 : Θ ^ 4 ≤ x :=
    le_trans (h_eq_hyp_6708 4) (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_eq_hyp_8202 : (52 : ℝ) ≤ x := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) ≤ x := Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 486 : ℝ) = (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (10 : ℝ) ^ ((2 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (((5000 : ℕ) : ℝ) * (1 / 486 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_natCast] at h3
    linarith
  have hxx : x * x = sc.T ^ ((1 / 3 : ℝ) ^ 5) := by
    rw [hx, ← Real.rpow_add h_lt_hyp_1728]
    norm_num
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 5 = (x * x)⁻¹ := by
    rw [hxx]
    unfold ConvexMeasureNs1482.tendstoDef
    rw [Real.rpow_neg h_lt_hyp_1728.le]
  have hx0 : 0 < x := by linarith
  have hsum : 1 + a + b ≤ x * x := by nlinarith
  rw [h_sum_hyp_8, inv_mul_le_iff₀ (by positivity)]
  linarith

end Bounds

theorem log_abs_le_of_inj_lem_6 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, IsMatrixLinearNePred4 * (g.β * sc.T) ^ c ≤ Q' i) →
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) → (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q' →
    ∀ IsAnalyticDetDerivLePred : ∀ i, w.ConvexMeasureNs1206 sc (Q' i) (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1)),
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ConvexMeasureNs1482.tendstoDef sc 5 * (1 + PolynomialRingsNs52.coreArithmeticDef_414 (convexMeasureDef_418 (κ := κ) IsAnalyticDetDerivLePred ϖ R') + PolynomialRingsNs52.coreArithmeticDef_414 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)) ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 diff_on_diff_exists_lem_8 Q' _ _ _ _ _ IsAnalyticDetDerivLePred R _ _ R' _ _
  have hT := hE.polynomial_rings_exists_lem_300
  have hΘ := hS.core_arithmetic_le_lem_686
  have hβ : (100 : ℝ) ≤ g.β := by
    have hw := hE.exp_eventually_lem_18.2.2.2.1
    have := sc.artin_galois_le_lem_1846
    have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have h_le_hyp_862 : (40 : ℝ) ≤ ϖ := by
    rw [hS.val_fld_4342]
    have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058; positivity)
    nlinarith
  have h_lt_hyp_78 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have hκ : (κ : ℝ) ≤ Θ := hS.val_fld_5624
  have hs0 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hF : ∀ v (Y : towerBound → MatrixLinearNs796 (κ := κ) Q'), MatrixLinearNs1134 Y →
      norm_integral_eq_of_measurable_lem ((convexMeasureDef_134 (κ := κ) IsAnalyticDetDerivLePred v).Y Y) ≤ 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by
    intro v Y hY
    refine (convex_measure_prop_lem_288 hT IsAnalyticDetDerivLePred v Y hY).trans ?_
    have hK : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
      simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
      push_cast
      nlinarith
    have hM : (m : ℝ) * (2 * sc.T ^ (1 / 2000 : ℝ)) ≤ Θ * (2 * sc.T ^ (1 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    calc (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (m * (2 * sc.T ^ (1 / 2000 : ℝ)))
        ≤ 2 * Θ ^ 2 * (Θ * (2 * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hK hM (by positivity) (by positivity)
      _ = 4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) := by ring
  have hxi : PolynomialRingsNs52.coreArithmeticDef_414 (convexMeasureDef_418 (κ := κ) IsAnalyticDetDerivLePred ϖ R') ≤ 48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 2 := by
    refine convex_measure_le_lem_3760 _ (by positivity) fun X hX => ?_
    have h1 := convex_measure_le_lem_3208 h_lt_hyp_78 R' (convexMeasureDef_134 (κ := κ) IsAnalyticDetDerivLePred) hF X hX
    have h2 : norm_integral_eq_of_measurable_lem ((convexMeasureDef_418 (κ := κ) IsAnalyticDetDerivLePred ϖ R').Y X) ≤ norm_integral_eq_of_measurable_lem ((convexMeasureDef_876 ϖ R' (convexMeasureDef_134 (κ := κ) IsAnalyticDetDerivLePred)).Y X) :=
      convex_measure_le_lem_4114 _ hX.1 ((convexMeasureDef_876 ϖ R' (convexMeasureDef_134 (κ := κ) IsAnalyticDetDerivLePred)).fix X hX)
    have h3 : (72 : ℝ) / ϖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h4 : 3 * ((4 * (4 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ)) + 2 / ϖ) + 22 / ϖ) =
        48 * Θ ^ 3 * sc.T ^ (1 / 2000 : ℝ) + 72 / ϖ := by ring
    linarith
  have hum : PolynomialRingsNs52.coreArithmeticDef_414 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) ≤ Θ ^ 4 :=
    convex_measure_le_lem_3760 _ (by positivity) fun X hX => convex_measure_prop_of_log_inj_lem_18 hS h_le_hyp_862 𝓔 hinj h_abs_hyp_42 diff_on_diff_exists_lem_8 R X hX
  exact convex_measure_le_lem_1570 hT.1 hΘ hS.prop_fld_538 hxi hum

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1862
