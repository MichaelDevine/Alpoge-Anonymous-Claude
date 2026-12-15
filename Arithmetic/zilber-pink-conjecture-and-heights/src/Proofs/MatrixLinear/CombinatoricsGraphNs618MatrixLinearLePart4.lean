module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1628
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ConvexMeasureNe
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLePart3
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodEqPrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart47
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExists12
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeLeLog
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ExpCardZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026
variable (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T MatrixLinearNs540 lo hi h_le_hyp_13120 τ h_step_hyp_28944 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → towerBound → ℤ) (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 w.A.M k)

private theorem matrix_linear_le_lem_1262 {T MatrixLinearNs540 lo : ℝ} (hT : 100 ≤ T) (prop_fld_806 : 100 ≤ MatrixLinearNs540) (hlo : 1 ≤ lo)
    (h_le_hyp_9194 : lo ≤ MatrixLinearNs540) {Γ : Type} {Y : towerBound → Γ} (hY : Loc Y) (hH : PlacedTensorLiouville.MatrixLinearNs370.H Y ≤ 2 * T) :
    ∃ x' : w.A.M.F, w.A.ConvexMeasureReductionNs2 x' ∧ ConvexMeasureNs836 x' (IsLogCardNeZeroPred MatrixLinearNs540 T) ∧
      dist x' (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y) ≤ 3 ∧ w.d.D x' ≤ 2000 * MatrixLinearNs540 * (2 * T + 1) ∧
      norm_integral_eq_of_measurable_lem x' ≤ MatrixLinearNs540 * √(2 * T) + 3 ∧ ∀ P, dist (w.A.primeDef_126 P x') (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Y) ≤ 3 := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have det_eq_lem_132 : √(2 * T) ^ 2 = 2 * T := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ √(2 * T) := Real.sqrt_nonneg _
  have hσ : (1 : ℝ) ≤ √(2 * T) := by nlinarith
  have h_lt_hyp_1960 : PlacedTensorLiouville.MatrixLinearNs370.H Y ≤ √(2 * T) ^ 2 := by rw [det_eq_lem_132]; exact hH
  have h_lt_hyp_1076 : 0 < √(2 * T) * lo := by positivity
  have diff_on_diff_exists_lem_8 : Real.log (√(2 * T) * lo) ≤ √(2 * T) * lo - 1 := Real.log_le_sub_one_of_pos h_lt_hyp_1076
  have hceil : MatrixLinearNs540 ^ 2 * T ^ 2 ≤ (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) := Nat.le_ceil _
  have hR₀ : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) + 3 ≤ (IsLogCardNeZeroPred MatrixLinearNs540 T : ℝ) := by
    have h1 : lo * 20 * √(2 * T) * (1 + Real.log (√(2 * T) * lo)) ≤ lo * 20 * √(2 * T) * (√(2 * T) * lo) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      positivity
    have h2 : lo * 20 * √(2 * T) * (√(2 * T) * lo) = 40 * lo ^ 2 * T := by nlinarith
    have h3 : lo ^ 2 ≤ MatrixLinearNs540 ^ 2 := by nlinarith
    have h4 : 40 * MatrixLinearNs540 ^ 2 * T + 3 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by
      have h_step_hyp_26376 : 40 * T + 1 ≤ T ^ 2 := by nlinarith
      have val_fld_2436 : 3 ≤ MatrixLinearNs540 ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h_step_hyp_26376 (sq_nonneg MatrixLinearNs540)
      nlinarith
    nlinarith
  obtain ⟨y, hyf, hyI, h_mem_hyp_2138, h_step_hyp_37684, h_step_hyp_56252⟩ :=
    prime_le_of_log_lem_4 (A := w.A) (d := w.d) w.witt_subspace_eq_of_mvpoly_poly_lem_350 hY hσ h_lt_hyp_1960 hlo hR₀
  have h_le_hyp_15048 : (lo.toNNReal : ℝ) = lo := Real.coe_toNNReal _ (by linarith)
  refine ⟨y, hyf, hyI, h_step_hyp_37684, ?_, ?_, h_step_hyp_56252⟩
  · have h_sum_hyp_338 : √(2 * T) + 1 ≤ 2 * T := by nlinarith
    have : lo * √(2 * T) + lo + 1 ≤ MatrixLinearNs540 * (2 * T + 1) := by nlinarith
    nlinarith
  · have hn : norm_integral_eq_of_measurable_lem (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y) ≤ MatrixLinearNs540 * √(2 * T) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_le_hyp_15048]
      have hF : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y) ^ 2 = PlacedTensorLiouville.MatrixLinearNs370.H Y := convex_measure_eq_lem_5852 hY
      have hF0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y) := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
      have hFs : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y) ≤ √(2 * T) := by
        rw [← Real.sqrt_sq hF0]
        exact Real.sqrt_le_sqrt (by rw [hF]; exact hH)
      exact mul_le_mul h_le_hyp_9194 hFs hF0 (by linarith)
    have h_eq_hyp_6180 := dist_triangle y (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Y) 0
    simp only [norm_integral_eq_of_measurable_lem] at h_eq_hyp_6180 hn ⊢
    linarith

private theorem core_arithmetic_eq_of_coprime_lem_28 {m : ℕ} (AbelianHeightsNs490 : ConvexMeasureNs2026.Data2 w.A.M m) (cs : Fin m → ℤ) (hg : ∀ v, AbelianHeightsNs490.g v = convexMeasureDef_306 (cs v))
    (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (AbelianHeightsNs490.z v)) {T : ℝ} (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(cs v : ℝ)|) ≤ T ^ 2) :
    ∃ E : MatrixLinearNs110.WittSubspaceNs624 w.A m, E.toData2 = AbelianHeightsNs490 ∧ (∀ v, E.submoduleZmodDef_2 v = !![1, -cs v; 0, 1]) ∧ 1 ≤ E.H ∧
      Real.log E.H ≤ T ^ 2 := by
  classical
  let submoduleZmodDef_2 : Fin m → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![1, -cs v; 0, 1]
  let CoreArithmeticNs2000 : ℕ := Finset.univ.sup (fun v => (cs v).natAbs) + 1
  refine ⟨MatrixLinearNs110.WittSubspaceNs624.mk AbelianHeightsNs490 submoduleZmodDef_2 ?_ ?_ hfin CoreArithmeticNs2000 ?_, rfl, fun v => rfl, ?_, ?_⟩
  · intro v
    rw [hg v]
    ext i l
    fin_cases i <;> fin_cases l <;> simp [submoduleZmodDef_2, convexMeasureDef_306, matrixMatrixDef_262]
  · intro v
    simp [submoduleZmodDef_2, Matrix.det_fin_two]
  · intro v
    unfold matrixMatrixDef_2
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    have core_arithmetic_eq_lem_15176 : (cs v).natAbs ≤ Finset.univ.sup (fun v => (cs v).natAbs) :=
      Finset.le_sup (f := fun v => (cs v).natAbs) (Finset.mem_univ v)
    fin_cases i <;> fin_cases l <;> simp [submoduleZmodDef_2] <;> omega
  · simp [CoreArithmeticNs2000]
  · show Real.log ((Finset.univ.sup (fun v => (cs v).natAbs) + 1 : ℕ) : ℝ) ≤ T ^ 2
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with h0 | coeff_ne_zero_of_val_lem
    · rw [h0, Finset.sup_empty]
      simp only [bot_eq_zero', zero_add, Nat.cast_one, Real.log_one]
      positivity
    · obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem (fun v => (cs v).natAbs)
      rw [core_arithmetic_eq_lem_15176]
      have h1 : ((((cs v).natAbs + 1 : ℕ)) : ℝ) = 1 + |(cs v : ℝ)| := by
        push_cast
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [h1]
      exact diff_on_diff_exists_lem_8 v

private theorem matrix_linear_le_of_log_lem_4 {m k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 w.A m) (hm : m ≤ k + 1) {R B T : ℝ} {ω : ConvexMeasureNs10}
    (hT : 100 ≤ T) (hR1 : 1 ≤ R) (h_supp_mem_hyp_58 : ∀ v, (E.R v : ℝ) ≤ R) (h_step_hyp_43102 : ∀ v, w.d.D (E.z v) ≤ B + 2000 * R * (2 * T + 1))
    (hB : 0 ≤ B) (hH : 1 ≤ E.H) (h_log_hyp_368 : Real.log E.H ≤ T ^ 2)
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) : 2 * IsLogPrimeInjEqZeroPred w.d E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = R + B + T + 100 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * Y := ⟨_, rfl⟩
  rw [← hY, ← hX] at hΛ
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_le_hyp_828 : 100 ≤ Y := by linarith
  have hYX : Y ≤ X := by rw [hX]; exact le_mul_of_one_le_left (by linarith) (by linarith)
  have h_le_hyp_5920 : 100 ≤ X := by linarith
  have h_norm_lt_hyp_42 : 0 < X := by linarith
  have hm' : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hm
  have h_step_hyp_880 : (k : ℝ) + 1 ≤ X := by
    calc (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      _ ≤ ((k : ℝ) + 2) * Y := le_mul_of_one_le_right (by linarith) (by linarith)
      _ = X := hX.symm
  have h_step_hyp_53190 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have h_sum_eq_hyp_32 : (E.PolynomialRingsNs1248 : ℝ) = ∑ v, (E.R v : ℝ) := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248]
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) ≤ X := by
    calc (E.PolynomialRingsNs1248 : ℝ) = ∑ v, (E.R v : ℝ) := h_sum_eq_hyp_32
      _ ≤ ∑ _v : Fin m, R := Finset.sum_le_sum fun v _ => h_supp_mem_hyp_58 v
      _ = m * R := by simp
      _ ≤ ((k : ℝ) + 1) * Y := mul_le_mul hm' (by linarith) (by linarith) (by linarith)
      _ ≤ ((k : ℝ) + 2) * Y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = X := hX.symm
  have hc0 : 0 ≤ B + 2000 * R * (2 * T + 1) := by positivity
  have h_exp_le_hyp_126 : B + 2000 * R * (2 * T + 1) ≤ Y ^ 4 := by
    have hTY : 2 * T + 1 ≤ 3 * Y := by linarith
    have h1 : 2000 * R * (2 * T + 1) ≤ 2000 * Y * (3 * Y) :=
      mul_le_mul (by linarith) hTY (by linarith) (by positivity)
    have h3 : (10000 : ℝ) ≤ Y ^ 2 := by
      calc (10000 : ℝ) = 100 ^ 2 := by norm_num
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) h_le_hyp_828 2
    have h_step_hyp_18690 : Y ≤ Y ^ 2 := by rw [_root_.sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    have h5 : 10000 * Y ^ 2 ≤ Y ^ 4 := by
      have h2 : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have core_arithmetic_eq_lem_23628 : 2000 * Y * (3 * Y) = 6000 * Y ^ 2 := by ring
    linarith
  have h_sum_hyp_26 : ∑ v, w.d.D (E.z v) ≤ X ^ 5 := by
    calc ∑ v, w.d.D (E.z v) ≤ ∑ _v : Fin m, (B + 2000 * R * (2 * T + 1)) :=
          Finset.sum_le_sum fun v _ => h_step_hyp_43102 v
      _ = m * (B + 2000 * R * (2 * T + 1)) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ X * Y ^ 4 := mul_le_mul (hm'.trans h_step_hyp_880) h_exp_le_hyp_126 hc0 (by linarith)
      _ ≤ X * X ^ 4 := by gcongr
      _ = X ^ 5 := by ring
  have h_step_hyp_30444 : 100 * X ≤ X ^ 2 := by rw [_root_.sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_5920 h_norm_lt_hyp_42.le
  have h_log_hyp_354 : 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * (2 * X ^ 2) := by
    rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | hpos
    · simp [h0]
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast hpos
      have h_lt_hyp_1960 : (1 : ℝ) ≤ E.H := by exact_mod_cast hH
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by linarith)),
        Real.log_mul (by norm_num) (ne_of_gt (by linarith))]
      have sqrtNormIntegralDef := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have lR := Real.log_le_sub_one_of_pos (show (0 : ℝ) < E.PolynomialRingsNs1248 by linarith)
      have val_fld_6406 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hinner : ∑ v, w.d.D (E.z v) + 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ X ^ 6 := by
    have h_le_hyp_630 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ h_step_hyp_53190 h_eq_hyp_1778 2
    have h4 : 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * (2 * X ^ 2) ≤ 4000 * X ^ 4 := by
      calc 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * (2 * X ^ 2) = 4000 * ((E.PolynomialRingsNs1248 : ℝ) ^ 2 * X ^ 2) := by ring
        _ ≤ 4000 * (X ^ 2 * X ^ 2) := by gcongr
        _ = 4000 * X ^ 4 := by ring
    have core_arithmetic_eq_lem_23628 : X ^ 5 + 4000 * X ^ 4 ≤ X ^ 6 := by
      have h7 : X + 4000 ≤ X ^ 2 := by linarith
      calc X ^ 5 + 4000 * X ^ 4 = X ^ 4 * (X + 4000) := by ring
        _ ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = X ^ 6 := by ring
    linarith
  have h_step_hyp_41356 : IsLogPrimeInjEqZeroPred w.d E ≤ 2 * X ^ 7 := by
    unfold IsLogPrimeInjEqZeroPred
    calc 2 * (E.PolynomialRingsNs1248 : ℝ) * (∑ v, w.d.D (E.z v) + 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248))
        ≤ 2 * (E.PolynomialRingsNs1248 : ℝ) * X ^ 6 := by gcongr
      _ ≤ 2 * X * X ^ 6 := by gcongr
      _ = 2 * X ^ 7 := by ring
  have h_lt_hyp_632 : 0 < X ^ 80 := by positivity
  have h_lt_hyp_2188 : 0 < ω.Λ := lt_of_lt_of_le h_lt_hyp_632 hΛ
  rw [div_le_iff₀ h_lt_hyp_2188]
  have h_le_hyp_2322 : 16 ≤ X ^ 73 := by
    calc (16 : ℝ) ≤ X := by linarith
      _ = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 73 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_6192 : 0 ≤ X ^ 7 := by positivity
  have h_norm_lt_hyp_22 : X ^ 7 * 16 ≤ X ^ 80 := by
    calc X ^ 7 * 16 ≤ X ^ 7 * X ^ 73 := mul_le_mul_of_nonneg_left h_le_hyp_2322 h_le_hyp_6192
      _ = X ^ 80 := by ring
  linarith

attribute [-instance] PlacedTensorLiouville.Heights.instFactPrimeValNat_proofs PlacedTensorLiouville.Heights.instNeZeroNatHPowValPrime_proofs

theorem matrix_linear_prop_of_log_card_lem_2 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    (prop_fld_806 : 100 ≤ MatrixLinearNs540) (val_fld_3706 : ∀ α m μ, (b α m μ : ℝ) ≤ MatrixLinearNs540) (he₁ : e₁ ≤ MatrixLinearNs540)
    (prop_fld_186 : MatrixLinearNs540 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < h_le_hyp_13120)
    (prop_fld_2134 : ∀ P ∈ ω.S, h_le_hyp_13120 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (val_fld_2332 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ MatrixLinearNs540) (hV : ∀ α, Loc (V α))
    (prop_fld_166 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V)
    (hτ : 0 ≤ τ) (prop_fld_1744 : τ ≤ h_step_hyp_28944) (card_fld : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * h_step_hyp_28944 ≤ 1 / 2)
    (hc : Function.Injective c) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [Fintype h_step_hyp_44734] (X : towerBound → ZMod N) (T₀ : towerBound → h_step_hyp_47426) (T₁ : towerBound → h_step_hyp_44734)
    (h_le_hyp_470 : MatrixLinearNs1134 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (h_mem_hyp_3464 : (Fintype.card h_step_hyp_47426 : ℝ) ≤ Real.exp T) (h_exp_card_le_hyp_4 : (Fintype.card h_step_hyp_44734 : ℝ) ≤ Real.exp T) (h_le_hyp_10942 : V none = core_arithmetic_iff_lem_206 X)
    (h_step_hyp_53970 : ∀ a, IsConvexMeasureEqPred184 (V (some (.inl a))) T₀) (hV₁ : ∀ b', IsConvexMeasureEqPred184 (V (some (.inr b'))) T₁) (v' : ℤ) (h_log_hyp_294 : Real.log (1 + |(v' : ℝ)|) ≤ T ^ 2)
    (hv' : ω.ConvexMeasureNs2124 ε fun P => ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (h_eq_hyp_636 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ core_arithmetic_iff_lem_206 X ω + v' * V (some (.inr j)) ω) ≤ h_step_hyp_28944) :
    ∃ x' : w.A.M.F, w.A.ConvexMeasureReductionNs2 x' ∧ ConvexMeasureNs836 x' (IsLogCardNeZeroPred MatrixLinearNs540 T) ∧
      dist x' (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3 ∧
      norm_integral_eq_of_measurable_lem x' ^ 2 ≤ coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ CoreArithmeticNs1746 : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ v : Fin k, CoreArithmeticNs1746.g v.castSucc = D.g v) →
        (∀ v : Fin k, CoreArithmeticNs1746.z v.castSucc = D.z v) → (∀ v : Fin k, CoreArithmeticNs1746.R v.castSucc = D.R v) →
        CoreArithmeticNs1746.g (Fin.last k) = convexMeasureDef_306 v' → CoreArithmeticNs1746.z (Fin.last k) = x' → CoreArithmeticNs1746.R (Fin.last k) = IsLogCardNeZeroPred MatrixLinearNs540 T →
        2 * k * lo * (IsPrimeSumIntegralNeZeroPred n (b none) + sumDef_352 n (fun a : σ₀ => b (some (.inl a)))) -
            coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          norm_integral_eq_of_measurable_lem (CoreArithmeticNs1746.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
  classical
  generalize h_step_hyp_7792 : ((k : ℝ) + 2) * (R + B + T + 100) = h_eq_hyp_9606 at hΛ
  set Y : towerBound → ZMod N × h_step_hyp_47426 := fun ω => (mvpolyPolyDef_12 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with h_step_hyp_54166
  obtain ⟨h_lt_hyp_1520, h_step_hyp_7008⟩ := CombinatoricsGraphNs870.combinatorics_graph_le_of_exp_card_lem (by linarith only [hT]) X T₀ T₁ h_le_hyp_470
    (fun ω => v' * V (some (.inr j)) ω) ((hV _).comp fun t => v' * t) hN h_mem_hyp_3464
  obtain ⟨x', h_step_hyp_27782, h_step_hyp_39028, h_step_hyp_9484, h_step_hyp_23484, h_step_hyp_62692, h_step_hyp_20090⟩ :=
    matrix_linear_le_lem_1262 w hT prop_fld_806 hlo (hlh.trans hhi) h_lt_hyp_1520 h_step_hyp_7008
  have h_step_hyp_51584 : (5 : ℝ) ≤ (k : ℝ) + 2 := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [this]
  have prop_fld_734 : ε < 1 := by
    by_contra h
    rw [not_lt] at h
    have := mul_le_mul h_step_hyp_51584 h (by norm_num) (by linarith only [h_step_hyp_51584])
    linarith only [this, hε]
  have he₀ : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (val_fld_5684 ⟨0, by omega⟩) prop_fld_734
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    exact dist_nonneg.trans (hQ E hE)
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem x' ^ 2 ≤ coreArithmeticDef_1628 MatrixLinearNs540 T h_step_hyp_28944 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h_sum_hyp_338 : √(2 * T) ≤ T := by
      rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
    have hA1 : 1 ≤ MatrixLinearNs540 * T := by nlinarith only [hT, prop_fld_806]
    have h1 : norm_integral_eq_of_measurable_lem x' ≤ MatrixLinearNs540 * T + 3 := by
      have := mul_le_mul_of_nonneg_left h_sum_hyp_338 (by linarith only [prop_fld_806] : (0 : ℝ) ≤ MatrixLinearNs540)
      linarith only [h_step_hyp_62692, this]
    have h2 : norm_integral_eq_of_measurable_lem x' ^ 2 ≤ (MatrixLinearNs540 * T + 3) ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 x') h1 2
    have hf : 0 ≤ coreArithmeticDef_620 (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * h_step_hyp_28944) (3 * T ^ 2) := Real.sqrt_nonneg _
    have h_lt_hyp_160 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [this]
    have e1 : (MatrixLinearNs540 * T) ^ 2 ≤ coreArithmeticDef_1238 MatrixLinearNs540 T h_step_hyp_28944 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
      unfold coreArithmeticDef_1238
      have val_fld_6406 : (1 : ℝ) ≤ 10 ^ 4 * T ^ 2 := by nlinarith only [hT]
      have hkf : (1 : ℝ) ≤ 1 + (k : ℝ) ^ 2 * coreArithmeticDef_620 (8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * h_step_hyp_28944) (3 * T ^ 2) := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2) hf
        linarith only [this]
      have h3 := one_le_mul_of_one_le_of_one_le val_fld_6406 hkf
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ MatrixLinearNs540 ^ 2 * T ^ 2)
      have e : (MatrixLinearNs540 * T) ^ 2 = MatrixLinearNs540 ^ 2 * T ^ 2 * 1 := by ring
      rw [e]
      refine h4.trans (le_of_eq ?_)
      ring
    have e2 : 6 * (MatrixLinearNs540 * T) + 9 ≤ 100 * k ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T := by
      have h5 := mul_le_mul h_lt_hyp_160 (by linarith only [he₀] : (3 : ℝ) ≤ e₁ + 3) (by norm_num) (by positivity)
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right h5 (by linarith only [hA1] : (0 : ℝ) ≤ MatrixLinearNs540 * T)
      have e : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * MatrixLinearNs540 * T = 100 * ((k : ℝ) ^ 2 * (e₁ + 3) * (MatrixLinearNs540 * T)) := by ring
      rw [e]
      linarith only [core_arithmetic_eq_lem_23628, hA1]
    have h7 : 0 ≤ 10 * MatrixLinearNs540 ^ 2 * T := by positivity
    have matrix_linear_eq_lem_9940 : (MatrixLinearNs540 * T + 3) ^ 2 = (MatrixLinearNs540 * T) ^ 2 + 6 * (MatrixLinearNs540 * T) + 9 := by ring
    unfold coreArithmeticDef_1628
    linarith only [h2, e1, e2, matrix_linear_eq_lem_9940, h7]
  refine ⟨x', h_step_hyp_27782, h_step_hyp_39028, h_step_hyp_9484, h_step_hyp_16176, ?_⟩
  intro CoreArithmeticNs1746 h_step_hyp_15664 witt_subspace_prop_lem_538 h_supp_mem_hyp_58 hgl h_log_height_finrank_le_hyp h_step_hyp_27298
  set norm_sum_le_lem_88 : Fin (k + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) c v' with hcs'
  have h_le_hyp_7624 : ∀ v, CoreArithmeticNs1746.g v = convexMeasureDef_306 (norm_sum_le_lem_88 v) := fun v =>
    Fin.lastCases (by simp [hcs', hgl]) (fun v => by simp [hcs', h_step_hyp_15664, hg]) v
  have h_step_hyp_31584 : ∀ v, w.A.ConvexMeasureReductionNs2 (CoreArithmeticNs1746.z v) := fun v =>
    Fin.lastCases (by simpa [h_log_height_finrank_le_hyp] using h_step_hyp_27782) (fun v => by simpa [witt_subspace_prop_lem_538] using hfin v) v
  have h_step_hyp_10502 : ∀ v, Real.log (1 + |(norm_sum_le_lem_88 v : ℝ)|) ≤ T ^ 2 := fun v =>
    Fin.lastCases (by simpa [hcs'] using h_log_hyp_294) (fun v => by simpa [hcs'] using diff_on_diff_exists_lem_8 v) v
  have hB0 : 0 ≤ B := (ConvexMeasureNs62.convex_measure_eq_zero_lem_348 w.d (hfin ⟨0, by omega⟩)).trans (hD _)
  have h_le_hyp_9770 : MatrixLinearNs540 ^ 2 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  have h_le_hyp_3052 : MatrixLinearNs540 ≤ R := by nlinarith
  have hR1 : 1 ≤ R := by have : 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 := by positivity
                         linarith
  have h_step_hyp_24504 : ∀ v, (CoreArithmeticNs1746.R v : ℝ) ≤ R := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [h_step_hyp_27298]
      have := Nat.ceil_lt_add_one (show 0 ≤ MatrixLinearNs540 ^ 2 * T ^ 2 by positivity)
      unfold IsLogCardNeZeroPred; linarith
    | cast v => rw [h_supp_mem_hyp_58]; exact hR v
  have h_witt_eq_hyp : ∀ v, w.d.D (CoreArithmeticNs1746.z v) ≤ B + 2000 * R * (2 * T + 1) := by
    intro v
    induction v using Fin.lastCases with
    | last =>
      rw [h_log_height_finrank_le_hyp]
      have : 2000 * MatrixLinearNs540 * (2 * T + 1) ≤ 2000 * R * (2 * T + 1) := by gcongr
      linarith
    | cast v =>
      rw [witt_subspace_prop_lem_538]
      have : 0 ≤ 2000 * R * (2 * T + 1) := by positivity
      linarith [hD v]
  obtain ⟨PolynomialRingsNs1928, h_step_hyp_61088, h_step_hyp_51276, h_step_hyp_38770, h_step_hyp_43106⟩ := core_arithmetic_eq_of_coprime_lem_28 w CoreArithmeticNs1746 norm_sum_le_lem_88 h_le_hyp_7624 h_step_hyp_31584 h_step_hyp_10502
  obtain ⟨PolynomialRingsNs1206, h_step_hyp_4904, h_step_hyp_50108, -, -⟩ := core_arithmetic_eq_of_coprime_lem_28 w D c hg hfin diff_on_diff_exists_lem_8
  have h_step_hyp_41356 := matrix_linear_le_of_log_lem_4 w PolynomialRingsNs1928 le_rfl hT hR1 (fun v => by rw [← h_step_hyp_61088] at h_step_hyp_24504; exact h_step_hyp_24504 v)
    (fun v => by rw [← h_step_hyp_61088] at h_witt_eq_hyp; exact h_witt_eq_hyp v) hB0 h_step_hyp_38770 h_step_hyp_43106 (h_step_hyp_7792 ▸ hΛ)
  have hct := prime_inj_ne_zero_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω PolynomialRingsNs1928
  have h_eq_hyp_2910 := (prime_inj_ne_zero_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω PolynomialRingsNs1206).1
  have M2 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 ω Finset.univ (fun _ => ε) (fun v P => ∀ E : Option (σ₀ ⊕ σ₁) → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))))
        ≤ e₁) (fun v _ => val_fld_5684 v)
  have h_eq_hyp_4124 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω prop_fld_2334 M2) hv') hct.2
  obtain ⟨P, hP, ⟨⟨hPc, h_step_hyp_29938⟩, h_step_hyp_35936⟩, h_step_hyp_56014⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω h_eq_hyp_4124 (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs : ε + (k : ℝ) * ε + ε = ((k : ℝ) + 2) * ε := by ring
    linarith only [h_step_hyp_41356, hε, hs])
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h_step_hyp_33464 : ∀ u : ℤ, ((u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ) ((u : ZMod P) : OnePoint (ZMod P)) :=
    fun u => (CombinatoricsGraphNs730.combinatorics_graph_prop_of_prime_lem P u).symm
  have h_inj_hyp_316 : Function.Injective (CombinatoricsGraphNs730.primePrimeDef_10 P c) := fun a a' h => by
    simp only [CombinatoricsGraphNs730.primePrimeDef_10, h_step_hyp_33464] at h
    exact hPc (OnePoint.coe_injective ((PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective h))
  have h_ne_hyp_36 : ∀ u, CombinatoricsGraphNs730.primePrimeDef_10 P c u ≠ ((v' : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := fun u h => by
    simp only [CombinatoricsGraphNs730.primePrimeDef_10, h_step_hyp_33464] at h
    exact h_step_hyp_35936 u (OnePoint.coe_injective ((PlacedTensorLiouville.MatrixLinearNs370.linear_recurrence_le_lem (P : ℕ)).injective h))
  have h_inj_hyp_340 : Function.Injective (CombinatoricsGraphNs870.IsExpCardZmodLePred P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' =>
        simp only [CombinatoricsGraphNs870.IsExpCardZmodLePred, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (h_ne_hyp_36 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last =>
        simp only [CombinatoricsGraphNs870.IsExpCardZmodLePred, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (h_ne_hyp_36 u)
      | cast u' => simp only [CombinatoricsGraphNs870.IsExpCardZmodLePred, Fin.lastCases_castSucc] at h; rw [h_inj_hyp_316 h]
  have h_step_hyp_9284 : ∀ v, CombinatoricsGraphNs870.IsExpCardZmodLePred P c v' v = ((norm_sum_le_lem_88 v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [CombinatoricsGraphNs870.IsExpCardZmodLePred, hcs']
    | cast u => simp [CombinatoricsGraphNs870.IsExpCardZmodLePred, hcs', CombinatoricsGraphNs730.primePrimeDef_10]
  have h_step_hyp_37470 : ∀ v, mvpolyPolySumDef_34 (PolynomialRingsNs1928.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs870.IsExpCardZmodLePred P c v' v)) = 0 := by
    intro v
    rw [h_step_hyp_9284, h_step_hyp_51276]
    simp [mvpolyPolySumDef_34, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
  have h_le_hyp_11578 : ∀ v, mvpolyPolySumDef_34 (PolynomialRingsNs1206.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (CombinatoricsGraphNs730.primePrimeDef_10 P c v)) = 0 := by
    intro v
    rw [h_step_hyp_50108]
    simp [mvpolyPolySumDef_34, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, CombinatoricsGraphNs730.primePrimeDef_10]
  obtain ⟨E, hE⟩ := prop_fld_166 P hP
  refine CombinatoricsGraphNs870.combinatorics_graph_prop_of_log_prime_lem_12 w j b V c D P hP v' hT (hn P hP) hcard hb prop_fld_806 val_fld_3706 he₁ hsupp prop_fld_2134 hint hk
    val_fld_2332 hlo hlh hhi hV ⟨E, hE⟩ hτ prop_fld_1744 card_fld he₀ hPc h_step_hyp_35936 (fun v => h_step_hyp_29938 v (Finset.mem_univ v)) X T₀ T₁ h_le_hyp_470 hN
    h_mem_hyp_3464 h_exp_card_le_hyp_4 h_le_hyp_10942 h_step_hyp_53970 hV₁ h_eq_hyp_636 x' (h_step_hyp_20090 P) CoreArithmeticNs1746 witt_subspace_prop_lem_538 h_log_height_finrank_le_hyp ?_ ?_
  · intro z hz
    have h := h_step_hyp_56014 (CombinatoricsGraphNs870.IsExpCardZmodLePred P c v') h_inj_hyp_340 h_step_hyp_37470 z (fun v => by rw [hz v, ← h_step_hyp_61088]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [ConvexMeasureNs2026.Data2.h, h_step_hyp_61088] using h
  · intro z hz
    have h := h_eq_hyp_2910 P (CombinatoricsGraphNs730.primePrimeDef_10 P c) h_inj_hyp_316 h_le_hyp_11578 z (fun v => by rw [hz v, ← h_step_hyp_4904]) OnePoint.infty (0, 1)
      (by simp)
    simpa only [ConvexMeasureNs2026.Data2.h, h_step_hyp_4904] using h

end AnalyticZeroFree
