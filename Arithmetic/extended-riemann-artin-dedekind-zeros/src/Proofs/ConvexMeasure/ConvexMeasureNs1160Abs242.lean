module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs792MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
public import Proofs.ConvexMeasure.BelowConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1292ConvexMeasure376

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1160

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.ConvexMeasureNs1292

private def absDef_242 : Node2 → ℕ
  | none => 4
  | some _ => 3

private theorem convex_measure_le_lem_2136 (v : Node2) : mvpolyPolyDef_574 v = (absDef_242 v : ℝ≥0) := by
  cases v <;> simp [mvpolyPolyDef_574, absDef_242]

private theorem abs_le_lem_2362 (v : Node2) : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by
  cases v <;> norm_num [mvpolyPolyDef_574]

private theorem sum_le_lem_796 (v : Node2) : absDef_242 v ≤ 4 := by
  cases v <;> simp [absDef_242]

private theorem sum_eq_lem_78 (ρ : Node2 → ℕ) :
    matrixLinearDef_392 (fun v => (ρ v : ℝ≥0)) = ((∑ i : Fin 3, absDef_242 (injAbsDef_2 i) * ρ (injAbsDef_2 i) : ℕ) : ℝ≥0) := by
  simp only [matrixLinearDef_392, convex_measure_le_lem_2136]
  push_cast
  rfl

private theorem convex_measure_eq_lem_42 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] (c : ℝ≥0) (F : ∀ α, ConvexMeasureNs1988 w (Γ α)) :
    ConvexMeasureNs1988.smul c (ConvexMeasureNs1988.coreArithmeticDef_34 F) = ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul c (F α) := by
  apply ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.combinatorics_graph_eq_lem_3424
  funext X
  show c • core_arithmetic_prop_lem_1546 Finset.univ (fun α => (F α).Y fun o => X o α) =
    core_arithmetic_prop_lem_1546 Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold core_arithmetic_prop_lem_1546
  generalize (Finset.univ : Finset σ).toList = l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, CoreArithmeticNs3666.convex_measure_eq_lem_5054, ih]

private theorem convex_measure_le_of_exp_lem_2 {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} (hR : ConvexMeasureNs326 c sc g) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) : 0 < (ϖ : ℝ) ∧ (ϖ : ℝ)⁻¹ ≤ 3 * (sc.T ^ 8)⁻¹ := by
  have h_mem_hyp_2884 : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_ne_zero_hyp_1776 : 0 < (ϖ : ℝ) := by rw [hϖ]; positivity
  refine ⟨h_ne_zero_hyp_1776, ?_⟩
  have hτ : sc.τ ≤ (sc.T ^ 8)⁻¹ := by
    have h1 := sc.prop_fld_2020
    have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.tot_deg_le_lem_36 val_fld_2864.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
    have h4 : (1 / sc.T / sc.T) ^ 4 = (sc.T ^ 8)⁻¹ := by field_simp
    linarith
  have h_val_hyp_2 : g.β⁻¹ ≤ (sc.T ^ 8)⁻¹ := h_mem_hyp_2884.trans hτ
  have h_le_hyp_4038 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]; nlinarith
  have h5 : (ϖ : ℝ)⁻¹ ≤ (2 / 5 * g.β)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_4038
  have core_arithmetic_eq_lem_23628 : (2 / 5 * g.β)⁻¹ = 5 / 2 * g.β⁻¹ := by field_simp
  have h7 : (0 : ℝ) ≤ (sc.T ^ 8)⁻¹ := by positivity
  linarith

private theorem convex_measure_le_lem_2384 (sc : CoreArithmeticNs3364) :
    0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 ∧ ConvexMeasureNs1482.tendstoDef sc 6 ≤ ConvexMeasureNs1482.tendstoDef sc 7 ∧ sc.T⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  refine ⟨by unfold ConvexMeasureNs1482.tendstoDef; positivity, ?_, ?_⟩
  · unfold ConvexMeasureNs1482.tendstoDef
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num
  · unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num

private theorem abelian_heights_le_of_log_lem_6 {T Θ M Gc S ϖ δ' o o₁ core_arithmetic_eq_lem_18972 h_eq_hyp_5750 : ℝ} (hT : 100 ≤ T) (h_le_hyp_6660 : 0 ≤ Θ) (prop_fld_1586 : Θ ≤ T)
    (hM : 1 ≤ M) (h_finrank_le_hyp_18 : Gc ≤ M) (h_ne_zero_hyp_1506 : 0 ≤ Gc) (h_step_hyp_14776 : Gc ≤ T) (hS0 : 0 ≤ S) (hS : S ≤ 12 * Θ)
    (hϖ : 0 < ϖ) (h_le_hyp_1986 : ϖ⁻¹ ≤ 3 * (T ^ 8)⁻¹) (prop_fld_1140 : 0 ≤ δ') (ho : 0 ≤ o) (ho₁ : o₁ = 8 * Θ * (T ^ 10)⁻¹)
    (h_exp_le_hyp_48 : 0 ≤ core_arithmetic_eq_lem_18972) (h_le_hyp_11184 : core_arithmetic_eq_lem_18972 ≤ h_eq_hyp_5750) (h_abs_le_hyp_42 : T⁻¹ ≤ h_eq_hyp_5750) :
    3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 / ϖ) +
        2 * (3 * ((2 * o₁ + 22 / ϖ) * Gc) + √(Gc * (3 * (10 * (1 + S) * o₁ + 100 * (1 + S) / ϖ) + core_arithmetic_eq_lem_18972) ^ 2)) ≤
      100 * (δ' + o + h_eq_hyp_5750) * √M := by
  have val_fld_2864 : 0 < T := by linarith
  have h_val_lt_hyp_40 : T * T⁻¹ = 1 := mul_inv_cancel₀ val_fld_2864.ne'
  set v := T⁻¹ with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : 0 < v := inv_pos.mpr val_fld_2864
  have hv1 : v ≤ 1 / 100 := by
    rw [core_arithmetic_eq_lem_15176, inv_le_comm₀ val_fld_2864 (by norm_num)]
    norm_num
    linarith
  rw [← inv_pow] at h_le_hyp_1986 ho₁
  rw [← core_arithmetic_eq_lem_15176] at h_le_hyp_1986 ho₁
  set q := ϖ⁻¹ with hq
  have polynomial_rings_eq_lem_1442 : 0 < q := inv_pos.mpr hϖ
  simp only [div_eq_mul_inv]
  rw [← hq]
  have h_le_hyp_12368 : 0 ≤ o₁ := by
    rw [ho₁]
    exact mul_nonneg (mul_nonneg (by norm_num) h_le_hyp_6660) (pow_nonneg abs_sum_le_lem_246.le _)
  have h_le_hyp_9052 : o₁ ≤ 8 * v ^ 9 := by
    rw [ho₁]
    have h1 : Θ * v ^ 10 ≤ T * v ^ 10 := mul_le_mul_of_nonneg_right prop_fld_1586 (pow_nonneg abs_sum_le_lem_246.le _)
    have h2 : T * v ^ 10 = v ^ 9 := by linear_combination v ^ 9 * h_val_lt_hyp_40
    have h3 : 8 * Θ * v ^ 10 = 8 * (Θ * v ^ 10) := by ring
    rw [h3]
    linarith
  have h_ne_zero_hyp_72 : Gc * o₁ ≤ 8 * v ^ 8 := by
    have h1 : Gc * o₁ ≤ T * (8 * v ^ 9) := mul_le_mul h_step_hyp_14776 h_le_hyp_9052 h_le_hyp_12368 (by linarith)
    have h2 : T * (8 * v ^ 9) = 8 * v ^ 8 := by linear_combination 8 * v ^ 8 * h_val_lt_hyp_40
    linarith
  have h_card_hyp_48 : Gc * q ≤ 3 * v ^ 7 := by
    have h1 : Gc * q ≤ T * (3 * v ^ 8) := mul_le_mul h_step_hyp_14776 h_le_hyp_1986 polynomial_rings_eq_lem_1442.le (by linarith)
    have h2 : T * (3 * v ^ 8) = 3 * v ^ 7 := by linear_combination 3 * v ^ 7 * h_val_lt_hyp_40
    linarith
  have h_le_hyp_9102 : 1 + S ≤ 13 * T := by linarith
  have h_le_hyp_10120 : 0 ≤ 1 + S := by linarith
  have hSo : (1 + S) * o₁ ≤ 104 * v ^ 8 := by
    have h1 : (1 + S) * o₁ ≤ (13 * T) * (8 * v ^ 9) := mul_le_mul h_le_hyp_9102 h_le_hyp_9052 h_le_hyp_12368 (by linarith)
    have h2 : (13 * T) * (8 * v ^ 9) = 104 * v ^ 8 := by linear_combination 104 * v ^ 8 * h_val_lt_hyp_40
    linarith
  have h_ideal_hyp_96 : (1 + S) * q ≤ 39 * v ^ 7 := by
    have h1 : (1 + S) * q ≤ (13 * T) * (3 * v ^ 8) := mul_le_mul h_le_hyp_9102 h_le_hyp_1986 polynomial_rings_eq_lem_1442.le (by linarith)
    have h2 : (13 * T) * (3 * v ^ 8) = 39 * v ^ 7 := by linear_combination 39 * v ^ 7 * h_val_lt_hyp_40
    linarith
  have h_le_hyp_6172 : v ^ 8 ≤ v ^ 7 := pow_le_pow_of_le_one abs_sum_le_lem_246.le (by linarith) (by norm_num)
  have h_le_hyp_8366 : 0 ≤ v ^ 7 := pow_nonneg abs_sum_le_lem_246.le _
  set X := 3 * (10 * (1 + S) * o₁ + 100 * (1 + S) * q) + core_arithmetic_eq_lem_18972 with hX
  have hXe : X = 30 * ((1 + S) * o₁) + 300 * ((1 + S) * q) + core_arithmetic_eq_lem_18972 := by rw [hX]; ring
  have h_step_hyp_61424 : 0 ≤ X := by
    rw [hXe]
    have := mul_nonneg h_le_hyp_10120 h_le_hyp_12368
    have := mul_nonneg h_le_hyp_10120 polynomial_rings_eq_lem_1442.le
    linarith
  have h_le_hyp_11880 : X ≤ 15000 * v ^ 7 + h_eq_hyp_5750 := by
    rw [hXe]
    linarith
  have hsG : √(Gc * X ^ 2) = √Gc * X := by
    rw [Real.sqrt_mul h_ne_zero_hyp_1506, Real.sqrt_sq h_step_hyp_61424]
  rw [hsG]
  have h_step_hyp_40234 : 1 ≤ √M := Real.one_le_sqrt.mpr hM
  have h_le_hyp_9794 : √Gc ≤ √M := Real.sqrt_le_sqrt h_finrank_le_hyp_18
  have linear_recurrence_eq_lem_486 : √Gc * X ≤ √M * (15000 * v ^ 7 + h_eq_hyp_5750) :=
    mul_le_mul h_le_hyp_9794 h_le_hyp_11880 h_step_hyp_61424 (by linarith)
  have k1' : √Gc * X ≤ 15000 * (v ^ 7 * √M) + h_eq_hyp_5750 * √M := by
    have : √M * (15000 * v ^ 7 + h_eq_hyp_5750) = 15000 * (v ^ 7 * √M) + h_eq_hyp_5750 * √M := by ring
    linarith
  have h_le_hyp_9886 : v ^ 6 ≤ (1 / 100) ^ 6 := pow_le_pow_left₀ abs_sum_le_lem_246.le hv1 6
  have h_mvpoly_poly_eq_hyp_6 : 32000 * v ^ 7 ≤ v := by
    have e1 : 32000 * v ^ 7 = v * (32000 * v ^ 6) := by ring
    have e2 : 32000 * v ^ 6 ≤ 1 := by norm_num at h_le_hyp_9886 ⊢; linarith
    rw [e1]
    calc v * (32000 * v ^ 6) ≤ v * 1 := mul_le_mul_of_nonneg_left e2 abs_sum_le_lem_246.le
      _ = v := mul_one v
  have h_sqrt_card_eq_hyp_2 : 0 ≤ √M := by linarith
  have linear_recurrence_eq_lem_500 : o ≤ o * √M := le_mul_of_one_le_right ho h_step_hyp_40234
  have linear_recurrence_eq_lem_320 : v ^ 7 ≤ v ^ 7 * √M := le_mul_of_one_le_right h_le_hyp_8366 h_step_hyp_40234
  have linear_recurrence_eq_lem_844 : 32000 * (v ^ 7 * √M) ≤ h_eq_hyp_5750 * √M := by
    have : 32000 * (v ^ 7 * √M) = (32000 * v ^ 7) * √M := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (h_mvpoly_poly_eq_hyp_6.trans h_abs_le_hyp_42) h_sqrt_card_eq_hyp_2
  have linear_recurrence_eq_lem_372 : 0 ≤ δ' * √M := mul_nonneg prop_fld_1140 h_sqrt_card_eq_hyp_2
  have core_arithmetic_le_of_matrix_zmod_lem : 0 ≤ h_eq_hyp_5750 * √M := mul_nonneg (le_trans abs_sum_le_lem_246.le h_abs_le_hyp_42) h_sqrt_card_eq_hyp_2
  have core_arithmetic_eq_lem_21820 : 0 ≤ o * √M := mul_nonneg ho h_sqrt_card_eq_hyp_2
  have eL : 3 * (4 * (δ' * √M) + 20 * (o + Gc * o₁) + 100 * q) +
      2 * (3 * ((2 * o₁ + 22 * q) * Gc) + √Gc * X) =
      12 * (δ' * √M) + 60 * o + 72 * (Gc * o₁) + 300 * q + 132 * (Gc * q) + 2 * (√Gc * X) := by ring
  have coreArithmeticDef_1016 : 100 * (δ' + o + h_eq_hyp_5750) * √M = 100 * (δ' * √M) + 100 * (o * √M) + 100 * (h_eq_hyp_5750 * √M) := by ring
  rw [eL, coreArithmeticDef_1016]
  linarith

theorem combinatorics_graph_le_lem_2276 : ∀ c₀ ce : ℕ, ∃ C₁ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 1 ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T →
    (sc.T ^ ce)⁻¹ ≤ sc.e →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ), kl ≤ i₀ → i₀ + val_fld_1420 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → val_fld_1420 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), 𝓔.Nonempty → Function.Injective (convexMeasureDef_790 𝓔 N) →
      (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * m : ℝ≥0) id (matrix_linear_le_lem_562 𝓔 N ϖ R)) (ConvexMeasureNs1482.tendstoDef sc 6) →
      PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : ZmodStruct6 G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : Node2 → ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (ρ : Node2 → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, PolynomialRingsNs52.TensorLiouvilleNs16 (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (IsZmodZmodPropPred30 𝓔 N) (x v)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ v : ℝ≥0) id (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) (δ' * √(Fintype.card (ZmodStruct6 G κ m)))) →
      Le (IsZmodZmodPropPred30 𝓔 N) (convexMeasureDef_876 ϖ Rx x)
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 ((5 * m : ℝ≥0) + matrixLinearDef_392 fun v => (ρ v : ℝ≥0)) id (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R))
        (C₁ * (δ' + o + ConvexMeasureNs1482.tendstoDef sc 7) * √(Fintype.card (ZmodStruct6 G κ m))) := by
  intro c₀ ce
  refine ⟨100, ?_⟩
  intro C c h_step_hyp_4288 hc w sc g h_step_hyp_6722 h_eq_hyp_6304 hce h_mem_hyp_2032 h_le_hyp_8320 h_step_hyp_56632 ε Θ m κ hε prop_fld_734 hη hκ hm hmn h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 hY hΘ h_step_hyp_40896
    prop_fld_1586 ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35196 h_le_hyp_2592 N _ hN h_log_le_hyp_632 𝓔 h_step_hyp_38796 hinj log_height_finrank_log_le_lem_8 R hR1 h_le_hyp_668 h_step_hyp_47996 absDef_164 G _ _ _ q _ x ρ
    δ' S Λ e hG hS hΛ hρ hq hx Rx o hxR hle
  set M : ℕ := Fintype.card (ZmodStruct6 G κ m) with h_step_hyp_22732
  obtain ⟨h_ne_zero_hyp_1776, h_step_hyp_944⟩ := convex_measure_le_of_exp_lem_2 h_step_hyp_6722 hϖ
  have ht : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_ne_zero_hyp_1776
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
    refine ⟨by decide, fun v => by simp⟩
  have hk : 0 < 3 := by norm_num
  have h_le_hyp_15456 : (ϖ : ℝ) * Θ ^ 8 ≤ R :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h_step_hyp_4288) h_ne_zero_hyp_1776.le).trans hR1
  obtain ⟨h_finite_hyp_74, h_step_hyp_10612, hIP⟩ := convex_measure_prop_of_log_inj_lem_32 (w := w) (sc := sc) hc (by omega) hε prop_fld_734 hκ hm h_le_hyp_6188 h_le_hyp_4042 hΘ h_step_hyp_40896 prop_fld_1586 hN h_log_le_hyp_632
    hinj log_height_finrank_log_le_lem_8 h_ne_zero_hyp_1776 h_le_hyp_15456
  set o₁ : ℝ := 8 * Θ * (sc.T ^ 10)⁻¹ with ho₁
  set z : Fin 3 → ConvexMeasureNs1988 w (MatrixLinearNs2330 𝓔 N) := fun i =>
    PolynomialRingsNs52.convex_measure_prop_lem_130 ((absDef_242 (injAbsDef_2 i) * ρ (injAbsDef_2 i) : ℕ) : ℝ≥0) id
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N))) with hz
  have h_step_hyp_9530 : ∀ i : Fin 3, ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ (injAbsDef_2 i) : ℝ≥0) id (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N))) =
      ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => z i := by
    intro i
    have hc' : mvpolyPolyDef_574 (injAbsDef_2 i) * (ρ (injAbsDef_2 i) : ℝ≥0) = ((absDef_242 (injAbsDef_2 i) * ρ (injAbsDef_2 i) : ℕ) : ℝ≥0) := by
      rw [convex_measure_le_lem_2136]; push_cast; ring
    rw [convex_measure_eq_lem_42]
    congr 1
    funext _
    rw [ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_eq_lem_7210, hc']
  have h_eq_hyp_96 : ∀ i : Fin 3, ((absDef_242 (injAbsDef_2 i) * ρ (injAbsDef_2 i) : ℕ) : ℝ) ≤ 4 * Θ := by
    intro i
    push_cast
    exact mul_le_mul (by exact_mod_cast sum_le_lem_796 _) (hρ _) (by positivity) (by norm_num)
  have hzI : ∀ i, PolynomialRingsNs52.WittSubspaceNs982 (z i) (R / ϖ) o₁ := fun i => h_step_hyp_10612 _ _ (h_eq_hyp_96 i)
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_12368 : 0 ≤ o₁ := mul_nonneg (mul_nonneg (by norm_num) h_le_hyp_6660) (inv_nonneg.mpr (pow_nonneg val_fld_2864.le _))
  have h_lt_hyp_1132 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_lt_hyp_2154 : 0 < M := Fintype.card_pos_iff.mpr ⟨((Classical.arbitrary G, ⟨0, h_lt_hyp_1132⟩), 0)⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_lt_hyp_2154
  have h_step_hyp_40234 : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have : Nonempty 𝓔 := h_step_hyp_38796.to_subtype
  obtain ⟨E, -, -, hE, -⟩ := disjoint_exists_lem_62 ((∀ α, ZMod (q α)) × (G → MatrixLinearNs2330 𝓔 N)) ∅
  have val_fld_4130 : 0 ≤ δ' := by
    have h := dist_nonneg.trans ((hle none).2 (fun ω => (E ω).1) (fun ω => (E ω).2) hE)
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.mp hneg) h_step_hyp_40234
    linarith
  have h_le_hyp_1724 : 0 ≤ o := by
    have h_exp_le_hyp_114 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (E ω).1) (fun ω => (E ω).2)) := hE
    obtain ⟨u, -, hd⟩ := hxR none (fun ω => (E ω).1) (convex_measure_iff_lem_102.mp h_exp_le_hyp_114).1
    exact dist_nonneg.trans hd
  have hyI : ∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => z i) (((Fintype.card G * R : ℕ) : ℝ) / ϖ)
      (Fintype.card G * o₁) := by
    intro i
    refine convex_measure_prop_lem_376 (card_prop_lem_38 fun _ => hzI i) (le_of_eq ?_) le_rfl
    push_cast
    ring
  have hA : ∀ i : Fin 3, Le (IsZmodZmodPropPred30 𝓔 N) (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (x (injAbsDef_2 i)))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => z i) (4 * (δ' * √(M : ℝ))) := by
    intro i
    rw [← h_step_hyp_9530 i]
    exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 (hle _) _)
      (mul_le_mul_of_nonneg_right (abs_le_lem_2362 _) (mul_nonneg val_fld_4130 h_step_hyp_40234.le))
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ Fintype.card G * o₁ := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_12368
  have h_card_eq_hyp_36 := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_582 matrix_linear_exists_lem_288 hk ht (R := Rx) (R' := Fintype.card G * R)
    (ξ := fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (x (injAbsDef_2 i))) (y := fun i => ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : G => z i)
    (o := o + Fintype.card G * o₁) hA
    (fun i => convex_measure_prop_lem_376 (hxR _) le_rfl (by linarith)) (fun i => convex_measure_prop_lem_376 (hyI i) le_rfl (by linarith))
  have hD := PolynomialRingsNs52.convex_measure_eq_lem_1682 h_card_eq_hyp_36 3
  have CoreArithmeticNs3744 := PolynomialRingsNs52.card_eq_of_inj_lem inj_eq_lem_582 matrix_linear_exists_lem_288 hk ht (σ := G) (R := Fintype.card G * R) (R' := R) le_rfl
    (fun i (_ : G) => z i) (o := o₁) (fun i _ => hzI i)
  have h_eq_hyp_1916 := PolynomialRingsNs52.MatrixLinearExpansionNs.smul 3 CoreArithmeticNs3744
  rw [convex_measure_eq_lem_42] at h_eq_hyp_1916
  have IsAbsIffPred42 := ArtinDedekindLSeries.CoreArithmeticNs32.convex_measure_prop_of_inj_lem_24 inj_eq_lem_582 matrix_linear_exists_lem_288 hk ht (R := R) (R₀ := R)
    (fun i => absDef_242 (injAbsDef_2 i) * ρ (injAbsDef_2 i))
    (fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N)))
    (o := o₁) (fun i => h_finite_hyp_74 _) (fun i => h_step_hyp_10612 _ _ (h_eq_hyp_96 i)) hIP
  have MatrixLinearNs2122 := PolynomialRingsNs52.MatrixLinearExpansionNs.smul 3 IsAbsIffPred42
  rw [ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_eq_lem_7210] at MatrixLinearNs2122
  have h3 : (3 : ℝ≥0) * (((∑ v : Fin 3, absDef_242 (injAbsDef_2 v) * ρ (injAbsDef_2 v) : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) =
      matrixLinearDef_392 fun v => (ρ v : ℝ≥0) := by
    rw [sum_eq_lem_78]
    push_cast
    field_simp
  rw [h3] at MatrixLinearNs2122
  have sumDef_212 := PolynomialRingsNs52.MatrixLinearExpansionNs.convex_measure_prop_lem_130 (matrixLinearDef_392 fun v => (ρ v : ℝ≥0)) id h_step_hyp_47996
  rw [ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_eq_lem_4850] at sumDef_212
  have E2 := ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_eq_lem_3854 MatrixLinearNs2122 sumDef_212
  have PolynomialRingsNs606 := PolynomialRingsNs52.MatrixLinearExpansionNs.coreArithmeticDef_34 (σ := G) (fun _ : G => E2)
  have E := ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1096.convex_measure_eq_lem_3854 h_eq_hyp_1916 PolynomialRingsNs606
  have hF := PolynomialRingsNs52.convex_measure_prop_lem_1752 hD E
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hF ?_
  obtain ⟨h_exp_le_hyp_48, h_le_hyp_11184, h_abs_le_hyp_42⟩ := convex_measure_le_lem_2384 sc
  have h_le_hyp_8128 : Θ ≤ sc.T := (le_self_pow₀ (by linarith) (by omega)).trans prop_fld_1586
  have h_finrank_le_hyp_18 : (Fintype.card G : ℝ) ≤ M := by
    have : Fintype.card G ≤ M := by
      rw [h_step_hyp_22732, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h_lt_hyp_1132 (Nat.succ_pos m))
    exact_mod_cast this
  have hS0 : (0 : ℝ) ≤ ∑ v : Fin 3, ((absDef_242 (injAbsDef_2 v) * ρ (injAbsDef_2 v) : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hS : ∑ v : Fin 3, ((absDef_242 (injAbsDef_2 v) * ρ (injAbsDef_2 v) : ℕ) : ℝ) ≤ 12 * Θ := by
    rw [Fin.sum_univ_three]
    linarith [h_eq_hyp_96 0, h_eq_hyp_96 1, h_eq_hyp_96 2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_ofNat, Nat.cast_ofNat]
  exact abelian_heights_le_of_log_lem_6 sc.artin_galois_le_lem_1846 h_le_hyp_6660 h_le_hyp_8128 hM1 h_finrank_le_hyp_18 (Nat.cast_nonneg _) hG hS0 hS h_ne_zero_hyp_1776 h_step_hyp_944 val_fld_4130 h_le_hyp_1724 rfl h_exp_le_hyp_48 h_le_hyp_11184 h_abs_le_hyp_42

end ConvexMeasureNs1160

end ArtinDedekindLSeries.MatrixLinearNs28
