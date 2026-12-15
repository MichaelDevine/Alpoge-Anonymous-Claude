module
public import Proofs.ConvexMeasure.MatrixLinearNs28InjLe22
public import Proofs.ConvexMeasure.ConvexMeasureNs254ConvexMeasure1436
public import Proofs.ConvexMeasure.ConvexMeasureNs1934ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.CombinatoricsGraphNs796ExpEventuallyTendsto

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem exp_le_lem_304 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {ε Θ : ℝ} {κ m k N CoreArithmeticNs3984 q' : ℕ} [NeZero N] [NeZero CoreArithmeticNs3984] [NeZero q']
      {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {h_step_hyp_36032 : Finset (MatrixLinearNs1586 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl val_fld_1420 : ℕ} {δ : ℝ},
    ConvexMeasureNs326 c sc g → ConvexMeasureNs1482.IsTendstoEqPred20 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (convexMeasureDef_790 𝓔 N) →
    (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984) → h_step_hyp_36032.Nonempty →
    (∀ x α, |(convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984 x α : ℝ)| ≤ CoreArithmeticNs3984 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (CoreArithmeticNs3984 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ CoreArithmeticNs3984 →
    PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7) →
    PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R) (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * k : ℝ≥0) id (matrix_linear_le_lem_562 h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)) (ConvexMeasureNs1482.tendstoDef sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : MatrixLinearNs1586 κ k, ZmodLogZmodStruct w sc q' (IsSumZmodLePred g i₀ kl val_fld_1420 β), (∀ β, ConvexMeasureNs1482.AbsZmodStruct2 (ζ β)) →
    Le (zmodDef_64 (𝓔 := h_step_hyp_36032) (N₁ := q')) (matrix_linear_le_lem_562 (w := w) h_step_hyp_36032 CoreArithmeticNs3984 ϖ R)
      (ConvexMeasureNs1988.smul (5 * k : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ β).toConvexMeasureNs1988)) δ →
    Le (matrixZmodMatrixDef_6 (k := k) 𝓔 N (N₁ := q')) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.smul ((4 * m + k : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ β).toConvexMeasureNs1988)))
      (C₁ * (δ + (m + 1) * ConvexMeasureNs1482.tendstoDef sc 7)) := by
  obtain ⟨Co, matrix_linear_le_lem_796⟩ := MatrixLinearNs28.inj_le_lem_22
  refine ⟨3 * Co + 108, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m k N CoreArithmeticNs3984 q' _ _ _ 𝓔 h_step_hyp_36032 ϖ R i₀ kl val_fld_1420 δ h_step_hyp_6722 h_step_hyp_56632 hε hκ h_le_hyp_6188 h_le_hyp_4042 hΘ h_step_hyp_40896 h_eq_hyp_7168 hϖ
    h_lt_hyp_452 h_le_hyp_1496 hinj supp_coeff_le_of_mvpoly_poly_lem_80 h_log_le_hyp_632 h_step_hyp_59564 prop_fld_1586 schemes_curves_mem_lem_272 artin_galois_eq_lem_8704 h_inj_hyp_134 coeff_ne_zero_of_val_lem h_step_hyp_40632 h_le_hyp_9864 hq' absDef_164 h_step_hyp_47996 hδ ζ hζ hle
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_3876 : (62500 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (62500 : ℝ) ≤ 10 ^ 5) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_step_hyp_56632.1)
  have val_fld_5610 : 1 ≤ C := by omega
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : 1 ≤ m := by omega
  have h_le_hyp_4530 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast artin_galois_eq_lem_8704.le
  have h_step_hyp_24474 : (k : ℝ) ≤ Θ := hkm'.trans h_le_hyp_6188
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_eq_hyp_6542 : (1 : ℝ) ≤ CoreArithmeticNs3984 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne CoreArithmeticNs3984)
  have h_le_hyp_936 : (1 : ℝ) ≤ C := by exact_mod_cast val_fld_5610
  have h_le_hyp_4006 : Θ ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) prop_fld_1586
  have h_le_hyp_2796 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := ConvexMeasureNs1934.convex_measure_le_lem_2316 (by linarith) h_le_hyp_4006
  have h_step_hyp_39036 : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ConvexMeasureNs1934.convex_measure_le_lem_2316 (by positivity) (by rw [← pow_mul, mul_comm]; exact prop_fld_1586)
  have h_le_hyp_3790 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)) h_le_hyp_4006
  have h_le_hyp_5250 : Θ ^ 3 ≤ Θ ^ C := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_le_hyp_9436 : Θ ^ 11 ≤ Θ ^ C := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := by
    have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
    exact (Real.log_le_log val_fld_2864 (h_mem_hyp_1064.trans h_step_hyp_59564)).trans h_log_le_hyp_632
  have h_le_hyp_1724 : 0 < ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_1830 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have hlo : Real.log (ConvexMeasureNs1482.tendstoDef sc 6)⁻¹ ≤ Θ := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [Real.log_inv, Real.log_rpow val_fld_2864]
    have : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
    linarith
  have h_le_hyp_12034 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_13712 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := (Real.rpow_pos_of_pos val_fld_2864 _).le
  have h_mem_hyp_3552 : sc.T ^ c ≤ g.β := h_step_hyp_6722.2.2.2.1
  have h_ne_zero_hyp_1776 : 0 < (ϖ : ℝ) := by rw [hϖ]; have := g.val_fld_5168; positivity
  have h_le_hyp_1090 : 2 / 5 * sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058; positivity)
    have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
    have h_ne_zero_hyp_1696 := g.val_fld_5168
    have : sc.T ≤ g.β * Real.exp (i₀ * g.η) := h_mem_hyp_1064.trans (h_mem_hyp_3552.trans (le_mul_of_one_le_right h_ne_zero_hyp_1696.le he))
    linarith
  have h_le_hyp_5906 : Θ ^ C ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ h_ne_zero_hyp_1776, mul_comm]; exact h_lt_hyp_452
  have h_le_hyp_11280 : 100 / (ϖ : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    have h1 : 100 / (ϖ : ℝ) ≤ 250 / sc.T := by rw [div_le_div_iff₀ h_ne_zero_hyp_1776 val_fld_2864]; linarith
    exact h1.trans (ConvexMeasureNs1934.convex_measure_le_lem_2986 sc h_le_hyp_3876)
  have h_le_hyp_15332 : (CoreArithmeticNs3984 : ℝ) ≤ N := by
    have hP1 : 1 ≤ (C : ℝ) ^ k := one_le_pow₀ h_le_hyp_936
    have hP2 : 1 ≤ ((κ : ℝ) * k) ^ C :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_hyp_2576 (by exact_mod_cast schemes_curves_mem_lem_272))
    have h_eq_hyp_1636 : 1 ≤ sc.T ^ 4 := one_le_pow₀ val_fld_5822
    calc (CoreArithmeticNs3984 : ℝ) ≤ CoreArithmeticNs3984 * (C : ℝ) ^ k := le_mul_of_one_le_right (by positivity) hP1
      _ ≤ CoreArithmeticNs3984 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := le_mul_of_one_le_right (by positivity) hP2
      _ ≤ CoreArithmeticNs3984 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) h_eq_hyp_1636
      _ ≤ N := h_le_hyp_9864
  have h_log_le_hyp_820 : Real.log CoreArithmeticNs3984 ≤ Θ := (Real.log_le_log (by linarith) h_le_hyp_15332).trans h_log_le_hyp_632
  obtain ⟨h_step_hyp_24248, h_step_hyp_20932⟩ := ConvexMeasureNs1934.log_le_lem_1500 (A := (N : ℝ)) (κ := (κ : ℝ)) (j := m) (C := C) hΘ hN1 h_log_le_hyp_632
    val_fld_5610 h_step_hyp_40896 h_le_hyp_2576 h_le_hyp_4042 hm1 h_le_hyp_6188
  obtain ⟨h_step_hyp_21336, h_step_hyp_29702⟩ := ConvexMeasureNs1934.log_le_lem_1500 (A := (CoreArithmeticNs3984 : ℝ)) (κ := (κ : ℝ)) (j := k) (C := C) hΘ h_eq_hyp_6542 h_log_le_hyp_820
    val_fld_5610 h_step_hyp_40896 h_le_hyp_2576 h_le_hyp_4042 schemes_curves_mem_lem_272 h_step_hyp_24474
  have h_le_hyp_5096 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ (by linarith)
  have h_step_hyp_55546 : Θ * (Θ + 1) = Θ ^ 2 + Θ := by ring
  have h_card_le_hyp_188 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul h_le_hyp_4042 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have h_eq_hyp_8836 : (κ : ℝ) * (k + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul h_le_hyp_4042 (by linarith : (k : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have h_step_hyp_22396 : ∀ v : Node2, ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [mvpolyPolyDef_574]
  have h_log_le_hyp_806 : Real.log (ConvexMeasureNs1482.tendstoDef sc 6)⁻¹ ≤ Θ ^ 2 := hlo.trans (by linarith)
  have h_le_hyp_2054 : ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := ConvexMeasureNs1934.convex_measure_prop_of_log_inj_lem_2 (w := w) hinj h_step_hyp_24248 supp_coeff_le_of_mvpoly_poly_lem_80 hΘ hm1 h_le_hyp_6188 h_card_le_hyp_188 h_step_hyp_20932
      (δ := ConvexMeasureNs1482.tendstoDef sc 6 / 4) (by positivity) (by linarith)
      (ConvexMeasureNs1934.log_le_lem_1090 h_le_hyp_1724 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨mvpolyPolyDef_574 v • u, (hu.smul (mvpolyPolyDef_574 v)).mono ?_, ?_⟩
    · calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (h_step_hyp_22396 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_le_hyp_9436
        _ ≤ R / ϖ := h_le_hyp_5906
    · change dist (mvpolyPolyDef_574 v • u) (mvpolyPolyDef_574 v • (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)).Y X) ≤ ConvexMeasureNs1482.tendstoDef sc 6
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * dist u ((convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)).Y X) ≤ 4 * (ConvexMeasureNs1482.tendstoDef sc 6 / 4) :=
            mul_le_mul (h_step_hyp_22396 v) hd dist_nonneg (by norm_num)
        _ = ConvexMeasureNs1482.tendstoDef sc 6 := by ring
  have h_step_hyp_58180 : ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := ConvexMeasureNs1934.convex_measure_prop_of_log_inj_lem_2 (w := w) h_inj_hyp_134 h_step_hyp_21336 h_step_hyp_40632 hΘ schemes_curves_mem_lem_272 h_step_hyp_24474 h_eq_hyp_8836 h_step_hyp_29702
      (δ := ConvexMeasureNs1482.tendstoDef sc 6 / 4) (by positivity) (by linarith)
      (ConvexMeasureNs1934.log_le_lem_1090 h_le_hyp_1724 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨mvpolyPolyDef_574 v • u, (hu.smul (mvpolyPolyDef_574 v)).mono ?_, ?_⟩
    · calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (h_step_hyp_22396 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_le_hyp_9436
        _ ≤ R / ϖ := h_le_hyp_5906
    · change dist (mvpolyPolyDef_574 v • u) (mvpolyPolyDef_574 v • (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)).Y X) ≤ ConvexMeasureNs1482.tendstoDef sc 6
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * dist u ((convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)).Y X) ≤ 4 * (ConvexMeasureNs1482.tendstoDef sc 6 / 4) :=
            mul_le_mul (h_step_hyp_22396 v) hd dist_nonneg (by norm_num)
        _ = ConvexMeasureNs1482.tendstoDef sc 6 := by ring
  have hρ : ∀ v : Node2, ((absDef_550 m k v : ℝ≥0) : ℝ) ≤ Θ := by
    intro v
    cases v with
    | none => simp only [absDef_550, NNReal.coe_zero]; linarith
    | some a =>
      simp only [absDef_550, NNReal.coe_natCast]
      exact (Nat.cast_le.mpr (Nat.sub_le m k)).trans h_le_hyp_6188
  have h_le_hyp_2888 : 0 < ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ) := by positivity
  have h_step_hyp_23894 : ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h_log_hyp_416 : Real.log (ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ))⁻¹ ≤ Θ ^ 2 :=
    ConvexMeasureNs1934.log_le_lem_1090 h_le_hyp_1724 (by linarith) hlo (by linarith) hΘ
  have h_card_le_hyp_186 : ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k v) id (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))))
      (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 6) := by
    intro v X hX
    obtain ⟨u₁, hu₁, hd₁⟩ := ConvexMeasureNs1934.convex_measure_prop_of_log_inj_lem_2 (w := w) h_inj_hyp_134 h_step_hyp_21336 h_step_hyp_40632 hΘ schemes_curves_mem_lem_272 h_step_hyp_24474 h_eq_hyp_8836 h_step_hyp_29702 h_le_hyp_2888 h_step_hyp_23894 h_log_hyp_416 v X hX
    obtain ⟨tensorLiouvilleDef_56, hu₂, hd₂⟩ := ConvexMeasureNs1934.convex_measure_le_of_log_ncard_lem (w := w) h_inj_hyp_134 h_step_hyp_21336 h_step_hyp_40632 hΘ h_eq_hyp_8836 h_step_hyp_29702 h_le_hyp_2888 h_step_hyp_23894 h_log_hyp_416 X hX
    refine ⟨mvpolyPolyDef_574 v • (u₁ ⊞₂ absDef_550 m k v • tensorLiouvilleDef_56), ((hu₁.box (hu₂.smul (absDef_550 m k v))).smul (mvpolyPolyDef_574 v)).mono ?_, ?_⟩
    · have hr0 : ((absDef_550 m k v : ℝ≥0) : ℝ) * Θ ^ 8 ≤ Θ * Θ ^ 8 :=
        mul_le_mul_of_nonneg_right (hρ v) (by positivity)
      have core_arithmetic_eq_lem_2660 : Θ * Θ ^ 8 ≤ Θ ^ 10 := by
        have : Θ ^ 10 = Θ ^ 2 * Θ ^ 8 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (Θ ^ 10 + ((absDef_550 m k v : ℝ≥0) : ℝ) * Θ ^ 8) ≤ 4 * (Θ ^ 10 + Θ ^ 10) :=
            mul_le_mul (h_step_hyp_22396 v) (by linarith) (by positivity) (by norm_num)
        _ ≤ Θ * Θ ^ 10 := by
            have h_step_hyp_48100 : (0 : ℝ) ≤ Θ ^ 10 := by positivity
            have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ Θ by linarith) h_step_hyp_48100
            linarith
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_le_hyp_9436
        _ ≤ R / ϖ := h_le_hyp_5906
    · have h_step_hyp_61542 : dist tensorLiouvilleDef_56 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)) ≤ ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ) := hd₂
      change dist (mvpolyPolyDef_574 v • (u₁ ⊞₂ absDef_550 m k v • tensorLiouvilleDef_56))
        (mvpolyPolyDef_574 v • ((convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)).Y X ⊞₂ absDef_550 m k v • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)))
        ≤ ConvexMeasureNs1482.tendstoDef sc 6
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      have hb := CoreArithmeticNs3666.convex_measure_eq_lem_7224 u₁ (absDef_550 m k v • tensorLiouvilleDef_56) ((convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)).Y X)
        (absDef_550 m k v • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o))
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at hb
      have h_step_hyp_29196 : ((absDef_550 m k v : ℝ≥0) : ℝ) * dist tensorLiouvilleDef_56 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)) ≤
          Θ * (ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ)) := mul_le_mul (hρ v) h_step_hyp_61542 dist_nonneg (by linarith)
      have hsum : dist (u₁ ⊞₂ absDef_550 m k v • tensorLiouvilleDef_56)
          ((convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)).Y X ⊞₂ absDef_550 m k v • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)) ≤
          ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ) + Θ * (ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ)) := by linarith
      have e1 : ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ) + Θ * (ConvexMeasureNs1482.tendstoDef sc 6 / (8 * Θ)) = ConvexMeasureNs1482.tendstoDef sc 6 * ((1 + Θ) / (8 * Θ)) := by
        field_simp
      have e2 : (1 + Θ) / (8 * Θ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * dist (u₁ ⊞₂ absDef_550 m k v • tensorLiouvilleDef_56)
            ((convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984)).Y X ⊞₂ absDef_550 m k v • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o))
          ≤ 4 * (ConvexMeasureNs1482.tendstoDef sc 6 * (1 / 4)) := by
            rw [e1] at hsum
            exact mul_le_mul (h_step_hyp_22396 v) (hsum.trans (mul_le_mul_of_nonneg_left e2 h_le_hyp_1724.le)) dist_nonneg (by norm_num)
        _ = ConvexMeasureNs1482.tendstoDef sc 6 := by ring
  have h_step_hyp_6296 : PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := MatrixLinearNs2330 h_step_hyp_36032 CoreArithmeticNs3984) 1) ((⌈(ϖ : ℝ) * Θ ^ 8⌉₊ : ℕ) / ϖ) (ConvexMeasureNs1482.tendstoDef sc 6) := by
    intro X hX
    obtain ⟨u, hu, hd⟩ := ConvexMeasureNs1934.convex_measure_le_of_log_ncard_lem (w := w) h_inj_hyp_134 h_step_hyp_21336 h_step_hyp_40632 hΘ h_eq_hyp_8836 h_step_hyp_29702 h_le_hyp_1724 h_le_hyp_1830 h_log_le_hyp_806 X hX
    refine ⟨(1 : ℝ≥0) • u, (hu.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul, le_div_iff₀ h_ne_zero_hyp_1776, mul_comm]
      exact Nat.le_ceil _
    · change dist ((1 : ℝ≥0) • u) ((1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) ≤ ConvexMeasureNs1482.tendstoDef sc 6
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_one, one_mul]
      exact hd
  have h_log_ne_zero_hyp : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_632.trans h_le_hyp_2796
  have h_le_hyp_8556 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h_card_le_hyp_188.trans (this.trans (h_le_hyp_5250.trans h_step_hyp_39036))
  have h_step_hyp_30140 : ∀ v, Le (convexMeasureDef_814 𝓔 N h_step_hyp_36032 CoreArithmeticNs3984) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m k v) id (convexMeasureDef_10 (w := w) k v (convexMeasureDef_790 h_step_hyp_36032 CoreArithmeticNs3984))) (ConvexMeasureNs1482.tendstoDef sc 7) := fun v =>
    MatrixLinearNs28.convex_measure_prop_of_log_inj_lem_20 (B := (CoreArithmeticNs3984 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) h_step_hyp_56632 artin_galois_eq_lem_8704 hinj h_inj_hyp_134 h_step_hyp_40632 h_le_hyp_9864 h_log_ne_zero_hyp h_le_hyp_8556 v
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (k + 1) * q' : ℕ) : ℝ) / CoreArithmeticNs3984 := ⟨_, rfl⟩
  have h_ne_zero_hyp_1332 : (0 : ℝ) < CoreArithmeticNs3984 := by linarith
  have h_le_hyp_8702 : 0 ≤ τ := by rw [hτ]; positivity
  have h_le_hyp_11726 : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * CoreArithmeticNs3984 := by rw [hτ, div_mul_cancel₀ _ h_ne_zero_hyp_1332.ne']
  have h_le_hyp_5232 : τ ≤ (sc.T ^ 9)⁻¹ := by
    rw [hτ, div_le_iff₀ h_ne_zero_hyp_1332, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q' := by positivity
    have h_le_hyp_12992 : (κ : ℝ) * (k + 1) ≤ sc.T ^ 2 := by
      have : 2 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) val_fld_2864.le
      linarith
    have h_le_hyp_14124 : sc.T ^ 2 * sc.T ^ 9 ≤ sc.T ^ c := by
      rw [← pow_add]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
    calc (κ : ℝ) * (k + 1) * q' * sc.T ^ 9 = q' * ((κ : ℝ) * (k + 1) * sc.T ^ 9) := by ring
      _ ≤ q' * (sc.T ^ 2 * sc.T ^ 9) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h_le_hyp_12992 (by positivity)) polynomial_rings_eq_lem_1442
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left h_le_hyp_14124 polynomial_rings_eq_lem_1442
      _ ≤ CoreArithmeticNs3984 := hq'
  have hτ1 : τ ≤ 1 := h_le_hyp_5232.trans (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822))
  have h_lt_hyp_1572 : 0 < ϖ := NNReal.coe_pos.mp h_ne_zero_hyp_1776
  have key := matrix_linear_le_lem_796 (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := k) (N := N) (CoreArithmeticNs3984 := CoreArithmeticNs3984) (N₁ := q')
    (𝓔 := 𝓔) (h_step_hyp_36032 := h_step_hyp_36032) (ϖ := ϖ) (R := R) (R₀ := ⌈(ϖ : ℝ) * Θ ^ 8⌉₊) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420)
    (δ := δ) (δ' := ConvexMeasureNs1482.tendstoDef sc 7) (o := ConvexMeasureNs1482.tendstoDef sc 6) (e := ConvexMeasureNs1482.tendstoDef sc 7) (S := Θ ^ C) (τ := τ)
    h_step_hyp_56632 artin_galois_eq_lem_8704 h_lt_hyp_1572 h_le_hyp_11280 h_step_hyp_39036 hinj h_inj_hyp_134 coeff_ne_zero_of_val_lem h_le_hyp_2054 h_card_le_hyp_186 h_step_hyp_58180 h_le_hyp_13712 hδ h_le_hyp_13712 h_step_hyp_30140 absDef_164 h_le_hyp_8702 hτ1 h_le_hyp_11726 h_step_hyp_6296 h_step_hyp_47996 ζ hζ hle
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 key ?_
  have hS2 : Θ ^ C ≤ sc.T ^ 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact h_step_hyp_39036.trans (h1.trans (le_self_pow₀ val_fld_5822 (by norm_num)))
  have h_le_hyp_8318 : artinGaloisDef_72 τ (Θ ^ C) ≤ ConvexMeasureNs1482.tendstoDef sc 7 :=
    (ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs796.core_arithmetic_le_lem_2392 h_le_hyp_13692 h_le_hyp_8702 h_le_hyp_5232 (by positivity) hS2).trans
      (ConvexMeasureNs1934.convex_measure_le_lem_3160 sc h_le_hyp_13692)
  have core_arithmetic_exists_lem_758 : 0 ≤ artinGaloisDef_72 τ (Θ ^ C) := by unfold artinGaloisDef_72; exact Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_eq_hyp_8192 : (0 : ℝ) ≤ Co := by positivity
  have a1 : ((m : ℝ) + 1) * ConvexMeasureNs1482.tendstoDef sc 6 ≤ ((m : ℝ) + 1) * ConvexMeasureNs1482.tendstoDef sc 7 :=
    mul_le_mul_of_nonneg_left h_le_hyp_12034 (by positivity)
  have a2 : (Co : ℝ) * (((m : ℝ) + 1) * ConvexMeasureNs1482.tendstoDef sc 6) ≤ Co * (((m : ℝ) + 1) * ConvexMeasureNs1482.tendstoDef sc 7) :=
    mul_le_mul_of_nonneg_left a1 h_eq_hyp_8192
  have a3 : 100 * (m : ℝ) * artinGaloisDef_72 τ (Θ ^ C) ≤ 100 * ((m : ℝ) + 1) * ConvexMeasureNs1482.tendstoDef sc 7 := by
    have := mul_le_mul (show 100 * (m : ℝ) ≤ 100 * ((m : ℝ) + 1) by linarith) h_le_hyp_8318 core_arithmetic_exists_lem_758 (by positivity)
    linarith
  push_cast
  linarith [mul_nonneg h_eq_hyp_8192 hδ, mul_nonneg h_eq_hyp_8192 h_le_hyp_13712, mul_nonneg hm0 h_le_hyp_13712, mul_nonneg (mul_nonneg h_eq_hyp_8192 hm0) h_le_hyp_13712]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
