module
public import Proofs.ConvexMeasure.ConvexMeasureNs212SumLePred24
public import Proofs.ConvexMeasure.ConvexMeasureNs978ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

namespace ConvexMeasureNs244

theorem card_le_of_inj_abs_lem {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) {IsMatrixLinearNePred4 : ℝ}
    (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (h_step_hyp_14068 : 0 ≤ IsMatrixLinearNePred4) :
    (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (2 * IsMatrixLinearNePred4 + 1) ^ (κ * (m + 1)) := by
  have hmem : ∀ x α, convexMeasureDef_790 𝓔 N x α ∈ Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋ := by
    intro x α
    have h := hR x α
    rw [Finset.mem_Icc]
    constructor
    · have h1 : ((-(convexMeasureDef_790 𝓔 N x α) : ℤ) : ℝ) ≤ IsMatrixLinearNePred4 := by
        have := neg_abs_le ((convexMeasureDef_790 𝓔 N x α : ℤ) : ℝ)
        push_cast
        linarith
      have h2 : -(convexMeasureDef_790 𝓔 N x α) ≤ ⌊IsMatrixLinearNePred4⌋ := Int.le_floor.mpr h1
      linarith
    · exact Int.le_floor.mpr (le_trans (le_abs_self _) h)
  let f : MatrixLinearNs2330 𝓔 N → (MatrixLinearNs1586 κ m → Finset.Icc (-⌊IsMatrixLinearNePred4⌋) ⌊IsMatrixLinearNePred4⌋) := fun x α => ⟨convexMeasureDef_790 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have h_eq_hyp_1912 : Fintype.card (MatrixLinearNs1586 κ m) = κ * (m + 1) := by
    simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  rw [h_eq_hyp_1912] at hc
  have hF0 : 0 ≤ ⌊IsMatrixLinearNePred4⌋ := Int.floor_nonneg.mpr h_step_hyp_14068
  have h0 : 0 ≤ ⌊IsMatrixLinearNePred4⌋ + 1 - -⌊IsMatrixLinearNePred4⌋ := by omega
  have e : (((⌊IsMatrixLinearNePred4⌋ + 1 - -⌊IsMatrixLinearNePred4⌋).toNat : ℕ) : ℝ) = 2 * (⌊IsMatrixLinearNePred4⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  have hfl := Int.floor_le IsMatrixLinearNePred4
  have hc' : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (((⌊IsMatrixLinearNePred4⌋ + 1 - -⌊IsMatrixLinearNePred4⌋).toNat : ℕ) : ℝ) ^ (κ * (m + 1)) := by
    exact_mod_cast hc
  rw [e] at hc'
  refine hc'.trans (pow_le_pow_left₀ ?_ (by linarith) _)
  have : (0 : ℝ) ≤ (⌊IsMatrixLinearNePred4⌋ : ℝ) := by exact_mod_cast hF0
  linarith

theorem log_le_lem_148 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem abs_le_lem_2362 (v : Node2) : (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [mvpolyPolyDef_574]

end ConvexMeasureNs244

open ConvexMeasureNs244

theorem exp_inj_le_lem : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {ε Θ : ℝ} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {ϖ : ℝ≥0}
      {R i₀ : ℕ},
    ConvexMeasureNs326 c sc g → ConvexMeasureNs1482.IsTendstoEqPred20 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (convexMeasureDef_790 𝓔 N) →
    (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7) := by
  refine ⟨5, 2, fun C c val_fld_3622 norm_le_lem_26 => ?_⟩
  intro w sc g ε Θ κ m N _ 𝓔 ϖ R i₀ h_card_lt_hyp mvpoly_poly_supp_mem_lem_114 hε hκ hm h_le_hyp_4042 hΘ h_step_hyp_40896 prop_fld_1586 hϖ h_lt_hyp_452 hRT hinj hB h_log_le_hyp_632 h_le_hyp_10528
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_4984 : (0 : ℝ) < Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNe : (N : ℝ) ≤ Real.exp Θ := by
    calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log val_fld_4070).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.mpr h_log_le_hyp_632
  have val_fld_5594 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have prop_fld_2190 : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ val_fld_5594 h_step_hyp_40896 m
  have h_card_le_hyp_188 : (κ : ℝ) * m ≤ Θ ^ 2 := by
    rw [sq]; exact mul_le_mul h_le_hyp_4042 hm hm0 h_le_hyp_6660
  have h_le_hyp_5472 : ((κ : ℝ) * m) ^ C ≤ (Θ ^ 2) ^ C := pow_le_pow_left₀ (by positivity) h_card_le_hyp_188 C
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    have a : 1 ≤ Real.exp Θ := Real.one_le_exp h_le_hyp_6660
    have b : 1 ≤ Θ ^ m := one_le_pow₀ h_le_hyp_10286
    have c' : 1 ≤ (Θ ^ 2) ^ C := one_le_pow₀ (one_le_pow₀ h_le_hyp_10286)
    rw [hP]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C :=
        mul_le_mul (mul_le_mul a b zero_le_one (by linarith)) c' zero_le_one (by positivity)
  have h_le_hyp_12050 : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ P := by
    rw [hP]
    exact mul_le_mul (mul_le_mul hNe prop_fld_2190 (by positivity) (Real.exp_pos _).le) h_le_hyp_5472 (by positivity)
      (by positivity)
  have h_card_le_hyp_260 := card_le_of_inj_abs_lem hinj hB (by positivity)
  have h_step_hyp_42050 : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (3 * P) ^ (κ * (m + 1)) :=
    h_card_le_hyp_260.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have h_step_hyp_17040 : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have h_log_le_hyp_672 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
  have heq : Real.log (3 * P) = Real.log 3 + Θ + m * Real.log Θ + C * (2 * Real.log Θ) := by
    rw [hP, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow]
    · push_cast
      ring
    all_goals positivity
  have h_log_hyp_2 : Real.log (3 * P) ≤ 4 * Θ ^ 2 := by
    rw [heq]
    have h_log_le_hyp_540 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have h1 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm h_step_hyp_17040 h_log_le_hyp_672 h_le_hyp_6660
    have h2 : (C : ℝ) * (2 * Real.log Θ) ≤ Θ * (2 * Θ) := mul_le_mul h_step_hyp_40896 (by linarith) (by linarith) h_le_hyp_6660
    have h3 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_le_hyp_6660
    linarith
  have hcard : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ Θ ^ C := by
    rcases Nat.eq_zero_or_pos (Fintype.card (MatrixLinearNs2330 𝓔 N)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have h_lt_hyp_1972 : (0 : ℝ) < Fintype.card (MatrixLinearNs2330 𝓔 N) := by exact_mod_cast hpos
      have h1 := Real.log_le_log h_lt_hyp_1972 h_step_hyp_42050
      rw [Real.log_pow] at h1
      have hk : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have := mul_le_mul h_le_hyp_4042 hm1 (by positivity) h_le_hyp_6660
        linarith
      have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * P) := Real.log_nonneg (by linarith)
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P)       ≤ 8 * Θ ^ 4 := by
        calc ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P) ≤ 2      * Θ ^ 2 * (4 * Θ ^ 2) :=
              mul_le_mul hk h_log_hyp_2 h_ne_zero_hyp_608 (by positivity)
          _ = 8 * Θ ^ 4 := by ring
      have h5 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ h_le_hyp_10286 val_fld_3622
      have h_dvd_hyp_98 : 8 * Θ ^ 4 ≤ Θ ^ 5 := by
        have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by       positivity)
      linarith
  have hz : ∀ i : Fin 3, PolynomialRingsNs52.TensorLiouvilleNs16 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N)))
      (Θ ^ C) (8 * m) 0 := by
    intro i
    have h := PolynomialRingsNs52.convex_measure_prop_lem_350 (mvpolyPolyDef_574 (injAbsDef_2 i))
      (ConvexMeasureNs978.convex_measure_prop_of_log_card_lem_16 (w := w) (injAbsDef_2 i) (convexMeasureDef_790 𝓔 N) hcard)
    refine PolynomialRingsNs52.convex_measure_prop_lem_278 h ?_ (by simp)
    have := mul_le_mul_of_nonneg_right (abs_le_lem_2362 (injAbsDef_2 i)) (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  have h_lt_hyp_2036 := g.val_fld_5168
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by
    rw [hϖ]
    have := Real.exp_pos (i₀ * g.η)
    positivity
  have h_lt_hyp_78 : 0 < ϖ := by exact_mod_cast h_ne_zero_hyp_1776
  have h_mem_hyp_2336 := PolynomialRingsNs52.convex_measure_prop_of_inj_lem_20 inj_eq_lem_582 log_le_lem_148 (by norm_num : 0 < 3) h_lt_hyp_78 R hz
  have hΛ : ((3 : ℝ≥0) : ℝ) * (8 * m) ≤ 100 * m := by
    push_cast
    linarith
  have hT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 norm_le_lem_26).trans prop_fld_1586
  have val_fld_1524 : (10000 : ℝ) ≤ sc.T := by
    have : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
    norm_num at this
    linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := by
    unfold AnalyticZeroFree.ConvexMeasureNs326 AnalyticZeroFree.ArtinGaloisNs1314 at h_card_lt_hyp
    exact h_card_lt_hyp.2.2.2.1
  have he : ((3 : ℝ≥0) : ℝ) * (0 + 2 / (ϖ : ℝ)) ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
    have h_sum_hyp_8 : sc.T⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
      unfold ConvexMeasureNs1482.tendstoDef
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have val_fld_6406 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 norm_le_lem_26
    have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058; positivity)
    have h_le_hyp_1090 : 2 / 5 * sc.T ^ 2 ≤ (ϖ : ℝ) := by
      rw [hϖ]
      have h1 : sc.T ^ 2 ≤ g.β := val_fld_6406.trans hβ
      have h2 := mul_le_mul_of_nonneg_left he1 h_lt_hyp_2036.le
      linarith
    have hinv : sc.T⁻¹ * sc.T ^ 2 = sc.T := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h_le_hyp_1090 (inv_nonneg.mpr h_lt_hyp_1728.le)
    have h4 : 2 / (ϖ : ℝ) ≤ 1 / 3 * sc.T⁻¹ := by
      rw [div_le_iff₀ h_ne_zero_hyp_1776]
      linarith
    push_cast
    linarith
  exact PolynomialRingsNs52.convex_measure_prop_lem_278 (PolynomialRingsNs52.convex_measure_eq_lem_5460 _ (PolynomialRingsNs52.convex_measure_prop_lem_350 3 h_mem_hyp_2336)) hΛ he

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
