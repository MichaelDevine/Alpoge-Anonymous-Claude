module
public import Proofs.ConvexMeasure.MatrixLinearNs28InjLe22
public import Proofs.ConvexMeasure.ConvexMeasureNs254ConvexMeasure1436
public import Proofs.ConvexMeasure.ConvexMeasureNs2156ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs2156ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2156OriginConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

namespace ConvexMeasureNs2156

theorem convex_measure_le_lem_3872 {T τ S : ℝ} (hT : 100 ≤ T) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ 2 / T) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    artinGaloisDef_72 τ S ≤ 2 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have val_fld_2864 : 0 ≤ T := by linarith
  have h_lt_hyp_1728 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt val_fld_2864
  have det_eq_lem_132 : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_lt_hyp_1232 : 0 < √T := by linarith
  have h_step_hyp_50432 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg val_fld_2864, ← Real.sqrt_eq_rpow, div_le_iff₀ h_lt_hyp_1728]
    calc (2 : ℝ) ≤ √T := det_eq_lem_132
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h_lt_hyp_1232.ne', hsq]
  have h_cont_hyp_180 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans h_step_hyp_50432
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 h_cont_hyp_180 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul val_fld_2864]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS h_le_hyp_8702
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_cont_hyp_180 (Real.rpow_nonneg val_fld_2864 _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add h_lt_hyp_1728 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have deriv_coeff_nat_deg_le_lem_6 : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]; norm_num
  have hk : artinGaloisDef_72 τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold artinGaloisDef_72
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, deriv_coeff_nat_deg_le_lem_6]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864 _))
  exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)) (by norm_num))

theorem convex_measure_le_of_exp_lem_16 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {ϖ : ℝ} (i₀ : ℕ) (hT : 2500 ≤ sc.T)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_mem_hyp_2884 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 1000 / ϖ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
  have val_fld_2864 : 0 ≤ sc.T := by linarith
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hβ := g.val_fld_5168
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have h_irred_hyp : 2 / 5 * g.β ≤ ϖ := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left hex hβ.le
    linarith
  have h_lt_hyp_78 : 0 < ϖ := lt_of_lt_of_le (by positivity) h_irred_hyp
  refine ⟨h_lt_hyp_78, ?_⟩
  have h1 : 1000 / ϖ ≤ 2500 * g.β⁻¹ := by
    calc 1000 / ϖ ≤ 1000 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h_irred_hyp
      _ = 2500 * g.β⁻¹ := by field_simp; ring
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.tot_deg_le_lem_36 val_fld_2864
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864) h2 4
  have h4 : 2500 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos h_lt_hyp_1728 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    linarith [mul_le_mul_of_nonneg_right hT h7.le]
  have h5 : (sc.T ^ 7)⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg val_fld_2864, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have core_arithmetic_eq_lem_23628 := sc.prop_fld_2020
  linarith

theorem convex_measure_le_lem_3072 {Θ T : ℝ} {C j : ℕ} (hΘ : 1 ≤ Θ) (prop_fld_1586 : Θ ^ (1000 * C) ≤ T) (hj : j ≤ C) :
    Θ ^ j ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ j := by positivity
  have h1 : (Θ ^ j) ^ 1000 ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by omega)).trans prop_fld_1586
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast h0 (by norm_num)] at h2
  convert h2 using 2
  norm_num

end ConvexMeasureNs2156

open ConvexMeasureNs2156 in
theorem exp_le_lem_408 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {ε Θ : ℝ} {κ m N q' : ℕ} [NeZero N] [NeZero q']
      {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {ϖ : ℝ≥0} {R i₀ kl val_fld_1420 : ℕ},
    ConvexMeasureNs326 c sc g → ConvexMeasureNs1482.IsTendstoEqPred20 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (convexMeasureDef_790 𝓔 N) →
    (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ m → (q' : ℝ) * sc.T ^ c ≤ N →
    PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7) →
    ∀ ζ : ∀ β : MatrixLinearNs1586 κ 0, ZmodLogZmodStruct w sc q' (IsSumZmodLePred g i₀ kl val_fld_1420 β), (∀ β, ConvexMeasureNs1482.AbsZmodStruct2 (ζ β)) →
    Le (matrixZmodMatrixDef_6 (k := 0) 𝓔 N (N₁ := q')) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - 0 : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.smul ((4 * m + 0 : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ β).toConvexMeasureNs1988)))
      (C₁ * ((m + 1) * ConvexMeasureNs1482.tendstoDef sc 7)) := by
  obtain ⟨ComputableInjTypeclass, h_step_hyp_37584⟩ := inj_le_lem_22
  refine ⟨4 * ComputableInjTypeclass + 208, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m N q' _ _ 𝓔 ϖ R i₀ kl val_fld_1420 h_step_hyp_6722 h_step_hyp_56632 hε hκ h_le_hyp_6188 h_le_hyp_4042 hΘ h_step_hyp_40896 prop_fld_1586 hϖ hR1 h_le_hyp_668
    hinj supp_coeff_le_of_mvpoly_poly_lem_80 h_log_le_hyp_632 h_le_hyp_10528 h_le_hyp_9236 hm hq' absDef_164 ζ hζ
  have h_step_hyp_4288 : 8 ≤ C := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_4700 : (2500 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2500 : ℝ) ≤ 10 ^ 4).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num) : (10 : ℝ) ^ 4 ≤ 10 ^ 5000)) h_step_hyp_56632.1
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_hyp_9136 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := Real.rpow_nonneg val_fld_2864 _
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := (Real.log_le_log h_lt_hyp_1728 (h_mem_hyp_1064.trans h_le_hyp_10528)).trans h_log_le_hyp_632
  have hS : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) := ConvexMeasureNs2156.convex_measure_le_lem_3072 h_le_hyp_10286 h_le_hyp_9236 le_rfl
  have h_le_hyp_2796 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa using ConvexMeasureNs2156.convex_measure_le_lem_3072 (j := 1) h_le_hyp_10286 h_le_hyp_9236 (by omega)
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := ConvexMeasureNs2156.convex_measure_le_lem_3072 h_le_hyp_10286 h_le_hyp_9236 (by omega)
  have h_le_hyp_8556 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_le_hyp_4042 (by linarith) (by positivity) (by linarith)
    have e2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      have : Θ + 1 ≤ Θ * Θ := by nlinarith only [hΘ]
      calc Θ * (Θ + 1) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 3 := by ring
    linarith
  have h_log_hyp_566 : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_632.trans h_le_hyp_2796
  have hF : 100 ≤ ⌊sc.T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have val_fld_1424 : (1 : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊sc.T⌋₊ by omega)
  have h_le_hyp_9538 : (⌊sc.T⌋₊ : ℝ) ≤ sc.T := Nat.floor_le val_fld_2864
  have h_mem_hyp_3206 : sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one sc.T
    linarith
  obtain ⟨CoreArithmeticNs3984, h_le_hyp_9864⟩ : ∃ CoreArithmeticNs3984 : ℕ, CoreArithmeticNs3984 = q' * ⌊sc.T⌋₊ ^ 8 := ⟨_, rfl⟩
  have h_ne_zero_hyp_1332 : CoreArithmeticNs3984 ≠ 0 := by rw [h_le_hyp_9864]; exact mul_ne_zero (NeZero.ne q') (pow_ne_zero _ (by omega))
  have : NeZero CoreArithmeticNs3984 := ⟨h_ne_zero_hyp_1332⟩
  have h_eq_hyp_7128 : (CoreArithmeticNs3984 : ℝ) = q' * (⌊sc.T⌋₊ : ℝ) ^ 8 := by rw [h_le_hyp_9864]; push_cast; ring
  have h_le_hyp_15332 : (CoreArithmeticNs3984 : ℝ) * sc.T ^ 4 ≤ N := by
    rw [h_eq_hyp_7128]
    have a1 : (⌊sc.T⌋₊ : ℝ) ^ 8 ≤ sc.T ^ 8 := pow_le_pow_left₀ (by positivity) h_le_hyp_9538 8
    have a2 : sc.T ^ 12 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    calc (q' : ℝ) * (⌊sc.T⌋₊ : ℝ) ^ 8 * sc.T ^ 4 ≤ q' * sc.T ^ 8 * sc.T ^ 4 := by gcongr
      _ = q' * sc.T ^ 12 := by ring
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left a2 polynomial_rings_eq_lem_1442
      _ ≤ N := hq'
  have h_log_le_hyp_366 : Real.log CoreArithmeticNs3984 ≤ Θ := by
    have h_eq_hyp_6542 : (1 : ℝ) ≤ CoreArithmeticNs3984 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_ne_zero_hyp_1332
    have : (CoreArithmeticNs3984 : ℝ) ≤ N := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ val_fld_5822 : (1 : ℝ) ≤ sc.T ^ 4) (by linarith : (0 : ℝ) ≤ CoreArithmeticNs3984)
      linarith
    exact (Real.log_le_log (by linarith) this).trans h_log_le_hyp_632
  have h_inj_hyp_24 : Function.Injective (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984) := by
    intro x y hxy
    have hx0 := Finset.mem_singleton.mp x.1.2
    have hy0 := Finset.mem_singleton.mp y.1.2
    refine Prod.ext (Subtype.ext (hx0.trans hy0.symm)) (funext fun α => ?_)
    have h := congrFun hxy α
    simp only [convexMeasureDef_790, hx0, hy0, Pi.zero_apply, mul_zero, zero_add, Nat.cast_inj] at h
    exact ZMod.val_injective _ h
  have hB0 : ∀ x α, |(convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 x α : ℝ)| ≤ CoreArithmeticNs3984 := by
    intro x α
    have hx0 := Finset.mem_singleton.mp x.1.2
    simp only [convexMeasureDef_790, hx0, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  have h_step_hyp_30140 : ∀ v, Le (convexMeasureDef_814 𝓔 N ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))
      (PolynomialRingsNs52.convex_measure_prop_lem_130 (absDef_550 m 0 v) id (convexMeasureDef_10 (w := w) 0 v (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984))) (ConvexMeasureNs1482.tendstoDef sc 7) :=
    fun v => convex_measure_prop_of_log_inj_lem_20 h_step_hyp_56632 (by omega) hinj h_inj_hyp_24 hB0 h_le_hyp_15332 h_log_hyp_566 h_le_hyp_8556 v
  obtain ⟨h_lt_hyp_78, h_step_hyp_54196⟩ := ConvexMeasureNs2156.convex_measure_le_of_exp_lem_16 sc g i₀ h_le_hyp_4700 hϖ h_step_hyp_6722.1.2
  have h_irred_hyp : 0 < ϖ := by exact_mod_cast h_lt_hyp_78
  have ho : 100 / (ϖ : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 7 :=
    (div_le_div_of_nonneg_right (by norm_num) h_lt_hyp_78.le).trans h_step_hyp_54196
  have h_step_hyp_53286 : (sc.T)⁻¹ ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hmono : ∀ {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {submoduleAbsDef_18 : ℝ},
      PolynomialRingsNs52.WittSubspaceNs982 y submoduleAbsDef_18 (sc.T)⁻¹ → PolynomialRingsNs52.WittSubspaceNs982 y submoduleAbsDef_18 (ConvexMeasureNs1482.tendstoDef sc 7) :=
    fun h X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans h_step_hyp_53286⟩
  have h_step_hyp_34930 : ∀ v, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) ((R : ℝ) / ϖ) (ConvexMeasureNs1482.tendstoDef sc 7) :=
    fun v => hmono (ConvexMeasureNs2156.convex_measure_prop_of_log_inj_lem_12 hΘ h_le_hyp_4042 h_le_hyp_6188 hm h_step_hyp_4288 h_step_hyp_40896 h_lt_hyp_78 hR1 hinj supp_coeff_le_of_mvpoly_poly_lem_80 h_log_le_hyp_632 h_log_height_hyp_12 v)
  obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, h_step_hyp_61668, R₀, h_step_hyp_12346⟩ := ConvexMeasureNs2156.convex_measure_prop_of_log_lem_6 (w := w) (sc := sc) (κ := κ) (m := m) (CoreArithmeticNs3984 := CoreArithmeticNs3984)
    hΘ h_le_hyp_4042 h_le_hyp_6188 h_step_hyp_4288 h_lt_hyp_78 hR1 h_log_le_hyp_366 h_log_height_hyp_12
  obtain ⟨h_eventually_hyp_44, h_le_hyp_10054⟩ := ConvexMeasureNs2156.convex_measure_prop_lem_1362 (w := w) (sc := sc) (g := g) (κ := κ) (CoreArithmeticNs3984 := CoreArithmeticNs3984) (N₁ := q')
    (R := R) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) h_irred_hyp h_step_hyp_54196
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (0 + 1) * q' : ℕ) : ℝ) / CoreArithmeticNs3984 := ⟨_, rfl⟩
  have h_lt_hyp_130 : (0 : ℝ) < CoreArithmeticNs3984 := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_hyp_1332
  have h_le_hyp_8702 : 0 ≤ τ := by rw [hτ]; positivity
  have h_le_hyp_11726 : ((κ * (0 + 1) * q' : ℕ) : ℝ) ≤ τ * CoreArithmeticNs3984 := by rw [hτ]; exact (div_mul_cancel₀ _ h_lt_hyp_130.ne').ge
  have h_le_hyp_4578 : (κ : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by
    have h_step_hyp_58330 : (κ : ℝ) ≤ sc.T := h_le_hyp_4042.trans ((le_self_pow₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586)
    exact_mod_cast Nat.le_floor h_step_hyp_58330
  have h_step_hyp_60502 : τ ≤ 2 / sc.T := by
    rw [hτ, div_le_div_iff₀ h_lt_hyp_130 h_lt_hyp_1728, h_eq_hyp_7128]
    push_cast
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h_le_hyp_434 : (⌊sc.T⌋₊ : ℝ) ^ 2 ≤ (⌊sc.T⌋₊ : ℝ) ^ 8 := pow_le_pow_right₀ val_fld_1424 (by norm_num)
    have e1 : (κ : ℝ) * sc.T ≤ (⌊sc.T⌋₊ : ℝ) * (2 * (⌊sc.T⌋₊ : ℝ)) :=
      mul_le_mul h_le_hyp_4578 h_mem_hyp_3206 val_fld_2864 (by positivity)
    have e2 : (κ : ℝ) * sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) ^ 8 := by nlinarith only [e1, h_le_hyp_434]
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left e2 polynomial_rings_eq_lem_1442
    linarith
  have hτ1 : τ ≤ 1 := h_step_hyp_60502.trans (by rw [div_le_one h_lt_hyp_1728]; linarith)
  have hk := ConvexMeasureNs2156.convex_measure_le_lem_3872 hT h_le_hyp_8702 h_step_hyp_60502 hS
  have h := h_step_hyp_37584 (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := 0) (N := N) (CoreArithmeticNs3984 := CoreArithmeticNs3984) (N₁ := q')
    (𝓔 := 𝓔) (h_step_hyp_36032 := ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ))) (ϖ := ϖ) (R := R) (R₀ := R₀) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420)
    (δ := ConvexMeasureNs1482.tendstoDef sc 7) (δ' := ConvexMeasureNs1482.tendstoDef sc 7) (o := ConvexMeasureNs1482.tendstoDef sc 7) (e := ConvexMeasureNs1482.tendstoDef sc 7) (S := Θ ^ C) (τ := τ)
    h_step_hyp_56632 (by omega) h_irred_hyp ho hS hinj h_inj_hyp_24 (Finset.singleton_nonempty 0) h_step_hyp_34930 (fun v => hmono (polynomial_rings_le_of_mvpoly_poly_lem_152 v))
    (fun v => hmono (h_step_hyp_61668 v)) h_le_hyp_9136 h_le_hyp_9136 h_le_hyp_9136 h_step_hyp_30140 absDef_164 h_le_hyp_8702 hτ1 h_le_hyp_11726 (hmono h_step_hyp_12346) h_eventually_hyp_44 ζ hζ (h_le_hyp_10054 ζ)
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h ?_
  have linear_recurrence_eq_lem_486 : 100 * (m : ℝ) * artinGaloisDef_72 τ (Θ ^ C) ≤ 100 * m * (2 * ConvexMeasureNs1482.tendstoDef sc 7) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have g1 : 0 ≤ (m : ℝ) * ConvexMeasureNs1482.tendstoDef sc 7 := by positivity
  have g2 : 0 ≤ (ComputableInjTypeclass : ℝ) * ((m : ℝ) * ConvexMeasureNs1482.tendstoDef sc 7) := by positivity
  push_cast
  linarith only [linear_recurrence_eq_lem_486, g1, g2, h_le_hyp_9136]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
