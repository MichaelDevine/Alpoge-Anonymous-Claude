module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3838CoreArithmeticEventually


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3944

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.ConvexMeasureNs188

open Classical

theorem sqrt_le_lem_140 {C₀ A Θ t x o : ℝ} {r M c N : ℕ} (hC₀ : 1 ≤ C₀) (hΘ : 100 ≤ Θ) (h_eq_hyp_7168 : Θ ^ c ≤ t)
    (hxc : x ^ c ≤ t) (hr : (r : ℝ) ≤ x + 1) (h_le_hyp_1724 : 0 ≤ o) (ho : o ≤ t ^ (-(6 / 10 : ℝ)))
    (hM : 1 ≤ (M : ℝ)) (h_step_hyp_10134 : 40 ≤ c) (h_step_hyp_61688 : 20 * A ≤ c) (hN : 200 * (4 * C₀ + 1) ≤ N) (h_le_hyp_2026 : 40 * N ≤ c) :
    C₀ * r ^ 2 * o + t ^ (-(9 / 10 : ℝ)) ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
  have hc0 : 0 < c := by omega
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := le_trans (one_le_pow₀ h_le_hyp_10286) h_eq_hyp_7168
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  set b : ℝ := t ^ ((1 : ℝ) / 40) with hb
  have abelian_heights_eq_lem_1782 : ∀ k : ℕ, b ^ k = t ^ ((k : ℝ) / 40) := by
    intro k
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul matrix_linear_exists_lem_1318]
    congr 1
    ring
  have hb1 : 1 ≤ b := Real.one_le_rpow core_arithmetic_eq_lem_1284 (by norm_num)
  have polynomial_rings_eq_lem_496 : 0 < b := by linarith
  have val_prod_le_lem_4 : t = b ^ 40 := by rw [abelian_heights_eq_lem_1782]; norm_num
  have h_le_hyp_5800 : 200 * (4 * C₀ + 1) ≤ b := by
    have h1 : ((100 : ℝ) ^ N) ^ 40 ≤ b ^ 40 := by
      rw [← val_prod_le_lem_4, ← pow_mul]
      calc (100 : ℝ) ^ (N * 40) ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
        _ ≤ t := h_eq_hyp_7168
    have h2 : (100 : ℝ) ^ N ≤ b := le_of_pow_le_pow_left₀ (by norm_num) polynomial_rings_eq_lem_496.le h1
    have h3 : (1 : ℝ) + N * 99 ≤ (1 + 99) ^ N := one_add_mul_le_pow (by norm_num) N
    norm_num at h3
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hxb : x ≤ b := by
    by_contra hlt
    push_neg at hlt
    have h1 : b ^ c < x ^ c := pow_lt_pow_left₀ hlt polynomial_rings_eq_lem_496.le (by omega)
    have h2 : b ^ 40 ≤ b ^ c := pow_le_pow_right₀ hb1 h_step_hyp_10134
    linarith
  have norm_le_lem_480 : (r : ℝ) ^ 2 ≤ 4 * b ^ 2 := by
    have h1 : (r : ℝ) ≤ 2 * b := by linarith
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have ho' : o ≤ (b ^ 24)⁻¹ := by
    rw [abelian_heights_eq_lem_1782, ← Real.rpow_neg matrix_linear_exists_lem_1318]
    convert ho using 2
    norm_num
  have h_step_hyp_63332 : t ^ (-(9 / 10 : ℝ)) = (b ^ 36)⁻¹ := by
    rw [abelian_heights_eq_lem_1782, ← Real.rpow_neg matrix_linear_exists_lem_1318]
    norm_num
  have h_le_hyp_7992 : (b ^ 2)⁻¹ ≤ Θ ^ (-A) := by
    rcases le_or_gt A 0 with hA | hA
    · have h1 : 1 ≤ Θ ^ (-A) := Real.one_le_rpow h_le_hyp_10286 (by linarith)
      have h2 : (b ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
      linarith
    · rw [Real.rpow_neg (by linarith)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      calc Θ ^ A = (Θ ^ c) ^ (A / c) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            field_simp
        _ ≤ t ^ (A / c) := Real.rpow_le_rpow (by positivity) h_eq_hyp_7168 (by positivity)
        _ ≤ t ^ (((2 : ℕ) : ℝ) / 40) := by
            apply Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_1284
            rw [div_le_iff₀ hcpos]
            push_cast
            linarith
        _ = b ^ 2 := (abelian_heights_eq_lem_1782 2).symm
  have h_step_hyp_40234 : 1 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_one] at h1
  set u : ℝ := b⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 polynomial_rings_eq_lem_496
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hbu : b * u = 1 := mul_inv_cancel₀ polynomial_rings_eq_lem_496.ne'
  have h_step_hyp_31588 : (4 * C₀ + 1) * u ≤ 1 / 200 := by
    have h1 : 200 * (4 * C₀ + 1) * u ≤ b * u := mul_le_mul_of_nonneg_right h_le_hyp_5800 hu0.le
    rw [hbu] at h1
    linarith
  have h_le_hyp_7296 : (b ^ 24)⁻¹ = u ^ 24 := by rw [hu, inv_pow]
  have h_step_hyp_16614 : (b ^ 36)⁻¹ = u ^ 36 := by rw [hu, inv_pow]
  have e2 : (b ^ 2)⁻¹ = u ^ 2 := by rw [hu, inv_pow]
  have h_step_hyp_51572 : b ^ 2 * u ^ 24 = u ^ 22 := by
    have h1 : b ^ 2 * u ^ 24 = (b * u) ^ 2 * u ^ 22 := by ring
    rw [h1, hbu]
    ring
  have h_step_hyp_13280 : u ^ 22 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_eq_hyp_8478 : u ^ 36 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_step_hyp_40238 : 0 ≤ C₀ := by linarith
  have h_le_hyp_5374 : o ≤ u ^ 24 := h_le_hyp_7296 ▸ ho'
  have L1 : C₀ * r ^ 2 * o ≤ 4 * C₀ * u ^ 22 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left norm_le_lem_480 h_step_hyp_40238) h_le_hyp_5374 h_le_hyp_1724 (by positivity)
    calc C₀ * r ^ 2 * o ≤ C₀ * (4 * b ^ 2) * u ^ 24 := h1
      _ = 4 * C₀ * (b ^ 2 * u ^ 24) := by ring
      _ = 4 * C₀ * u ^ 22 := by rw [h_step_hyp_51572]
  have ArtinGaloisNs1956 : u ^ 2 / 200 ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
    have h_le_hyp_6660 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    have h1 : u ^ 2 ≤ Θ ^ (-A) * Real.sqrt M := by
      rw [← e2]
      calc (b ^ 2)⁻¹ ≤ Θ ^ (-A) := h_le_hyp_7992
        _ = Θ ^ (-A) * 1 := (mul_one _).symm
        _ ≤ Θ ^ (-A) * Real.sqrt M := mul_le_mul_of_nonneg_left h_step_hyp_40234 h_le_hyp_6660
    linarith
  rw [h_step_hyp_63332, h_step_hyp_16614]
  have h3 : 4 * C₀ * u ^ 22 ≤ 4 * C₀ * u ^ 3 := mul_le_mul_of_nonneg_left h_step_hyp_13280 (by linarith)
  have h4 : (4 * C₀ + 1) * u ^ 3 = u ^ 2 * ((4 * C₀ + 1) * u) := by ring
  have h5 : u ^ 2 * ((4 * C₀ + 1) * u) ≤ u ^ 2 * (1 / 200) := mul_le_mul_of_nonneg_left h_step_hyp_31588 (by positivity)
  nlinarith

theorem card_le_lem_1006 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.ConvexMeasureNs1206 sc Q₁ ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).convex_measure_eq_lem_2594 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : Node2, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y)))
        ((CoreArithmeticNs286 : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨C₀, h_le_hyp_11528, hC₀⟩ := ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3838.log_card_le_lem_106
  refine ⟨C₀, fun C hC A => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC₀ C hC ce
  refine ⟨max (max c₁ 40) (max ⌈20 * A⌉₊ (40 * ⌈200 * (4 * C₀ + 1)⌉₊)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ hS hSt hr1 hrm hmn hD h_lt_hyp_1032 h_le_hyp_6070 hq' hlq hY h_le_hyp_12520 h_mem_hyp_2632
    hε0 prop_fld_734 hD0 h_eq_hyp_6942 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 ho hδ val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_56632 S Q₀ Q₁ _ _ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 J R' h_le_hyp_4870 h_le_hyp_972 v core_arithmetic_eq_lem_15176
  have val_fld_2864 : 0 ≤ sc.T := le_trans (by positivity) h_step_hyp_56632.1
  have hU : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h7 := Real.rpow_nonneg val_fld_2864 (1 / 1000 : ℝ)
    linarith
  have core_arithmetic_prop_lem_2620 := hc₁ c (by omega) Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ hS hSt hr1 hrm hmn hD hq' hlq h_le_hyp_12520 h_mem_hyp_2632
    hD0 h_eq_hyp_6942 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 ho hδ hU S v
  have hh : 0 ≤ 2 / 5 * h := by
    have h7 : 0 ≤ sc.T ^ c := by positivity
    have h_dvd_hyp_98 := hS.prop_fld_1688
    linarith
  rw [Real.coe_toNNReal _ hh]
  have hx1 : 1 < ⌈x⌉₊ := by
    have h7 := hSt.prop_fld_2204
    have h_dvd_hyp_98 := hS.inj_le_lem_42
    omega
  have hx : (1 : ℝ) < x := by exact_mod_cast Nat.lt_ceil.1 hx1
  have hr : (r : ℝ) ≤ x + 1 := by
    have h7 : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have h_dvd_hyp_98 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.inj_le_lem_42
    have h_eq_hyp_32 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hM : 1 ≤ (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) := by
    haveI := coeff_ne_zero_of_val_lem
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (σ₀ × Fin (r + 1)))
  have h_step_hyp_61688 : 20 * A ≤ c := by
    have h7 := Nat.le_ceil (20 * A)
    have h_dvd_hyp_98 : (⌈20 * A⌉₊ : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈20 * A⌉₊ ≤ c)
    linarith
  have h_sum_hyp_8 := sqrt_le_lem_140 (C₀ := C₀) (A := A) (N := ⌈200 * (4 * C₀ + 1)⌉₊) h_le_hyp_11528 hSt.ge hSt.pow_le hS.artin_galois_le_lem_1846 hr
    h_le_hyp_1724 ho hM (by omega) h_step_hyp_61688 (Nat.le_ceil _) (by omega)
  exact fun X hX => (core_arithmetic_prop_lem_2620 X hX).imp fun _ hu => ⟨hu.1, hu.2.trans h_sum_hyp_8⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3944
