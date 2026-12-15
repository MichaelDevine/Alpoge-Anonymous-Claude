module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CoreArithmetic.CoreArithmeticNs2072CoreArithmeticEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLe


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3944

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.ConvexMeasureNs188

open Classical

private theorem core_arithmetic_prop_lem_3728 {w : CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {R R' o o' e : ℝ}
    (h : WittSubspaceNs982 y R o) (hn : MatrixLinearExpansionNs y' y e) (he : e ≤ 0) (hR : R ≤ R') (ho : o ≤ o') : WittSubspaceNs982 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hu
    refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt hR ha)⟩
    rw [← h1]
    exact u.anti (by linarith)
  · have h3 := hn X hX
    linarith [dist_triangle u (y.Y X) (y'.Y X), dist_comm (y.Y X) (y'.Y X)]

private theorem combinatorics_graph_le_lem_2124 {y T : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y) (hT : y ^ k ≤ T) :
    y ≤ T ^ ((1 : ℝ) / k) := by
  calc y = (y ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hk).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hy k) hT (by positivity)
    _ = T ^ ((1 : ℝ) / k) := by rw [one_div]

theorem card_le_lem_958 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ,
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
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J a).toArtinGaloisNs814.toConvexMeasureNs1988))))
        (((Fintype.card σ₀ * R' : ℕ) : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨2000 + 243 * (⌈|A|⌉₊ + 2), fun c hc => ?_⟩⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ hs hst hr1 hrm hmn h_lin_indep_not_hyp h_lt_hyp_1032 h_le_hyp_6070 h_step_hyp_62604 h_log_hyp_70 hq'
    h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644 mvpoly_poly_supp_mem_lem_114 S Q₀ Q₁ _ _ h_ne_zero_hyp_604 h_step_hyp_9322 h_step_hyp_50340 h_log_hyp_74 h_log_le_hyp_1198 diff_on_diff_exists_lem_8 J R'
    h_le_hyp_4870 h_le_hyp_972 v core_arithmetic_eq_lem_15176
  haveI := coeff_ne_zero_of_val_lem
  have hc1 : 2000 ≤ c := le_trans (Nat.le_add_right 2000 _) hc
  have norm_le_lem_26 : (⌈|A|⌉₊ + 2) * 243 ≤ c := by
    rw [mul_comm]
    exact le_trans (Nat.le_add_left _ _) hc
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) hc1)
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hst.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_8952 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hst.pow_le
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T := by
      rw [← pow_mul, show 2 * 1000 = 2000 by norm_num]
      exact h_step_hyp_8952 2000 hc1
    have h2 := combinatorics_graph_le_lem_2124 (k := 1000) (by norm_num) (pow_nonneg h_le_hyp_6660 2) h1
    rwa [show ((1000 : ℕ) : ℝ) = 1000 by norm_num] at h2
  have h_le_hyp_5096 : Θ + 4 ≤ Θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_le_hyp_4388 h_le_hyp_6660
    rw [sq]
    linarith
  have hσ1 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos
  have hMr : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h2 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    exact le_mul_of_one_le_left h2 h1
  have h_card_le_hyp_364 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hst.names
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> norm_num [mvpolyPolyDef_574]
  have hρ : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    push_cast
    linarith
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    rintro u rfl
    rcases core_arithmetic_eq_lem_15176 with h | h | h
    · cases h
      norm_num
    · cases h
      norm_num
    · cases h
  have hY : (1 : ℝ) ≤ sc.Y := by
    have := (AnalyticZeroFree.CoreArithmeticNs326.core_arithmetic_le_lem_1380 sc).2
    linarith
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by
    have h1 : sc.T ^ c ≤ h := hs.prop_fld_1688
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
    linarith
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_mem_hyp_2814 : h ≤ (h * sc.T) ^ c := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le val_fld_5822
    have h2 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
    exact h1.trans (le_self_pow₀ h2 hc0)
  have h_eq_hyp_802 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ := by
    have hτ : sc.T * h⁻¹ ≤ sc.τ := hs.prop_fld_2040
    have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T ^ 10 := by
      have := le_self_pow₀ val_fld_5822 (by norm_num : (10 : ℕ) ≠ 0)
      linarith
    have h_step_hyp_32994 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hY (Nat.le_mul_of_pos_left _ (by norm_num))
    have h_step_hyp_39882 : (0 : ℝ) ≤ sc.Y ^ (3 * sc.n) := pow_nonneg h_mem_hyp_2608 _
    have h_step_hyp_53630 : sc.Y ^ (3 * sc.n) * h ≤ q' := le_trans (mul_le_mul_of_nonneg_left h_mem_hyp_2814 h_step_hyp_39882) hq'
    have h_step_hyp_16638 : sc.Y ^ (3 * sc.n) * h * sc.T ^ 10 ≤ Q₀ :=
      le_trans (mul_le_mul_of_nonneg_right h_step_hyp_53630 (pow_nonneg val_fld_2864.le 10)) h_ne_zero_hyp_604
    have h1 : 10 * sc.Y ^ sc.n ≤ sc.T ^ 10 * sc.Y ^ (3 * sc.n) :=
      mul_le_mul h_ne_zero_hyp_2010 h_step_hyp_32994 (pow_nonneg h_mem_hyp_2608 _) (pow_nonneg val_fld_2864.le 10)
    have h_le_hyp_8702 : 0 ≤ sc.T * h⁻¹ := mul_nonneg val_fld_2864.le (inv_nonneg.mpr infPlaceFinPlaceDiscrDef.le)
    calc 10 * sc.Y ^ sc.n * sc.T ≤ (sc.T ^ 10 * sc.Y ^ (3 * sc.n)) * sc.T := mul_le_mul_of_nonneg_right h1 val_fld_2864.le
      _ = sc.T * (sc.Y ^ (3 * sc.n) * sc.T ^ 10) := by ring
      _ = (sc.T * h⁻¹) * (sc.Y ^ (3 * sc.n) * h * sc.T ^ 10) := by
        field_simp
      _ ≤ sc.τ * Q₀ := mul_le_mul hτ h_step_hyp_16638 (by positivity) (by linarith [sc.core_arithmetic_lt_lem_244])
  have hE := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (Q := fun _ : σ₀ × Fin (r + 1) => Q₁)
    (Q' := fun _ : σ₀ × Fin (r + 1) => Q₀) mvpoly_poly_supp_mem_lem_114 v hv' 0 (mvpolyPolyDef_574 v) hρ (fun α => J α.1) (fun _ => h_eq_hyp_802)
    (fun _ => diff_on_diff_exists_lem_8) hnm
  have hN := (CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
    (CoreArithmeticNs2072.core_arithmetic_eq_lem_12242 w r J)).smul (mvpolyPolyDef_574 v)
  refine core_arithmetic_prop_lem_3728 hE hN (by simp) ?_ ?_
  ·
    have h_lt_hyp_2080 : 0 < 2 / 5 * h := by linarith
    rw [Real.coe_toNNReal _ h_lt_hyp_2080.le, le_div_iff₀ h_lt_hyp_2080]
    push_cast
    have hσ : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h_step_hyp_32862 : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
    have h1 := le_mul_of_one_le_left h_step_hyp_32862 hσ
    have h2 : sc.G ^ 2 * (2 / 5 * h) = 2 / 5 * h * sc.G ^ 2 := mul_comm _ _
    linarith
  ·
    have h_abs_le_hyp_98 : (Θ ^ (⌈|A|⌉₊ + 2)) ^ 243 ≤ sc.T := by
      rw [← pow_mul]
      exact h_step_hyp_8952 _ norm_le_lem_26
    have h_le_hyp_1720 := combinatorics_graph_le_lem_2124 (k := 243) (by norm_num) (pow_nonneg h_le_hyp_6660 _) h_abs_le_hyp_98
    have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 5 = (sc.T ^ ((1 : ℝ) / ((243 : ℕ) : ℝ)))⁻¹ := by
      unfold ConvexMeasureNs1482.tendstoDef
      rw [Real.rpow_neg val_fld_2864.le]
      norm_num
    have h_le_hyp_7992 : 0 < Θ ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hA : Θ ^ A * 200 ≤ Θ ^ (⌈|A|⌉₊ + 2) := by
      have h1 : Θ ^ A ≤ Θ ^ (⌈|A|⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 ((le_abs_self A).trans (Nat.le_ceil _))
      have h2 : (200 : ℝ) ≤ Θ ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right h_le_hyp_4388 h_le_hyp_6660
        rw [sq]
        linarith
      rw [pow_add]
      exact mul_le_mul h1 h2 (by norm_num) (pow_nonneg h_le_hyp_6660 _)
    have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have core_arithmetic_exists_lem_758 : 0 < Θ ^ (⌈|A|⌉₊ + 2) := pow_pos (by linarith) _
    rw [h_sum_hyp_8, Real.rpow_neg h_le_hyp_6660]
    have hfin : (Θ ^ A * 200)⁻¹ ≤ (Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200 := by
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr h_le_hyp_7992.le) hM1) (by norm_num)
    exact ((inv_anti₀ core_arithmetic_exists_lem_758 h_le_hyp_1720).trans (inv_anti₀ (mul_pos h_le_hyp_7992 (by norm_num)) hA)).trans hfin

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3944
