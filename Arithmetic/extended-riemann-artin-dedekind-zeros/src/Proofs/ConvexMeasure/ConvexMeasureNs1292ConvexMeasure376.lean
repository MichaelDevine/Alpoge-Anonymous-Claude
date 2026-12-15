module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.BelowConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1292

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

theorem convex_measure_prop_lem_376 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {r r' o o' : ℝ}
    (h : PolynomialRingsNs52.WittSubspaceNs982 y r o) (hr : r ≤ r') (ho : o ≤ o') : PolynomialRingsNs52.WittSubspaceNs982 y r' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, ConvexMeasureExactNs.mono hu hr, hd.trans ho⟩

theorem card_prop_lem_38 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {F : ∀ α, ConvexMeasureNs1988 w (Γ α)} {r o : ℝ} (h : ∀ α, PolynomialRingsNs52.WittSubspaceNs982 (F α) r o) :
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_34 F) (Fintype.card σ * r) (Fintype.card σ * o) := by
  intro X hX
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun ω => X ω α := fun α => ((convex_measure_iff_lem_316 (E := fun α ω => X ω α)).mp hX).1 α
  have hl : ∀ x ∈ ((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α),
      ∃ u : w.A.M.F, ConvexMeasureExactNs u r ∧ dist u x ≤ o := by
    intro x hx
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    exact h α _ (h_step_hyp_7040 α)
  obtain ⟨u, hu, hd⟩ := ArtinDedekindLSeries.Below.convex_measure_le_lem_3474 _ hl
  have hlen : (((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α).length : ℝ) =
      Fintype.card σ := by
    simp
  rw [hlen] at hu hd
  exact ⟨u, hu, hd⟩

theorem convex_measure_prop_lem_1404 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {r r' o o' : ℝ}
    (ρ : ℝ≥0) (hy : PolynomialRingsNs52.WittSubspaceNs982 y r o) (hp : PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Γ) 1) r' o') :
    PolynomialRingsNs52.WittSubspaceNs982 (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ id y) (r + ρ * r') (o + ρ * o') := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := hy X hX
  obtain ⟨u', hu', hd'⟩ := hp X hX
  refine ⟨u ⊞₂ ρ • u', hu.box (hu'.smul ρ), ?_⟩
  have h_eq_hyp_8226 : dist u' (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)) ≤ o' := by
    have : (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := Γ) 1).Y X = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := one_smul _ _
    rw [this] at hd'
    exact hd'
  have h1 : dist (ρ • u') (ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)) ≤ ρ * o' := by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    exact mul_le_mul_of_nonneg_left h_eq_hyp_8226 ρ.2
  exact (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add hd h1)

theorem convex_measure_prop_of_log_inj_lem_26 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) {IsMatrixLinearNePred4 : ℝ} (h1 : 1 ≤ IsMatrixLinearNePred4)
    (hR : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (h_lt_hyp_2044 : κ * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ σ ^ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := MatrixLinearNs2330 𝓔 N) 1) (20 * σ * (1 + Real.log (σ / δ))) δ := by
  intro X hX
  obtain ⟨y, hy, h_step_hyp_37684, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 (Z := X) hX.1 hσ hδ hδ₁
    ((ConvexMeasureNs840.log_le_of_inj_abs_lem hinj h1 hR X hX).trans h_lt_hyp_2044)
  refine ⟨y, hy.range, ?_⟩
  have : (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := MatrixLinearNs2330 𝓔 N) 1).Y X = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X := one_smul _ _
  rw [this]
  exact h_step_hyp_37684


set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_log_inj_lem_32 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {c C : ℕ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    {ε Θ : ℝ} {m κ N : ℕ} [NeZero N] (hε : 0 < ε) (prop_fld_734 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hm : 1 ≤ m) (h_le_hyp_6188 : (m : ℝ) ≤ Θ) (h_le_hyp_4042 : (κ : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ) (h_step_hyp_40896 : (C : ℝ) ≤ Θ)
    (h_le_hyp_1692 : Θ ^ c ≤ sc.T)
    (hN : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N) (h_log_le_hyp_632 : Real.log N ≤ Θ)
    {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
    (log_height_finrank_log_le_lem_8 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    {ϖ : ℝ≥0} (hϖ : 0 < (ϖ : ℝ)) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) :
    (∀ v : Node2, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) (R / ϖ)
        (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    (∀ (v : Node2) (ρ' : ℕ), (ρ' : ℝ) ≤ 4 * Θ →
        PolynomialRingsNs52.WittSubspaceNs982 (PolynomialRingsNs52.convex_measure_prop_lem_130 (ρ' : ℝ≥0) id (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)))) (R / ϖ)
          (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := MatrixLinearNs2330 𝓔 N) 1) (R / ϖ) (8 * Θ * (sc.T ^ 10)⁻¹) := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5610 : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have h_le_hyp_2576 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_le_hyp_2326 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_hyp_2576
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_card_le_hyp_188 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_hyp_2326 hm1
  have h_lt_hyp_398 : (1 : ℝ) ≤ (C : ℝ) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have h_le_hyp_10528 : sc.T ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_lt_hyp_398) (one_le_pow₀ h_card_le_hyp_188)
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have h4 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  have val_fld_4070 : (0 : ℝ) < N := by linarith
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := (Real.log_le_log val_fld_2864 h_le_hyp_10528).trans h_log_le_hyp_632
  have h_step_hyp_17040 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_le_hyp_6660
  have h_log_le_hyp_672 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_hyp_10286
  obtain ⟨IsMatrixLinearNePred4, h_abs_hyp_42⟩ : ∃ r : ℝ, r = N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := ⟨_, rfl⟩
  rw [← h_abs_hyp_42] at log_height_finrank_log_le_lem_8
  have prop_fld_2190 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ val_fld_5610
  have h_le_hyp_5472 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ h_card_le_hyp_188
  have h_le_hyp_10650 : 1 ≤ IsMatrixLinearNePred4 := by
    have : (1 : ℝ) ≤ N := by linarith
    rw [h_abs_hyp_42]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this prop_fld_2190) h_le_hyp_5472
  have h_log_hyp_262 : Real.log (3 * IsMatrixLinearNePred4) ≤ 2 + Θ + 3 * Θ * Real.log Θ := by
    have e1 : Real.log (3 * IsMatrixLinearNePred4) = Real.log 3 + Real.log N + m * Real.log C + C * Real.log ((κ : ℝ) * m) := by
      rw [h_abs_hyp_42, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have e2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have matrix_linear_eq_lem_9940 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
      mul_le_mul h_le_hyp_6188 (Real.log_le_log (by linarith) h_step_hyp_40896) (Real.log_nonneg val_fld_5610) h_le_hyp_6660.le
    have matrix_linear_eq_lem_662 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) := by
      have : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rw [← Real.log_rpow h_le_hyp_6660, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Real.log_le_log (by linarith) (by nlinarith)
      exact mul_le_mul h_step_hyp_40896 this (Real.log_nonneg h_card_le_hyp_188) h_le_hyp_6660.le
    rw [e1]; nlinarith
  obtain ⟨σ, h_step_hyp_62168⟩ : ∃ s : ℝ, s = 2 * Θ ^ 2 := ⟨_, rfl⟩
  have h_le_hyp_11494 : 0 < σ := by rw [h_step_hyp_62168]; positivity
  have hσ : 1 ≤ σ := by rw [h_step_hyp_62168]; nlinarith
  have h_lt_hyp_2044 : (κ : ℝ) * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ σ ^ 2 := by
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (3 * IsMatrixLinearNePred4) := Real.log_nonneg (by linarith)
    have linear_recurrence_eq_lem_486 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_le_hyp_4042 (by linarith) (by positivity) (by positivity)
    have linear_recurrence_eq_lem_500 : Real.log (3 * IsMatrixLinearNePred4) ≤ 3 * Θ ^ 2 := by
      have witt_subspace_eq_lem_336 : 3 * Θ * Real.log Θ ≤ 3 * Θ * (Θ - 1) := mul_le_mul_of_nonneg_left h_step_hyp_17040 (by positivity)
      have core_arithmetic_exists_lem_182 : 3 * Θ * (Θ - 1) = 3 * Θ ^ 2 - 3 * Θ := by ring
      linarith
    have linear_recurrence_eq_lem_320 : (κ : ℝ) * (m + 1) * Real.log (3 * IsMatrixLinearNePred4) ≤ Θ * (Θ + 1) * (3 * Θ ^ 2) :=
      mul_le_mul linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 h_ne_zero_hyp_608 (by positivity)
    have linear_recurrence_eq_lem_844 : Θ * (Θ + 1) * (3 * Θ ^ 2) ≤ σ ^ 2 := by
      have witt_subspace_eq_lem_336 : 3 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have core_arithmetic_exists_lem_182 : Θ * (Θ + 1) * (3 * Θ ^ 2) = 3 * Θ ^ 4 + 3 * Θ ^ 3 := by ring
      have matrix_linear_ne_zero_lem_334 : σ ^ 2 = 4 * Θ ^ 4 := by rw [h_step_hyp_62168]; ring
      have core_arithmetic_exists_lem_1208 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
      linarith
    linarith
  obtain ⟨δ, h_step_hyp_59250⟩ : ∃ d : ℝ, d = (sc.T ^ 10)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_hyp_59250]; positivity
  have hδ₁ : δ ≤ 1 := by rw [h_step_hyp_59250]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hL : Real.log (σ / δ) ≤ 12 * Θ := by
    have : Real.log (σ / δ) = Real.log σ + 10 * Real.log sc.T := by
      rw [Real.log_div h_le_hyp_11494.ne' hδ.ne', h_step_hyp_59250, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this]
    have hs : Real.log σ ≤ 2 * Θ := by
      rw [h_step_hyp_62168, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; nlinarith
    linarith only [hs, h_log_height_hyp_12]
  have h_le_hyp_4022 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hA : 20 * σ * (1 + Real.log (σ / δ)) ≤ 520 * Θ ^ 3 := by
    have : 1 + Real.log (σ / δ) ≤ 13 * Θ := by linarith
    calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (13 * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 520 * Θ ^ 3 := by rw [h_step_hyp_62168]; ring
  have h_ne_zero_hyp_1368 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := mul_nonneg (by linarith) (by linarith)
  have h_le_hyp_1496 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    linarith
  have h_eq_hyp_6070 : 4160 * Θ ^ 4 ≤ Θ ^ 8 := by
    have h4 : (4160 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 4]
    have : Θ ^ 8 = Θ ^ 4 * Θ ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h_le_hyp_8026 : 0 ≤ δ := hδ.le
  have h_eq_hyp_4292 : ∀ v : Node2, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)))
      (2080 * Θ ^ 4) (4 * Θ * δ) := by
    intro v
    have h := ArtinDedekindLSeries.Below.convex_measure_prop_of_log_inj_lem_6 (w := w) hinj h_le_hyp_10650 log_height_finrank_log_le_lem_8 v (mvpolyPolyDef_574 v) hσ h_lt_hyp_2044 hδ hδ₁
    have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
    have h_le_hyp_15326 : (0 : ℝ) ≤ ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) := (mvpolyPolyDef_574 v).2
    refine convex_measure_prop_lem_376 h ?_ ?_
    · have linear_recurrence_eq_lem_500 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (520 * Θ ^ 3) :=
        mul_le_mul h_le_hyp_6188 hA h_ne_zero_hyp_1368 h_le_hyp_6660.le
      have linear_recurrence_eq_lem_320 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (520 * Θ ^ 3)) :=
        mul_le_mul h_step_hyp_22396 linear_recurrence_eq_lem_500 (by positivity) (by norm_num)
      nlinarith
    · have linear_recurrence_eq_lem_486 : (m : ℝ) * δ ≤ Θ * δ := mul_le_mul_of_nonneg_right h_le_hyp_6188 h_le_hyp_8026
      have : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) * (m * δ) ≤ 4 * (Θ * δ) := mul_le_mul h_step_hyp_22396 linear_recurrence_eq_lem_486 (by positivity) (by norm_num)
      linarith
  have h_step_hyp_12346 : PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := MatrixLinearNs2330 𝓔 N) 1) (520 * Θ ^ 3) δ :=
    convex_measure_prop_lem_376 (convex_measure_prop_of_log_inj_lem_26 (w := w) hinj h_le_hyp_10650 log_height_finrank_log_le_lem_8 hσ h_lt_hyp_2044 hδ hδ₁) hA le_rfl
  have h_le_hyp_1026 : δ ≤ 8 * Θ * δ := by nlinarith
  rw [← h_step_hyp_59250]
  have h_le_hyp_7448 : 0 < Θ ^ 4 := pow_pos h_le_hyp_6660 4
  refine ⟨fun v => convex_measure_prop_lem_376 (h_eq_hyp_4292 v) (by linarith) (by nlinarith), fun v ρ' h_le_hyp_10960 => ?_,
    convex_measure_prop_lem_376 h_step_hyp_12346 (by nlinarith [pow_pos h_le_hyp_6660 3]) h_le_hyp_1026⟩
  have h := convex_measure_prop_lem_1404 (ρ' : ℝ≥0) (h_eq_hyp_4292 v) h_step_hyp_12346
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ' := by positivity
  refine convex_measure_prop_lem_376 h ?_ ?_
  · have : ((ρ' : ℝ≥0) : ℝ) * (520 * Θ ^ 3) ≤ 4 * Θ * (520 * Θ ^ 3) := by
      push_cast; exact mul_le_mul_of_nonneg_right h_le_hyp_10960 (by positivity)
    nlinarith
  · have : ((ρ' : ℝ≥0) : ℝ) * δ ≤ 4 * Θ * δ := by
      push_cast; exact mul_le_mul_of_nonneg_right h_le_hyp_10960 h_le_hyp_8026
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs1292
