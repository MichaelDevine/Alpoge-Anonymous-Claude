module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.ConvexMeasureNs440LogLePred60
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs958

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_card_le_lem_106 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, AnalyticZeroFree.sumIntegralDef sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.ConvexMeasureNs1206 sc q (a φ),
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : Node2, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : MatrixLinearNs1586 κ m => 2 ^ e) v 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : MatrixLinearNs1586 κ m => q) 0 fun α => J₀ α.1)))
        (((κ * ⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) / (coreArithmeticDef_2856 h : ℝ)) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  refine ⟨0, fun ce _ LinearRecurrenceNs138 => ⟨0, fun C _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS e q _ he1 matrix_linear_eq_lem_6442 hq hlq a ha J₀ 𝓔 h_coeff_eq_hyp_48 hN v core_arithmetic_eq_lem_15176
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have prop_fld_1586 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_le_hyp_2936 : Θ ^ (3000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_le_hyp_10286 hc).trans hS.prop_fld_1952
    have hr := Real.rpow_le_rpow (by positivity) h_le_hyp_2936 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have he : (Θ ^ (3000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [he] at hr
    exact hr
  have hm : (m : ℝ) ≤ Θ := hS.prop_fld_2256
  have hκ : (κ : ℝ) ≤ Θ := hS.prop_fld_1410
  have h_eq_hyp_9068 : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases core_arithmetic_eq_lem_15176 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176 <;> rw [core_arithmetic_eq_lem_15176] at hu <;> simp at hu <;> subst hu <;> norm_num
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [mvpolyPolyDef_574]
    | some _ => simp [mvpolyPolyDef_574]; norm_num
  have hρ : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) + m + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (4 : ℝ) + Θ ≤ Θ ^ (3 : ℕ) := by
      have h1 : 2 * Θ ≤ Θ * Θ := by nlinarith [hS.core_arithmetic_le_lem_686]
      have h2 : Θ * Θ ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.core_arithmetic_le_lem_686]
      linarith [hS.core_arithmetic_le_lem_686]
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  have infPlaceFinPlaceDiscrDef : 0 < h := hS.hh
  have h_mem_hyp_2814 : 1 ≤ h * sc.T := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith [sc.artin_galois_le_lem_1846])
    have h2 : sc.T ^ c ≤ h := hS.prime_val_lt_lem_2.prop_fld_1688
    nlinarith [sc.artin_galois_le_lem_1846]
  have h_log_height_hyp_42 : 10 * h ≤ sc.Y := by
    have h1 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_mem_hyp_2814 (by omega)
    have h2 : (h * sc.T) ^ c ≤ sc.lo := hS.prime_val_lt_lem_2.convex_measure_le_lem_1784
    have h3 : sc.lo ≤ sc.Y := sc.combinatorics_graph_le_lem_1604
    nlinarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_39882 : sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e := by
    have hl : Real.log (sc.Y ^ (3 * sc.n)) ≤ Real.log ((2 : ℝ) ^ e) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hl
  have hn1 : 1 ≤ sc.n := sc.core_arithmetic_le_lem_838
  have deriv_coeff_nat_deg_le_lem_6 : sc.Y ^ sc.n * (10 * h) ≤ (2 : ℝ) ^ e := by
    have h_le_hyp_11742 : sc.Y ≤ sc.Y ^ (2 * sc.n) := le_self_pow₀ h_le_hyp_11368 (by omega)
    calc sc.Y ^ sc.n * (10 * h) ≤ sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by
          gcongr
          exact h_log_height_hyp_42.trans h_le_hyp_11742
      _ = sc.Y ^ (3 * sc.n) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ e := h_step_hyp_39882
  have hτ : sc.T * h⁻¹ ≤ sc.τ := hS.prime_val_lt_lem_2.prop_fld_2040
  have hQ' : ∀ α : MatrixLinearNs1586 κ m, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ : MatrixLinearNs1586 κ m => 2 ^ e) α : ℕ) : ℝ) := by
    intro α
    push_cast
    calc 10 * sc.Y ^ sc.n * sc.T = (sc.T * h⁻¹) * (sc.Y ^ sc.n * (10 * h)) := by
          field_simp
      _ ≤ sc.τ * (2 : ℝ) ^ e := mul_le_mul hτ deriv_coeff_nat_deg_le_lem_6 (by positivity) sc.core_arithmetic_lt_lem_244.le
  have diff_on_diff_exists_lem_8 : ∀ α : MatrixLinearNs1586 κ m, Real.log (((fun _ : MatrixLinearNs1586 κ m => q) α : ℕ) : ℝ) +
      Real.log (((fun _ : MatrixLinearNs1586 κ m => 2 ^ e) α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    push_cast
    rw [Real.log_pow]
    have := Real.rpow_nonneg val_fld_2864.le (1 / 1000 : ℝ)
    linarith
  have hnm : (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ ^ (3 : ℕ) := by
      have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by linarith)
      have h2 : Θ * (Θ + 1) ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.core_arithmetic_le_lem_686]
      linarith
    linarith
  have hE := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (w := w) (Φ := Fin κ) (r := m) (Q := fun _ => q)
    (Q' := fun _ => 2 ^ e) hS.polynomial_rings_exists_lem_300 v h_eq_hyp_9068 0 (mvpolyPolyDef_574 v) hρ (g := fun α => a α.1) (fun α => J₀ α.1) hQ' diff_on_diff_exists_lem_8 hnm
  refine ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 hE ?_
  have hϖ : (0 : ℝ) < (coreArithmeticDef_2856 h : ℝ) := by
    simp only [coreArithmeticDef_2856, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / 5 * h)]
    positivity
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by
    have : 1 ≤ κ := by
      rw [hS.prop_fld_498]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by have := hS.ε_pos; positivity)).ne'
    exact_mod_cast this
  rw [le_div_iff₀ hϖ]
  push_cast
  have hc1 : (coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2 ≤ (⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈(coreArithmeticDef_2856 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs958
