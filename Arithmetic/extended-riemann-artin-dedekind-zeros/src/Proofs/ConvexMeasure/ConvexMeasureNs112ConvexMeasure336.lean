module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.ConvexMeasureNs1308SumsConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs112

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem convex_measure_prop_lem_336 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {u : w.A.M.F} {R : ℝ} (hu : ConvexMeasureExactNs u R) (t : ℝ≥0) :
    ConvexMeasureExactNs (t • u) (t * R) := by
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, NNReal.coe_zero, zero_mul]
    exact ConvexMeasureNs1308.convex_measure_le_lem_2760
  · have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := lt_of_le_of_ne t.2 (by exact_mod_cast ht.symm)
    obtain ⟨h1, h2⟩ := hu
    refine ⟨?_, fun a ha => ?_⟩
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht, neg_div, mul_div_cancel_left₀ _ matrix_linear_exists_lem_1318.ne']
      exact h1
    · rw [FilteredRingGrading.convex_measure_eq_lem_7182 ht]
      apply h2
      rw [gt_iff_lt, lt_div_iff₀ matrix_linear_exists_lem_1318, mul_comm]
      exact ha

private theorem card_eq_of_zmod_lem_30 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α))
    (wt : σ → ℝ≥0) (M : ℝ≥0) (hwt : ∀ α, wt α ≤ M) (c : ℝ≥0) (g : Γ → ∀ α, ZMod (Q α)) (hg : CoreArithmeticNs118 g) :
    PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul c (PolynomialRingsNs52.tensorLiouvilleDef_10 g hg (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (wt α) (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (c * (Fintype.card σ * M * sc.G)) (c * (Fintype.card σ * M * sc.e)) := by
  intro X hX
  have hG : 0 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have h_eq_hyp_3916 : MatrixLinearNs1134 fun o => g (X o) := PolynomialRingsNs52.convex_measure_eq_lem_5558 hg X hX
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => g (X o) α := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun α o => g (X o) α) h_eq_hyp_3916
  choose u hu hd using fun α => (J α).toArtinGaloisNs814.approx _ (h_step_hyp_7040 α)
  refine ⟨c • core_arithmetic_prop_lem_1546 Finset.univ (fun α => wt α • u α), ?_, ?_⟩
  · have prod_prop_lem : ConvexMeasureExactNs (core_arithmetic_prop_lem_1546 Finset.univ (fun α => wt α • u α)) (∑ α : σ, (wt α : ℝ) * sc.G) :=
      sum_mem_lem_336 (r := fun x a => ConvexMeasureExactNs x a) ConvexMeasureNs1308.convex_measure_le_lem_2760
        (fun x a y b hx hy => hx.box hy) (fun α _ => convex_measure_prop_lem_336 (hu α).range (wt α))
    have hsum : (∑ α : σ, (wt α : ℝ) * sc.G) ≤ Fintype.card σ * M * sc.G := by
      calc (∑ α : σ, (wt α : ℝ) * sc.G) ≤ ∑ _α : σ, (M : ℝ) * sc.G :=
            Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hwt α) hG
        _ = Fintype.card σ * M * sc.G := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have h_step_hyp_14068 : 0 ≤ (∑ α : σ, (wt α : ℝ) * sc.G) :=
      Finset.sum_nonneg fun α _ => mul_nonneg (wt α).2 hG
    refine (convex_measure_prop_lem_336 prod_prop_lem c).mono ?_
    exact mul_le_mul_of_nonneg_left hsum c.2
  · change dist (c • core_arithmetic_prop_lem_1546 Finset.univ (fun α => wt α • u α))
      (c • core_arithmetic_prop_lem_1546 Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α)) ≤ _
    rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
    refine mul_le_mul_of_nonneg_left ?_ c.2
    calc dist (core_arithmetic_prop_lem_1546 Finset.univ (fun α => wt α • u α)) (core_arithmetic_prop_lem_1546 Finset.univ (fun α => wt α • (J α).Y fun o => g (X o) α))
        ≤ ∑ α : σ, dist (wt α • u α) (wt α • (J α).Y fun o => g (X o) α) := sum_le_lem_206 _ _ _
      _ = ∑ α : σ, (wt α : ℝ) * dist (u α) ((J α).Y fun o => g (X o) α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
      _ ≤ ∑ _α : σ, (M : ℝ) * sc.e := Finset.sum_le_sum fun α _ =>
          mul_le_mul (by exact_mod_cast hwt α) (hd α) dist_nonneg M.2
      _ = Fintype.card σ * M * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem convex_measure_le_lem_4384 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) a) (v : Node2),
      PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_134 (κ := κ) J v)) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 2) := by
  refine ⟨4, ?_⟩
  intro w sc g hE Θ hΘ prop_fld_1586 κ m hm h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_6734 hR Q _ a J v
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have he : sc.e ≤ (sc.T ^ 4)⁻¹ := hE.exp_eventually_lem_18.1.1
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  set K : ℝ := 4 * ((κ * (m + 1) : ℕ) * (m : ℝ)) with hK
  have h_abs_le_hyp_20 : K ≤ sc.T := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ 2 * Θ := by push_cast; linarith
    have h_le_hyp_5262 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : K ≤ 4 * (Θ * (2 * Θ) * Θ) := by
      rw [hK]; push_cast
      have := mul_le_mul h_le_hyp_4042 (by push_cast at hm1; exact hm1) (by positivity) (by linarith)
      have := mul_le_mul this h_le_hyp_6188 hm0 (by positivity)
      nlinarith
    have h2 : 4 * (Θ * (2 * Θ) * Θ) ≤ Θ ^ 4 := by
      have h3 : 0 ≤ Θ ^ 3 := by positivity
      calc 4 * (Θ * (2 * Θ) * Θ) = Θ ^ 3 * 8 := by ring
        _ ≤ Θ ^ 3 * Θ := mul_le_mul_of_nonneg_left (by linarith) h3
        _ = Θ ^ 4 := by ring
    linarith
  have h_step_hyp_22396 : (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by cases v <;> norm_num [mvpolyPolyDef_574]
  have h_le_hyp_15326 : (0 : ℝ) ≤ mvpolyPolyDef_574 v := (mvpolyPolyDef_574 v).2
  have hwt : ∀ α : MatrixLinearNs1586 κ m, (m : ℝ≥0) - (α.2 : ℕ) ≤ (m : ℝ≥0) := fun α => tsub_le_self
  have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = ((κ * (m + 1) : ℕ) : ℝ) := by
    simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
  have key : PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_134 (κ := κ) J v))
      (mvpolyPolyDef_574 v * (Fintype.card (MatrixLinearNs1586 κ m) * (m : ℝ≥0) * sc.G)) (mvpolyPolyDef_574 v * (Fintype.card (MatrixLinearNs1586 κ m) * (m : ℝ≥0) * sc.e)) := by
    cases v with
    | none =>
      exact card_eq_of_zmod_lem_30 (Γ := MatrixLinearNs796 (κ := κ) Q) (fun α : MatrixLinearNs1586 κ m => J (Fin.rev α.2)) _ _ hwt _ bijZmodDef
        (matrix_linear_eq_of_bij_lem bij_zmod_eq_lem_4)
    | some b =>
      exact card_eq_of_zmod_lem_30 (Γ := MatrixLinearNs796 (κ := κ) Q) (fun α : MatrixLinearNs1586 κ m => J α.2) _ _ hwt _ (combinatorics_graph_eq_lem_26 b)
        (matrix_linear_eq_of_bij_lem (bij_prop_lem_62 b))
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith
  have hR' : mvpolyPolyDef_574 v * (Fintype.card (MatrixLinearNs1586 κ m) * (m : ℝ≥0) * sc.G) ≤ (R : ℝ) / ϖ := by
    rw [hcard, le_div_iff₀ h_ne_zero_hyp_1776]
    have h1 : (mvpolyPolyDef_574 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) ≤ K * sc.G := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.G := by positivity
      nlinarith
    have h2 : K * sc.G ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right (h_abs_le_hyp_20.trans h_step_hyp_47444) h_ne_zero_hyp_1506
    have h3 : sc.G * sc.G * ϖ ≤ R := by nlinarith
    have h4 : 0 ≤ (mvpolyPolyDef_574 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.G) := by positivity
    nlinarith
  have h_exp_le_hyp_114 : mvpolyPolyDef_574 v * (Fintype.card (MatrixLinearNs1586 κ m) * (m : ℝ≥0) * sc.e) ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
    rw [hcard]
    have h1 : (mvpolyPolyDef_574 v : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * ((m : ℝ≥0) : ℝ) * sc.e) ≤ K * sc.e := by
      rw [hK]; push_cast
      have : (0:ℝ) ≤ (κ : ℝ) * (m + 1) * m * sc.e := by positivity
      nlinarith
    have val_fld_2864 : 0 < sc.T := by linarith
    have h2 : K * sc.e ≤ sc.T * (sc.T ^ 4)⁻¹ :=
      mul_le_mul h_abs_le_hyp_20 he he0.le val_fld_2864.le
    have h3 : sc.T * (sc.T ^ 4)⁻¹ = sc.T ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg val_fld_2864.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have h4 : sc.T ^ (-(3 : ℝ)) ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
      unfold ConvexMeasureNs1482.tendstoDef
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := key X hX
  exact ⟨u, hu.mono hR', hd.trans h_exp_le_hyp_114⟩

end ArtinDedekindLSeries.Filter.ConvexMeasureNs112
