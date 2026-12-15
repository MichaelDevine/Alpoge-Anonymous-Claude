module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogLe308
public import Proofs.CoreArithmetic.AnalyticZeroFreeSumEq394

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs1078

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.CoreArithmeticNs32 ArtinDedekindLSeries.CoreArithmeticNs130

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem combinatorics_graph_eq_of_sum_lem_42 (r : ℕ) :
    ∑ l : Fin (r + 1), ((r - (l : ℕ) : ℕ) : ℝ) = (((r + 1).choose 2 : ℕ) : ℝ) := by
  have h : ∑ l : Fin (r + 1), (r - (l : ℕ)) = (r + 1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => r - l) (r + 1)]
    have h1 := Finset.sum_range_reflect (fun l => l) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.choose_two_right]
  exact_mod_cast h

private theorem sum_mem_lem_980 (r : ℕ) : (((r + 1).choose 2 : ℕ) : ℝ) * 2 = r * (r + 1) := by
  have h1 : (r + 1).choose 2 = ∑ i ∈ Finset.range (r + 1), i := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  have h2 : (r + 1).choose 2 * 2 = (r + 1) * r := by
    rw [h1, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have h3 : ((((r + 1).choose 2 * 2 : ℕ)) : ℝ) = (((r + 1) * r : ℕ) : ℝ) := by rw [h2]
  push_cast at h3
  linarith

private theorem sum_le_lem_1180 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem convex_measure_eq_lem_7566 {Γ : Type} {Z : towerBound → Γ} {a : w.A.M.F} (h : MatrixLinearNs370.ConvexMeasureConeNs2 Z a ∧ a.integrable_integral_eq_of_tendsto_lem = 0) (c : ℝ≥0) :
    MatrixLinearNs370.ConvexMeasureConeNs2 Z (c • a) ∧ (c • a).integrable_integral_eq_of_tendsto_lem = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [FilteredRingGrading.integral_le_lem_12, h.2, mul_zero]

private theorem convex_measure_eq_zero_lem_176 {ι : Type} (s : Finset ι) : core_arithmetic_prop_lem_1546 s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact CoreArithmeticNs3666.convex_measure_eq_lem_2852 0

theorem log_prop_lem_28 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) {r : ℕ} (hr1 : 1 ≤ r) {q : ℕ} [NeZero q]
    {y : ConvexMeasureNs1988 w (Box fun _ : σ => q)} {R D o : ℝ} (h_step_hyp_14068 : 0 ≤ R) (hD0 : 0 ≤ D) (h_le_hyp_1724 : 0 ≤ o)
    (hR : ((r : ℝ) + 1) ^ 2 * (R + 1) ≤ S₁)
    (hD : ((r : ℝ) + 1) ^ 2 * (D + S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9) (h : WittSubspaceNs42 y R D o) :
    WittSubspaceNs42 (coreArithmeticDef_846 r y) (((r : ℝ) + 1) ^ 2 * (R + δ))
      (((r + 1).choose 2 : ℕ) * D + ((r : ℝ) + 1) ^ 2 * S₁ ^ 6 * Real.log S) (((r : ℝ) + 1) ^ 2 * (o + δ)) := by
  have hS := hr.prop_fld_1016
  have hS₁ := hr.prop_fld_2148
  have h_eq_hyp_6340 := hr.prop_fld_396
  have hδ1 := hr.prop_fld_2226
  have h_le_hyp_12680 : (0 : ℝ) < S₁ := by linarith
  have prop_fld_1244 : 0 ≤ δ := le_trans (one_div_nonneg.2 h_le_hyp_12680.le) hr.prop_fld_1112
  have h_le_hyp_6056 : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le h_le_hyp_12680 h_eq_hyp_6340) hr.prop_fld_1112
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have val_fld_2546 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) diff_on_diff_exists_lem_8
  have h_le_hyp_11036 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set n : ℝ := (r : ℝ) + 1 with hn
  set C : ℝ := (((r + 1).choose 2 : ℕ) : ℝ) with h_step_hyp_33144
  have val_fld_1540 : C * 2 = r * n := sum_mem_lem_980 r
  have val_fld_5594 : 0 ≤ C := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : 0 ≤ n := by linarith
  have hrn : (r : ℝ) ≤ n := by linarith
  have h_le_hyp_2696 : C ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hrn core_arithmetic_le_lem_1142]
  have hn2 : n + 1 ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith) core_arithmetic_le_lem_1142]
  have hn1 : 1 ≤ n ^ 2 := by linarith
  have h_le_hyp_6558 : (r : ℝ) ≤ n ^ 2 := by linarith
  have hR' : n ^ 2 * R + n ^ 2 ≤ S₁ := by linarith [hR]
  have hD' : n ^ 2 * D + n ^ 2 * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by linarith [hD]
  have h_le_hyp_5332 : n ^ 2 ≤ S₁ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) h_step_hyp_14068]
  set c : Fin (r + 1) → ℝ≥0 := fun l => (((r - (l : ℕ) : ℕ)) : ℝ≥0) with hc
  have hcR : ∀ l, (c l : ℝ) = ((r - (l : ℕ) : ℕ) : ℝ) := fun l => NNReal.coe_natCast _
  have hc0 : ∀ l, (0 : ℝ) ≤ c l := fun l => (c l).2
  have h_step_hyp_41694 : ∀ l, (c l : ℝ) ≤ r := fun l => by rw [hcR]; exact_mod_cast Nat.sub_le _ _
  have hcs : ∑ l, (c l : ℝ) = C := by simp only [hcR]; exact combinatorics_graph_eq_of_sum_lem_42 r
  have hcard : ((Finset.univ : Finset (Fin (r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hnR := mul_le_mul_of_nonneg_right hn1 h_step_hyp_14068
  have h_le_hyp_7018 := mul_le_mul_of_nonneg_right hn1 hD0
  have prop_fld_1452 := mul_le_mul_of_nonneg_right hn1 val_fld_2546
  have h_le_hyp_12916 : R ≤ S₁ := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) h_step_hyp_14068]
  have h_mem_hyp_3828 : D ≤ S / 10 ^ 9 := by linarith
  have h_lt_hyp_38 : S / 10 ^ 9 ≤ S := by linarith
  have artin_galois_le_lem_3434 : ∀ l, WittSubspaceNs42 (y.smul (c l)) (c l * R + δ) (c l * D + S₁ ^ 6 * Real.log S) (c l * o + δ) :=
    fun l => convex_measure_prop_of_zmod_lem_308 hr (c l) (by linarith [h_step_hyp_41694 l]) h_le_hyp_12916 h_mem_hyp_3828 h
  show WittSubspaceNs42 (tensorLiouvilleDef_10 (IsZmodPropPred2 σ r q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) (ConvexMeasureNs1988.coreArithmeticDef_34 fun l : Fin (r + 1) => ConvexMeasureNs1988.smul (c l) y)) _ _ _
  apply convex_measure_prop_lem_496
  intro X hX
  have hU := (convex_measure_iff_lem_316 (E := fun l ω => X ω l)).1 hX
  choose u hu hdu using fun l => artin_galois_le_lem_3434 l _ (hU.1 l)
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  have h_eq_hyp_8132 : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_42908, -⟩ := log_card_sum_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS h_le_hyp_6056 hδ1 Finset.univ (by rw [hcard]; linarith)
    (u := u) (R := fun l => (c l : ℝ) * R + δ) (B := fun l => (c l : ℝ) * D + S₁ ^ 6 * Real.log S)
    (fun l _ => hu l)
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((h_step_hyp_41694 l).trans h_le_hyp_6558) h_step_hyp_14068])
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((h_step_hyp_41694 l).trans h_le_hyp_6558) hD0]) h_eq_hyp_8132
  have h_lt_hyp_96 : ∑ l, ((c l : ℝ) * R + δ) = C * R + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsB : ∑ l, ((c l : ℝ) * D + S₁ ^ 6 * Real.log S) = C * D + n * (S₁ ^ 6 * Real.log S) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hso : ∑ l, ((c l : ℝ) * o + δ) = C * o + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [h_lt_hyp_96, hsB, hcard] at core_arithmetic_eq_lem_15176
  refine ⟨v, core_arithmetic_eq_lem_15176.mono ?_ ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right h_le_hyp_2696 h_step_hyp_14068, mul_le_mul_of_nonneg_right hn2 prop_fld_1244]
  · have h5 : (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 6 := by
      have h_step_hyp_6076 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
      calc (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 5 * S₁ := mul_le_mul_of_nonneg_right h_step_hyp_6076 h_le_hyp_12680.le
        _ = S₁ ^ 6 := by ring
    have h_step_hyp_44948 : C * R + n * δ + 1 ≤ S₁ := by
      linarith [mul_le_mul_of_nonneg_right h_le_hyp_2696 h_step_hyp_14068, mul_le_mul_of_nonneg_left hδ1 core_arithmetic_le_lem_1142]
    have hk : 2 * 10 ^ 5 * (C * R + n * δ + 1) ≤ r * S₁ ^ 6 := by
      linarith [mul_le_mul_of_nonneg_right h_le_hyp_11036 (by positivity : (0 : ℝ) ≤ S₁ ^ 6)]
    have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg core_arithmetic_le_lem_1142 diff_on_diff_exists_lem_8)
    have e : n ^ 2 * S₁ ^ 6 * Real.log S = n * (S₁ ^ 6 * Real.log S) + n * Real.log S * (r * S₁ ^ 6) := by
      rw [hn]; ring
    linarith
  · change dist v (core_arithmetic_prop_lem_1546 Finset.univ fun l => (ConvexMeasureNs1988.smul (c l) y).Y fun o => X o l) ≤ _
    have hd := sum_le_lem_1180 Finset.univ u fun l => (ConvexMeasureNs1988.smul (c l) y).Y fun o => X o l
    have hd' : ∑ l, dist (u l) ((ConvexMeasureNs1988.smul (c l) y).Y fun o => X o l) ≤ C * o + n * δ := by
      rw [← hso]; exact Finset.sum_le_sum fun l _ => hdu l
    calc _ ≤ dist v (core_arithmetic_prop_lem_1546 Finset.univ u) + dist (core_arithmetic_prop_lem_1546 Finset.univ u)
          (core_arithmetic_prop_lem_1546 Finset.univ fun l => (ConvexMeasureNs1988.smul (c l) y).Y fun o => X o l) := dist_triangle _ _ _
      _ ≤ δ + (C * o + n * δ) := add_le_add h_step_hyp_42908 (hd.trans hd')
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h_le_hyp_2696 h_le_hyp_1724, mul_le_mul_of_nonneg_right hn2 prop_fld_1244]

theorem sqrt_le_lem_30 (r : ℕ) {q : ℕ} [NeZero q] (y : ConvexMeasureNs1988 w (Box fun _ : σ => q)) :
    coreArithmeticDef_414 (coreArithmeticDef_846 r y) ≤ Real.sqrt ((r : ℝ) ^ 3) * coreArithmeticDef_414 y := by
  have hy0 : 0 ≤ coreArithmeticDef_414 y := by
    unfold coreArithmeticDef_414
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : towerBound → Box (fun _ : σ × Fin (r + 1) => q), MatrixLinearNs1134 X
  · obtain ⟨X, hX⟩ := hex
    have hX' : MatrixLinearNs1134 fun ω => IsZmodPropPred2 σ r q (X ω) :=
      convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) X hX
    have hU := (convex_measure_iff_lem_316 (E := fun l ω => IsZmodPropPred2 σ r q (X ω) l)).1 hX'
    have hx : ∀ l : Fin (r + 1),
        MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω => IsZmodPropPred2 σ r q (X ω) l)
          ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l) ∧
        ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l).integrable_integral_eq_of_tendsto_lem = 0 :=
      fun l => convex_measure_eq_lem_7566 ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (r + 1),
        MatrixLinearNs370.ConvexMeasureConeNs2 (fun ω => IsZmodPropPred2 σ r q (X ω) l) (0 : w.A.M.F) ∧ (0 : w.A.M.F).integrable_integral_eq_of_tendsto_lem = 0 :=
      fun l => ⟨fun g _ => convex_measure_eq_zero_lem_972 g, FilteredRingGrading.convex_measure_eq_zero_lem_854⟩
    have hb := (sum_eq_lem_394 w.A hU.2 hx hx0).1
    rw [convex_measure_eq_zero_lem_176] at hb
    rw [matrix_linear_exists_lem_1344 _ X hX]
    change norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin (r + 1) =>
      (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l) ≤ _
    have h_abs_hyp_36 : ∀ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l) 0 ^ 2 ≤
          (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) * coreArithmeticDef_414 y ^ 2 := by
      intro l
      have e1 : dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l) 0 =
          ((r - (l : ℕ) : ℕ) : ℝ) * coreArithmeticDef_414 y := by
        have hs := CoreArithmeticNs3666.convex_measure_eq_lem_6884 (((r - (l : ℕ) : ℕ) : ℝ≥0)) (y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l)
        rw [NNReal.coe_natCast] at hs
        rw [matrix_linear_exists_lem_1344 y _ (hU.1 l)]
        exact hs
      rw [e1]
      have hc0 : (0 : ℝ) ≤ ((r - (l : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_step_hyp_41694 : ((r - (l : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
      have hn2 : 0 ≤ coreArithmeticDef_414 y ^ 2 := sq_nonneg _
      have : ((r - (l : ℕ) : ℕ) : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) ≤ (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h_step_hyp_41694 hc0
      nlinarith
    have hsum : ∑ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l) 0 ^ 2 ≤
        (r : ℝ) ^ 3 * coreArithmeticDef_414 y ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => h_abs_hyp_36 l).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, combinatorics_graph_eq_of_sum_lem_42]
      have hC := sum_mem_lem_980 r
      have hn2 : 0 ≤ coreArithmeticDef_414 y ^ 2 := sq_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have key : (r : ℝ) * (((r + 1).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp
        · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
          have e : (r : ℝ) * ((((r + 1).choose 2 : ℕ) : ℝ) * 2) = (r : ℝ) * ((r : ℝ) * (r + 1)) := by rw [hC]
          have hp : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith
      exact mul_le_mul_of_nonneg_right key hn2
    have h_le_hyp_5428 : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
    calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l)
        ≤ |dist (core_arithmetic_prop_lem_1546 Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => IsZmodPropPred2 σ r q (X ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt ((r : ℝ) ^ 3 * coreArithmeticDef_414 y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((r : ℝ) ^ 3) * coreArithmeticDef_414 y := by rw [Real.sqrt_mul h_le_hyp_5428, Real.sqrt_sq hy0]
  · have h0 : coreArithmeticDef_414 (coreArithmeticDef_846 r y) = 0 := by
      unfold coreArithmeticDef_414
      simp [hex]
    rw [h0]
    positivity

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs1078
