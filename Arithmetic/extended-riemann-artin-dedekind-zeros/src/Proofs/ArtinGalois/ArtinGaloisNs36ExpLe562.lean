module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs2588ConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart7
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart4
public import Proofs.ArtinGalois.ArtinGaloisNs1880ConvexMeasureMem

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem exp_le_lem_562 {u : ℝ} (hu : 3 ≤ u) :
    u ^ 4 * (2 * (⌈u⌉₊ : ℝ) * u / u ^ 4) ^ ⌈u⌉₊ ≤ (Real.exp (-u) * u ^ 6) ^ 2 := by
  set k := ⌈u⌉₊ with hk
  have hu0 : 0 < u := by linarith
  have hku : u ≤ k := Nat.le_ceil u
  have schemes_curves_mem_lem_272 : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have matrix_linear_eq_lem_6442 : Real.exp 2 ≤ 7.39 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have h_lt_hyp_134 := Real.exp_pos 2
  set v := 2 * (k : ℝ) * u / u ^ 4 * Real.exp 2 with core_arithmetic_eq_lem_15176
  have abs_sum_le_lem_246 : 0 ≤ v := by positivity
  have hvu : v * u ^ 2 = 2 * k * Real.exp 2 / u := by
    rw [core_arithmetic_eq_lem_15176]
    field_simp
  have h_ne_zero_hyp_1388 : v * u ^ 2 ≤ 20 := by
    rw [hvu, div_le_iff₀ hu0]
    nlinarith
  have hsplit : 2 * (k : ℝ) * u / u ^ 4 = v * Real.exp (-2) := by
    rw [core_arithmetic_eq_lem_15176, mul_assoc (2 * (k : ℝ) * u / u ^ 4), ← Real.exp_add]
    norm_num
  have h_step_hyp_11634 : v ^ k ≤ u ^ 8 := by
    by_cases h_le_hyp_11598 : 20 ≤ u ^ 2
    · have hv1 : v ≤ 1 := by nlinarith
      exact (pow_le_one₀ abs_sum_le_lem_246 hv1).trans (one_le_pow₀ (by linarith))
    · push_neg at h_le_hyp_11598
      have h_le_hyp_2298 : u ≤ 5 := by nlinarith
      have h_step_hyp_51584 : k ≤ 5 := Nat.ceil_le.2 (by exact_mod_cast h_le_hyp_2298)
      have h_eq_hyp_32 : 0 ≤ u ^ 2 - 9 := by nlinarith
      have h_val_hyp_144 : v ≤ u := by nlinarith [mul_nonneg abs_sum_le_lem_246 h_eq_hyp_32]
      exact (pow_le_pow_left₀ abs_sum_le_lem_246 h_val_hyp_144 k).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h_exp_hyp_114 : Real.exp (-2) ^ k ≤ Real.exp (-2 * u) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hrhs : (Real.exp (-u) * u ^ 6) ^ 2 = Real.exp (-2 * u) * u ^ 12 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hsplit, mul_pow, hrhs]
  have h_le_hyp_6164 : 0 ≤ v ^ k := pow_nonneg abs_sum_le_lem_246 k
  have he0 : 0 ≤ Real.exp (-2) ^ k := pow_nonneg (Real.exp_pos _).le k
  have h_lt_hyp_562 : 0 ≤ u ^ 4 := by positivity
  calc u ^ 4 * (v ^ k * Real.exp (-2) ^ k) ≤ u ^ 4 * (u ^ 8 * Real.exp (-2 * u)) := by gcongr
    _ = Real.exp (-2 * u) * u ^ 12 := by ring

theorem exp_prop_of_log_card_lem {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (hm : (Fintype.card w.D : ℝ) * m * Real.log sc.Y ≤ sc.T ^ (1 / 4 : ℝ))
    (norm_le_lem_26 : 2 ≤ c) :
    PolynomialRingsNs1660 w.toExt (√sc.T) ((sc.e + Real.exp (-(sc.T ^ (1 / 4 : ℝ)))) * sc.T ^ 2) (R.matrix_linear_exists_lem_470 a q X) := by
  classical
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg val_fld_2864.le _
  have h_lt_hyp_562 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  obtain ⟨-, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  obtain ⟨-, -, h_step_hyp_56812⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists _ h_step_hyp_56812 (by norm_num)
  rw [hn] at hQ
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  obtain ⟨E, hE⟩ := ArtinGaloisNs2488.prime_zmod_eventually_lem hc ha hq hX P hP
  have h_step_hyp_57612 : MatrixLinearNs1134 (fun o i => E i o) := by convert hE.1
  have hd : dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ sc.e :=
    hQ E (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880.artin_galois_prop_of_prime_zmod_lem_10 w hE (show sc.τ / 4 ≤ sc.τ by linarith [sc.core_arithmetic_lt_lem_244]))
  obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := id ha
  have hst : ∀ i : Unit × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 m (a i.2) := fun i => (h_mem_hyp_1824 i.2).1
  have hnm := w.combinatoricsGraphDef_32.log_card_le_lem_150 P h7 hst (ϱ := 1) (fun i μ _ => (h_mem_hyp_1824 i.2).2.2 0 μ) h_step_hyp_57612
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) ≤ Fintype.card w.D := by
    have h := ArtinGaloisNs2588.card_abs_prod_le_lem_4 (w := w)
    rw [Finset.card_univ] at h
    rw [Fintype.card_prod, Fintype.card_unit, one_mul]
    exact_mod_cast h
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have h_log_le_hyp_616 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have h_log_le_hyp_12 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.computable_exists_lem_38 P hP).2
  have hsq : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg m)) h_log_le_hyp_12 h_log_le_hyp_616 (by positivity)) hm
  have hσ : norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) ≤ √u := by
    refine hnm.trans ?_
    rw [NNReal.coe_one, one_mul]
    exact Real.sqrt_le_sqrt hsq
  have hsub : ConvexMeasureExactNs2 (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E) := by
    rw [w.combinatoricsGraphDef_32.convex_measure_eq_of_zmod_lem_514 P h7]
    exact AnalyticZeroFree.Field.Quantitative.artin_galois_prop_lem_2502 _ fun k => Cone.convex_measure_eq_lem_4126 (w.combinatoricsGraphDef_32.sys P h7) hst h_step_hyp_57612 k
  set x := w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P m (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) E with hx
  set a0 : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with h_step_hyp_12026
  have matrix_linear_eq_zero_lem_1486 : (a0 : ℝ) = √sc.T := rfl
  have ha0 : 0 < a0 := by
    rw [← NNReal.coe_pos, matrix_linear_eq_zero_lem_1486]
    exact Real.sqrt_pos.2 val_fld_2864
  have schemes_curves_mem_lem_272 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := hsub.convex_measure_le_lem_1708 hσ ha0 schemes_curves_mem_lem_272
  rw [matrix_linear_eq_zero_lem_1486, Real.sq_sqrt val_fld_2864.le, Real.sq_sqrt hu0, ← h_lt_hyp_562] at h1
  have h2 := h1.trans (exp_le_lem_562 hu3)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have htail : dist x (x.convex_measure_le_lem_8 a0) ≤ Real.exp (-u) * u ^ 6 := by
    nlinarith [dist_nonneg (x := x) (y := x.convex_measure_le_lem_8 a0)]
  set y := R.matrix_linear_exists_lem_470 a q X with hy
  have h_step_hyp_28838 : dist y (y.convex_measure_le_lem_8 a0) = dist (w.zmodZmodDef P y) ((w.zmodZmodDef P y).convex_measure_le_lem_8 a0) := by
    have h1 := FilteredRingGrading.measurable_abs_integral_le_lem_2 a0 y
    have h2 := FilteredRingGrading.measurable_abs_integral_le_lem_2 a0 (w.zmodZmodDef P y)
    rw [w.artin_galois_eq_of_prime_lem_74 hSp] at h2
    have hsq : dist y (y.convex_measure_le_lem_8 a0) ^ 2 = dist (w.zmodZmodDef P y) ((w.zmodZmodDef P y).convex_measure_le_lem_8 a0) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.convex_measure_le_lem_8 a0)
    have d2 := dist_nonneg (x := w.zmodZmodDef P y) (y := (w.zmodZmodDef P y).convex_measure_le_lem_8 a0)
    apply le_antisymm <;> nlinarith
  have hl : dist (x.convex_measure_le_lem_8 a0) ((w.zmodZmodDef P y).convex_measure_le_lem_8 a0) ≤ sc.e := by
    have := (FilteredRingGrading.abs_integral_eq_lem_10 a0).dist_le_mul x (w.zmodZmodDef P y)
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans ((dist_comm x (w.zmodZmodDef P y)).trans_le hd)
  have h_step_hyp_26082 : dist y (y.convex_measure_le_lem_8 a0) ≤ 2 * sc.e + Real.exp (-u) * u ^ 6 := by
    rw [h_step_hyp_28838]
    calc dist (w.zmodZmodDef P y) ((w.zmodZmodDef P y).convex_measure_le_lem_8 a0)
        ≤ dist (w.zmodZmodDef P y) x + dist x (x.convex_measure_le_lem_8 a0) + dist (x.convex_measure_le_lem_8 a0) ((w.zmodZmodDef P y).convex_measure_le_lem_8 a0) :=
          dist_triangle4 _ _ _ _
      _ ≤ sc.e + Real.exp (-u) * u ^ 6 + sc.e := by gcongr
      _ = 2 * sc.e + Real.exp (-u) * u ^ 6 := by ring
  refine ⟨y.convex_measure_le_lem_8 a0, convex_measure_eq_lem_1712 a0 y, h_step_hyp_26082.trans ?_⟩
  rw [← h_lt_hyp_562]
  have hx0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have h_ne_zero_hyp_1914 : 1 ≤ u ^ 6 := one_le_pow₀ (by linarith)
  have hu2 : 9 ≤ u ^ 2 := by nlinarith
  have h_le_hyp_14442 : 9 * u ^ 6 ≤ u ^ 8 := by
    have h := mul_le_mul_of_nonneg_left hu2 (pow_nonneg hu0 6)
    linarith
  have h_dvd_hyp_98 : sc.e * (9 * u ^ 6) ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left h_le_hyp_14442 he0.le
  have h_eq_hyp_32 : sc.e * 1 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_1914 he0.le
  have h_step_hyp_48100 : Real.exp (-u) * u ^ 6 ≤ Real.exp (-u) * u ^ 8 := mul_le_mul_of_nonneg_left (by linarith) hx0
  have h_eq_hyp_4650 : (u ^ 4) ^ 2 = u ^ 8 := by ring
  rw [h_eq_hyp_4650]
  linarith

theorem artin_galois_prop_of_exp_lem {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hH : H Z ≤ sc.T ^ (1 / 4 : ℝ))
    (he : Real.exp (-(sc.T ^ (1 / 4 : ℝ))) ≤ sc.e) :
    PolynomialRingsNs1660 w.toExt (√sc.T) (sc.e * sc.T ^ 2) (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  set u : ℝ := sc.T ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg val_fld_2864.le _
  have h_lt_hyp_562 : u ^ 4 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h2 : u ^ 2 < 9 := by nlinarith
    have h4 : u ^ 4 < 81 := by nlinarith [sq_nonneg u]
    linarith
  have h_le_hyp_10888 := convex_measure_eq_lem_5852 (W := w.W) IsConvexMeasureExistsPred82
  have hσ : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ √u := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.W Z) ^ 2 ≤ u := by rw [h_le_hyp_10888]; exact hH
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)
  set a : ℝ≥0 := ⟨√sc.T, Real.sqrt_nonneg _⟩ with ha
  have matrix_linear_eq_zero_lem_1486 : (a : ℝ) = √sc.T := rfl
  have ha0 : 0 < a := by
    rw [← NNReal.coe_pos, matrix_linear_eq_zero_lem_1486]
    exact Real.sqrt_pos.2 val_fld_2864
  have schemes_curves_mem_lem_272 : 1 ≤ ⌈u⌉₊ := Nat.lt_ceil.2 (by norm_num; linarith)
  have h1 := (convex_measure_eq_lem_3354 (W := w.W) IsConvexMeasureExistsPred82).convex_measure_le_lem_1708 hσ ha0 schemes_curves_mem_lem_272
  rw [matrix_linear_eq_zero_lem_1486, Real.sq_sqrt val_fld_2864.le, Real.sq_sqrt hu0, ← h_lt_hyp_562] at h1
  have h2 := h1.trans (exp_le_lem_562 hu3)
  have hd := dist_nonneg (x := IsMvpolyPolyIdealEqZeroPred12 w.W Z) (y := (IsMvpolyPolyIdealEqZeroPred12 w.W Z).convex_measure_le_lem_8 a)
  have hc0 : 0 ≤ Real.exp (-u) * u ^ 6 := by positivity
  have hfin : Real.exp (-u) * u ^ 6 ≤ sc.e * sc.T ^ 2 := by
    rw [← h_lt_hyp_562]
    have h_le_hyp_7412 : u ^ 6 ≤ u ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have core_arithmetic_eq_lem_23628 : Real.exp (-u) * u ^ 6 ≤ sc.e * u ^ 6 := mul_le_mul_of_nonneg_right he (by positivity)
    have h_dvd_hyp_98 : sc.e * u ^ 6 ≤ sc.e * u ^ 8 := mul_le_mul_of_nonneg_left h_le_hyp_7412 sc.polynomial_rings_lt_lem_40.le
    have hsq : (u ^ 4) ^ 2 = u ^ 8 := by ring
    rw [hsq]
    linarith
  refine ⟨(IsMvpolyPolyIdealEqZeroPred12 w.W Z).convex_measure_le_lem_8 a, convex_measure_eq_lem_1712 a _, ?_⟩
  nlinarith

theorem artin_galois_prop_lem_3118 {ρ ρ' o o' : ℝ} {y z : w.W.M.F} (hy : PolynomialRingsNs1660 w.toExt ρ o y) (hz : PolynomialRingsNs1660 w.toExt ρ' o' z) :
    PolynomialRingsNs1660 w.toExt (ρ + ρ') (o + o') (y ⊞₂ z) := by
  obtain ⟨y', h_step_hyp_57738, h_step_hyp_37684⟩ := hy
  obtain ⟨z', h_step_hyp_24330, h_diff_hyp_86⟩ := hz
  exact ⟨y' ⊞₂ z', h_step_hyp_57738.box h_step_hyp_24330, (convex_measure_eq_lem_7224 y z y' z').trans (add_le_add h_step_hyp_37684 h_diff_hyp_86)⟩

theorem artin_galois_prop_lem_1436 {ρ o : ℝ} {y : w.W.M.F} {κ : ℝ≥0} (hκ : κ ≤ 1) (hy : PolynomialRingsNs1660 w.toExt ρ o y) :
    PolynomialRingsNs1660 w.toExt ρ o (κ • y) := by
  obtain ⟨y', h_step_hyp_57738, h_step_hyp_37684⟩ := hy
  have hm1 : mass_2 (w.W.M.Sub Unit) = 1 := w.W.mass
  have hρ : 0 ≤ ρ := h_step_hyp_57738.convex_measure_le_lem_52 hm1
  refine ⟨κ • y', (h_step_hyp_57738.smul κ).mono ?_, ?_⟩
  · have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    nlinarith [κ.coe_nonneg]
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
    have hd := dist_nonneg (x := y) (y := y')
    nlinarith [κ.coe_nonneg]

end ArtinDedekindLSeries.ArtinGaloisNs36
