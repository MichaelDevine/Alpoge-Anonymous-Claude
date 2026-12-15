module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem log_prop_lem_12 (ω : ConvexMeasureNs10) {x y : w.A.M.F} {R R' B B' e e' S : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (hx : w.ConvexMeasureNs14 x R B e)
    (hy : w.ConvexMeasureNs14 y R' B' e') :
    w.ConvexMeasureNs14 (x ⊞₂ y) (R + R' + 1 / S) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) (e + e' + 1 / S) := by
  obtain ⟨u, hu, hdu⟩ := hx
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_42908⟩ := hy
  have hS0 : 0 < S := by linarith
  obtain ⟨z, hz, h_norm_lt_hyp_44, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS le_rfl (by rw [div_le_one hS0]; linarith)
    hR hR' hB hB' hΛ hu core_arithmetic_eq_lem_15176
  refine ⟨z, hz, ?_⟩
  calc dist z (x ⊞₂ y) ≤ dist z (u ⊞₂ v) + dist (u ⊞₂ v) (x ⊞₂ y) := dist_triangle _ _ _
    _ ≤ 1 / S + (dist u x + dist v y) := add_le_add h_norm_lt_hyp_44 (convex_measure_eq_lem_7224 _ _ _ _)
    _ ≤ e + e' + 1 / S := by linarith

private theorem convex_measure_le_lem_1692 {T : ℝ} (hT : 100 ≤ T) : artinGaloisDef_72 (2 * (3 * (T ^ 4)⁻¹)) T ≤ T⁻¹ / 2 := by
  have val_fld_2864 : 0 < T := by linarith
  unfold artinGaloisDef_72
  have r : (2 * (3 * (T ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (T ^ 3)⁻¹ := by
    rw [show 2 * (3 * (T ^ 4)⁻¹) = 6 * (T ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have matrix_linear_eq_lem_9940 : 2 * (3 * (T ^ 4)⁻¹) * T = 6 * (T ^ 3)⁻¹ := by field_simp; ring
  have matrix_linear_eq_lem_662 : (T⁻¹ / 2) ^ 2 = (T ^ 3)⁻¹ * (T / 4) := by field_simp; ring
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  have h3 : 0 < (T ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ T / 4 by linarith) h3.le
  linarith

theorem zmod_ne_lem_62 {sc : CoreArithmeticNs3364} (he : sc.e ≤ (sc.T ^ 2)⁻¹) {h_mvpoly_poly_eq_hyp_28 h_mvpoly_poly_hyp_6 : ℕ} [NeZero h_mvpoly_poly_eq_hyp_28] [NeZero h_mvpoly_poly_hyp_6]
    {a c : ℕ → ℝ → ℝ≥0} (MatrixLinearNs1768 : w.ConvexMeasureNs1206 sc h_mvpoly_poly_eq_hyp_28 a) (matrixDef_326 : w.ConvexMeasureNs1206 sc h_mvpoly_poly_hyp_6 c) {B : towerBound → ZMod h_mvpoly_poly_eq_hyp_28} {V : towerBound → ZMod h_mvpoly_poly_hyp_6}
    (hB : MatrixLinearNs1134 B) (hV : MatrixLinearNs1134 V) :
    sc.ω.ConvexMeasureNs2124 (3 / sc.T) fun P =>
      ∀ E F : towerBound → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 E → MatrixLinearNs1134 F →
        card_abs_prod_le_lem (fun o => E o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 B) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        card_abs_prod_le_lem (fun o => F o ≠ matrixLinearDef_666 _ (core_arithmetic_iff_lem_206 V) o) ≤ 3 * (sc.T ^ 4)⁻¹ →
        dist (w.A.primeDef_126 P (MatrixLinearNs1768.Y B ⊞₂ matrixDef_326.Y V)) (w.cone_2 P sc.n a E ⊞₂ w.cone_2 P sc.n c F) ≤ 5 / sc.T := by
  classical
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 := sc.polynomial_rings_lt_lem_40
  have hG : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have h_lt_hyp_388 : 0 < sc.T⁻¹ := by positivity
  have he1 : sc.e ≤ sc.T⁻¹ / 100 := by
    have : (sc.T ^ 2)⁻¹ = sc.T⁻¹ * sc.T⁻¹ := by rw [sq, mul_inv]
    rw [this] at he
    nlinarith
  have hτ' : sc.τ ≤ 3 * (sc.T ^ 4)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h1 : sc.e / sc.T ≤ sc.T⁻¹ := by
      rw [div_le_iff₀ val_fld_2864]
      have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ val_fld_2864.ne'
      nlinarith
    have h2 := pow_le_pow_left₀ h0 h1 4
    have h3 : (0 : ℝ) ≤ (sc.T ^ 4)⁻¹ := by positivity
    rw [← inv_pow] at h3 ⊢
    linarith [sc.prop_fld_2020]
  have hτ2 : 2 * (3 * (sc.T ^ 4)⁻¹) ≤ 1 := by
    have : (sc.T ^ 4)⁻¹ ≤ sc.T⁻¹ := by
      rw [← inv_pow]; exact pow_le_of_le_one h_lt_hyp_388.le (by linarith) (by norm_num)
    linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have h_step_hyp_49020 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.computable_exists_lem_38 P hP).2 _
  have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
    intro Q _ hQ P hP
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [div_le_iff₀ h_ne_zero_hyp_604]
    have := h_step_hyp_49020 P hP
    have : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by have := hP0 P hP; positivity
    linarith
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.computable_exists_lem_38 P hP).2
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := sc.log_le_fld_60
  obtain ⟨h_step_hyp_16926, h_step_hyp_37232⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_le_lem_586 w MatrixLinearNs1768.toArtinGaloisNs814 MatrixLinearNs1768.convex_measure_eq_lem_2594 MatrixLinearNs1768.le_one hτ' hτ2 (hq h_mvpoly_poly_eq_hyp_28 MatrixLinearNs1768.hat) hh
  obtain ⟨h_step_hyp_15972, h_step_hyp_16612⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.convex_measure_le_lem_586 w matrixDef_326.toArtinGaloisNs814 matrixDef_326.convex_measure_eq_lem_2594 matrixDef_326.le_one hτ' hτ2 (hq h_mvpoly_poly_hyp_6 matrixDef_326.hat) hh
  have h_abs_le_hyp_118 := h_step_hyp_16926.names B hB
  have h_log_hyp_246 := h_step_hyp_15972.names V hV
  rw [h_step_hyp_37232] at h_abs_le_hyp_118
  rw [h_step_hyp_16612] at h_log_hyp_246
  obtain ⟨yx, hyx, hdx⟩ := MatrixLinearNs1768.approx B hB
  obtain ⟨polynomialRingsDef_766, h_step_hyp_19990, hdy⟩ := matrixDef_326.approx V hV
  set S := sc.G * sc.T ^ 2 with h_step_hyp_43226
  have val_fld_6406 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith
  have h_step_hyp_14776 : sc.G * (100 * sc.T) ≤ S := mul_le_mul_of_nonneg_left val_fld_6406 h_ne_zero_hyp_1506
  have hS1 : 100 * sc.T ≤ S := by nlinarith
  have hS : 100 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have h_step_hyp_45194 : sc.G ≤ S := by nlinarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, h_step_hyp_43226]
      have : sc.e * sc.T ^ 2 ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at h
      nlinarith
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [sc.prop_fld_1558]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, -, hz, h_step_hyp_56812⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 sc.ω hS le_rfl hδ1 h_step_hyp_45194 h_step_hyp_45194 h_step_hyp_45194 h_step_hyp_45194 hΛ hyx h_step_hyp_19990
  have hδ : 1 / S ≤ sc.T⁻¹ / 100 := by
    rw [div_le_iff₀ hS0]
    have : sc.T⁻¹ * sc.T = 1 := inv_mul_cancel₀ val_fld_2864.ne'
    nlinarith
  have hk := convex_measure_le_lem_1692 hT
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_abs_le_hyp_118 h_log_hyp_246) h_step_hyp_56812
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 ?_ ?_
  · rw [show (3 : ℝ) / sc.T = 3 * sc.T⁻¹ from div_eq_mul_inv _ _]; linarith
  rintro P - ⟨⟨hx, hy⟩, matrix_linear_eq_lem_13028, -⟩ E F hE hF h_eq_hyp_6414 h_step_hyp_38824
  have hxE := hx E ⟨hE, h_eq_hyp_6414⟩
  have polynomial_rings_eq_lem_5492 := hy F ⟨hF, h_step_hyp_38824⟩
  have d1 : dist (w.A.primeDef_126 P (MatrixLinearNs1768.Y B ⊞₂ matrixDef_326.Y V)) (w.A.primeDef_126 P z) ≤ sc.e + sc.e + 1 / S := by
    refine (w.core_arithmetic_le_of_prime_lem_46 P _ _).trans ?_
    calc dist (MatrixLinearNs1768.Y B ⊞₂ matrixDef_326.Y V) z ≤ dist (MatrixLinearNs1768.Y B ⊞₂ matrixDef_326.Y V) (yx ⊞₂ polynomialRingsDef_766) + dist (yx ⊞₂ polynomialRingsDef_766) z :=
          dist_triangle _ _ _
      _ ≤ (dist (MatrixLinearNs1768.Y B) yx + dist (matrixDef_326.Y V) polynomialRingsDef_766) + 1 / S := by
          refine add_le_add (convex_measure_eq_lem_7224 _ _ _ _) ?_
          rw [dist_comm]; exact hz
      _ ≤ sc.e + sc.e + 1 / S := by rw [dist_comm (MatrixLinearNs1768.Y B), dist_comm (matrixDef_326.Y V)]; linarith
  have d3 : dist (w.A.primeDef_126 P yx ⊞₂ w.A.primeDef_126 P polynomialRingsDef_766) (w.A.primeDef_126 P (MatrixLinearNs1768.Y B) ⊞₂ w.A.primeDef_126 P (matrixDef_326.Y V)) ≤
      sc.e + sc.e :=
    (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ((w.core_arithmetic_le_of_prime_lem_46 P _ _).trans hdx) ((w.core_arithmetic_le_of_prime_lem_46 P _ _).trans hdy))
  have core_arithmetic_le_lem_3474 : dist (w.A.primeDef_126 P (MatrixLinearNs1768.Y B) ⊞₂ w.A.primeDef_126 P (matrixDef_326.Y V)) (w.cone_2 P sc.n a E ⊞₂ w.cone_2 P sc.n c F) ≤
      (sc.e + 4 * artinGaloisDef_72 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) + (sc.e + 4 * artinGaloisDef_72 (2 * (3 * (sc.T ^ 4)⁻¹)) sc.T) :=
    (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add hxE polynomial_rings_eq_lem_5492)
  have d := dist_triangle4 (w.A.primeDef_126 P (MatrixLinearNs1768.Y B ⊞₂ matrixDef_326.Y V)) (w.A.primeDef_126 P z)
    (w.A.primeDef_126 P yx ⊞₂ w.A.primeDef_126 P polynomialRingsDef_766) (w.cone_2 P sc.n a E ⊞₂ w.cone_2 P sc.n c F)
  have h_eq_hyp_284 := dist_triangle (w.A.primeDef_126 P yx ⊞₂ w.A.primeDef_126 P polynomialRingsDef_766)
    (w.A.primeDef_126 P (MatrixLinearNs1768.Y B) ⊞₂ w.A.primeDef_126 P (matrixDef_326.Y V)) (w.cone_2 P sc.n a E ⊞₂ w.cone_2 P sc.n c F)
  rw [show (5 : ℝ) / sc.T = 5 * sc.T⁻¹ from div_eq_mul_inv _ _]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508
