module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.ConvexMeasureNs534ConvexMeasureNe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs2160

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace ArtinGaloisNs2912

theorem convex_measure_prop_lem_836 {Γ : Type} {Z : towerBound → Γ} {y : w.A.M.F} (h : ConvexMeasureConeNs2 Z y) (A : ℕ) (c : ℝ≥0) :
    ConvexMeasureConeNs2 Z (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A (c • y)) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e ⊢
  have e2 : w.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (c • y) = c • y := by rw [ConvexMeasureNs210.convex_measure_eq_lem_4068, e]
  calc w.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A (c • y))
      = ConvexMeasureNs2026.convex_measure_eq_lem_3002 A (w.A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g (c • y)) := ConvexMeasureNs534.artin_galois_prop_lem_1504 _ _ A _
    _ = ConvexMeasureNs2026.convex_measure_eq_lem_3002 A (c • y) := by rw [e2]

theorem matrix_linear_le_lem_546 {x p : w.A.M.F} {A : ℕ} (hp : ConvexMeasureExactNs p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) p ≤ e + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have h1 : dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (x.convex_measure_le_lem_8 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : ConvexMeasureExactNs p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.convex_measure_le_lem_8 (A : ℝ≥0) = p := ConvexMeasureExactNs.convex_measure_le_lem_2782 hp'
  have h2 : dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) p = dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) (p.convex_measure_le_lem_8 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (FilteredRingGrading.abs_integral_eq_lem_10 (A : ℝ≥0)).dist_le_mul x p
  calc dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) p ≤ dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x) (x.convex_measure_le_lem_8 (A : ℝ≥0)) + dist (x.convex_measure_le_lem_8 (A : ℝ≥0)) p :=
        dist_triangle _ _ _
    _ ≤ e + 1 := by rw [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 A x)]; linarith

theorem core_arithmetic_le_lem_1752 (x y : w.A.M.F) : (x ⊞₂ y).matrix_linear_eq_lem_3254 = x.matrix_linear_eq_lem_3254 ⊞₂ y.matrix_linear_eq_lem_3254 := by
  show (x ⊞₂ y).convex_measure_eq_lem_126 (-(x ⊞₂ y).integrable_integral_eq_of_tendsto_lem) = x.convex_measure_eq_lem_126 (-x.integrable_integral_eq_of_tendsto_lem) ⊞₂ y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)
  rw [FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090 x (y.convex_measure_eq_lem_126 _), FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090 y x,
    FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062]
  congr 1
  ring

end ArtinGaloisNs2912

theorem convex_measure_prop_of_inj_lem_4 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) {pt : ℤ × ℤ} (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t)
    {R R' : ℕ} {ξ : Fin k → ConvexMeasureNs1988 w Γ} {y : Fin k → ConvexMeasureNs1988 w Δ} {o : ℝ} (hξ : ∀ v, WittSubspaceNs982 (ξ v) (R / t) o)
    (hy : ∀ v, WittSubspaceNs982 (y v) (R' / t) o) {B : towerBound → Γ} {X : towerBound → Δ} (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X)) :
    dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R ξ).Y B ⊞₂ (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' y).Y X)
      ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t (R + R') fun v =>
        add (tensorLiouvilleDef_10 Prod.fst matrix_linear_eq_lem_9628 (ξ v)) (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 (y v))).Y (mvpoly_poly_eq_lem_28 B X)) ≤
      4 * o + 44 / t := by
  classical
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  have h_ne_zero_hyp_1770 : (t : ℝ) ≠ 0 := matrix_linear_exists_lem_1318.ne'
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_le_hyp_568 : (k : ℝ) ≠ 0 := core_arithmetic_exists_lem_758.ne'
  have core_arithmetic_eq_lem_17526 : (0 : ℝ) < k * t := mul_pos core_arithmetic_exists_lem_758 matrix_linear_exists_lem_1318
  have hB : MatrixLinearNs1134 B := MatrixLinearNs1134.comp hBX (matrix_linear_eq_lem_9628 (Γ := Γ) (Φ := Δ))
  have hX : MatrixLinearNs1134 X := MatrixLinearNs1134.comp hBX (matrix_linear_eq_lem_9380 (Φ := Γ) (Γ := Δ))
  choose u hu hud using fun v => hξ v B hB
  choose u' hu' h_step_hyp_10352 using fun v => hy v X hX
  have e1 : ∀ A : ℕ, (t : ℝ) * ((A : ℝ) / t) = A := fun A => by field_simp
  have hp : ∀ v, ConvexMeasureExactNs (t • u v) (R : ℝ) := fun v => by
    have h := (hu v).smul t
    rwa [e1] at h
  have hp' : ∀ v, ConvexMeasureExactNs (t • u' v) (R' : ℝ) := fun v => by
    have h := (hu' v).smul t
    rwa [e1] at h
  have hpp : ∀ v, ConvexMeasureExactNs (t • u v ⊞₂ t • u' v) ((R + R' : ℕ) : ℝ) := fun v => by
    push_cast
    exact (hp v).box (hp' v)
  have hx : ∀ v, dist (t • (ξ v).Y B) (t • u v) ≤ t * o := fun v => by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left (hud v) t.2
  have hx' : ∀ v, dist (t • (y v).Y X) (t • u' v) ≤ t * o := fun v => by
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left (h_step_hyp_10352 v) t.2
  have ha : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B)) (t • u v) ≤ t * o + 1 := fun v =>
    ArtinGaloisNs2912.matrix_linear_le_lem_546 (hp v) (hx v)
  have hb : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X)) (t • u' v) ≤ t * o + 1 := fun v =>
    ArtinGaloisNs2912.matrix_linear_le_lem_546 (hp' v) (hx' v)
  have hc : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) (t • u v ⊞₂ t • u' v) ≤
      2 * (t * o) + 1 := fun v => by
    apply ArtinGaloisNs2912.matrix_linear_le_lem_546 (hpp v)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054]
    calc _ ≤ dist (t • (ξ v).Y B) (t • u v) + dist (t • (y v).Y X) (t • u' v) := CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ 2 * (t * o) := by linarith [hx v, hx' v]
  have val_fld_5684 : ∀ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X))
      (ConvexMeasureNs2026.convex_measure_eq_lem_3002 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ 4 * (t * o) + 3 := fun v => by
    have h1 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X))
      (t • u v) (t • u' v)
    have h2 := dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X))
      (t • u v ⊞₂ t • u' v) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)))
    rw [dist_comm (t • u v ⊞₂ t • u' v)] at h2
    linarith [ha v, hb v, hc v]
  have hA : ∀ v, ConvexMeasureConeNs2 B (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B)) := fun v =>
    ArtinGaloisNs2912.convex_measure_prop_lem_836 ((ξ v).fix B hB) R t
  have h_fin_place_prod_eq_hyp_2 : ∀ v, ConvexMeasureConeNs2 X (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X)) := fun v =>
    ArtinGaloisNs2912.convex_measure_prop_lem_836 ((y v).fix X hX) R' t
  have hs : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X)) (R + R') :=
    fun v => ConvexMeasureNs2026.ConvexMeasureNs836.convex_measure_eq_lem_6082 (ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _) (ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' _)
  have polynomial_rings_eq_lem_1442 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have f1 : pt.1 = 0 := by exact_mod_cast h1
    have f2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := matrix_linear_exists_lem_288.1
    rw [f1, f2] at hg
    simp at hg
  set IsSchemesCurvesNeZeroPred10 : Fin k → ConvexMeasureNs1988 w (Γ × Δ) := fun v =>
    add (tensorLiouvilleDef_10 Prod.fst matrix_linear_eq_lem_9628 (ξ v)) (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 (y v))
  have h_step_hyp_48100 : dist ((matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
        (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X)) (R + R') hs).matrixLinearDef_38.convex_measure_eq_lem_120
          ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((injDef_34 hν t R ξ B).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
        (injDef_34 hν t R' y X).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
    PolynomialRingsNs52.convex_measure_eq_of_inj_lem_10 hν matrix_linear_exists_lem_288 hBX (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _) (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R' _) hs
      hA h_fin_place_prod_eq_hyp_2
  have core_arithmetic_eq_lem_3242 := ConvexMeasureNs2026.sum_le_lem_754 (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
    (convex_measure_ne_of_inj_lem hν) (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X)) (R + R') hs)
    (injDef_34 hν t (R + R') IsSchemesCurvesNeZeroPred10 (mvpoly_poly_eq_lem_28 B X)) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) polynomial_rings_eq_lem_1442
  have hz : ∀ v, (injDef_34 hν t (R + R') IsSchemesCurvesNeZeroPred10 (mvpoly_poly_eq_lem_28 B X)).z v =
      ConvexMeasureNs2026.convex_measure_eq_lem_3002 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X)) := fun v => rfl
  have h_step_hyp_21172 : ∀ v, (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
      (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X)) (R + R') hs).z v =
      ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X) := fun v => rfl
  simp only [hz, h_step_hyp_21172] at core_arithmetic_eq_lem_3242
  have has_deriv_eq_lem_62 : ∑ v, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X))
      (ConvexMeasureNs2026.convex_measure_eq_lem_3002 (R + R') (t • ((ξ v).Y B ⊞₂ (y v).Y X))) ≤ k * (4 * (t * o) + 3) := by
    calc _ ≤ ∑ _v : Fin k, (4 * ((t : ℝ) * o) + 3) := Finset.sum_le_sum fun v _ => val_fld_5684 v
      _ = k * (4 * (t * o) + 3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set PolynomialRingsNs1186 := (injDef_34 hν t R ξ B).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))
  set MatrixLinearNs1124 := (injDef_34 hν t R' y X).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))
  set PolynomialRingsNs2176 := (injDef_34 hν t (R + R') IsSchemesCurvesNeZeroPred10 (mvpoly_poly_eq_lem_28 B X)).matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))
  set h_step_hyp_31384 := (matrixDetDef_40 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v)) (convex_measure_ne_of_inj_lem hν)
    (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (ξ v).Y B) ⊞₂ ConvexMeasureNs2026.convex_measure_eq_lem_3002 R' (t • (y v).Y X)) (R + R') hs).matrixLinearDef_38.convex_measure_eq_lem_120
      ((pt.1 : ℚ), (pt.2 : ℚ))
  have h_poly_hyp_102 := FilteredRingGrading.abs_le_lem_1176 hm (PolynomialRingsNs1186 ⊞₂ MatrixLinearNs1124) PolynomialRingsNs2176
  have h_eq_hyp_6180 := dist_triangle (PolynomialRingsNs1186 ⊞₂ MatrixLinearNs1124) h_step_hyp_31384 PolynomialRingsNs2176
  rw [dist_comm (PolynomialRingsNs1186 ⊞₂ MatrixLinearNs1124) h_step_hyp_31384] at h_eq_hyp_6180
  have h_le_hyp_7034 : dist (PolynomialRingsNs1186 ⊞₂ MatrixLinearNs1124).matrix_linear_eq_lem_3254 PolynomialRingsNs2176.matrix_linear_eq_lem_3254 ≤ 10 * k + k * (4 * (t * o) + 3) := by linarith
  set s : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hs'
  have hsr : (s : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hs']
    push_cast
    ring
  show dist (s • PolynomialRingsNs1186.matrix_linear_eq_lem_3254 ⊞₂ s • MatrixLinearNs1124.matrix_linear_eq_lem_3254) (s • PolynomialRingsNs2176.matrix_linear_eq_lem_3254) ≤ 4 * o + 44 / t
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_zero_lem, ← ArtinGaloisNs2912.core_arithmetic_le_lem_1752, hsr]
  have h5 : ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) = 4 * o + 13 / t := by
    field_simp
    ring
  have core_arithmetic_eq_lem_23628 : (13 : ℝ) / t ≤ 44 / t := div_le_div_of_nonneg_right (by norm_num) matrix_linear_exists_lem_1318.le
  calc ((k : ℝ) * t)⁻¹ * dist (PolynomialRingsNs1186 ⊞₂ MatrixLinearNs1124).matrix_linear_eq_lem_3254 PolynomialRingsNs2176.matrix_linear_eq_lem_3254 ≤ ((k : ℝ) * t)⁻¹ * (10 * k + k * (4 * (t * o) + 3)) :=
        mul_le_mul_of_nonneg_left h_le_hyp_7034 (inv_nonneg.mpr core_arithmetic_eq_lem_17526.le)
    _ ≤ 4 * o + 44 / t := by rw [h5]; linarith

end ArtinDedekindLSeries.ConvexMeasureNs2160
