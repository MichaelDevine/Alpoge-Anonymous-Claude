module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart26
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLt
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs848
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_286 (w : CombinatoricsGraphNs232 L) {q : ℕ} [NeZero q] {σ : Type} (x : σ → (towerBound → convexMeasureDef_696 w.D q) → w.W.M.F)
    (hx : ∀ i, Eqv (x i)) (l : List σ) : Eqv fun E => ((l.map fun i => x i E).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => intro g E _; simp [convex_measure_eq_zero_lem_972]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact Eqv.box (hx a) ih

theorem artin_galois_eq_lem_9388 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.PolynomialRingsNs1196 sc q a) : Eqv fun E => w.mvpoly_poly_matrix_eq_lem_62 J E := by
  unfold CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62 core_arithmetic_prop_lem_1546
  exact artin_galois_eq_lem_286 w (fun τ' => (J τ').Y) (fun τ' => (J τ').eqv) _

theorem artin_galois_eq_lem_3086 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.PolynomialRingsNs1196 sc q a) {X X' : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') {Γ : Type} (f : convexMeasureDef_696 w.D q → Γ) :
    tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J X) (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ X)) = tensorLiouvilleDef_126 (w.mvpoly_poly_matrix_eq_lem_62 J X') (IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ X')) :=
  Eqv.integral_eq_lem_164 (x := fun E => w.mvpoly_poly_matrix_eq_lem_62 J E) (y := fun E : towerBound → convexMeasureDef_696 w.D q => IsMvpolyPolyIdealEqZeroPred12 w.W (f ∘ E)) (artin_galois_eq_lem_9388 w J)
    (fun g E hE => convex_measure_eq_lem_5350 g (hE.1.comp f)) hX' hX

theorem card_le_lem_200 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.PolynomialRingsNs1196 sc q a) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J X) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) := by
  unfold CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62
  refine (ArtinGaloisNs3054.sum_le_lem_1500 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w (J τ') hX).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem card_le_lem_584 (w : CombinatoricsGraphNs232 L) {sc sc' : CoreArithmeticNs3364} {q q' : ℕ} [NeZero q] [NeZero q']
    {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : w.PolynomialRingsNs1196 sc q a) (J' : w.PolynomialRingsNs1196 sc' q' a) {X : towerBound → convexMeasureDef_696 w.D q}
    {X' : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') (hn : sc'.n = sc.n) (he : 100 * sc.e * sc.T ≤ 1)
    (matrix_linear_eq_zero_lem_1192 : 100 * sc'.e * sc'.T ≤ 1) :
    norm_integral_eq_of_measurable_lem (w.mvpoly_poly_matrix_eq_lem_62 J' X') ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5684 : ∀ τ', norm_integral_eq_of_measurable_lem ((J' τ').Y X') ≤ 3 * √sc.T := by
    intro τ'
    have h1 := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w (J τ') hX
    have h2 := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w (J' τ') hX'
    have h3 := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_lem_2132 w (J τ') hX
    have h4 : norm_integral_eq_of_measurable_lem ((J τ').Y X) ^ 2 ≤ 4 * sc.T := by
      have := mul_le_mul h3 h3 (convex_measure_eq_zero_lem_728 _) (by positivity)
      nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ sc.T)]
    have h5 : norm_integral_eq_of_measurable_lem ((J' τ').Y X') ^ 2 ≤ (3 * √sc.T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hg : sumIntegralDef sc'.n (a τ') (a τ') = sumIntegralDef sc.n (a τ') (a τ') := by rw [hn]
      have core_arithmetic_eq_lem_23628 := (abs_le.mp h1).1
      have h7 := (abs_le.mp h2).2
      linarith
    exact abs_le_of_sq_le_sq' h5 (by positivity) |>.2
  unfold CombinatoricsGraphNs232.mvpoly_poly_matrix_eq_lem_62
  refine (ArtinGaloisNs3054.sum_le_lem_1500 w _ _).trans ?_
  refine (Finset.sum_le_sum fun τ' _ => val_fld_5684 τ').trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem artin_galois_le_lem_1670 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ 40)⁻¹) :
    AnalyticZeroFree.coreArithmeticDef_620 x (T ^ 20) ≤ 2 * (T ^ 10)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have h_lt_hyp_1052 : (T ^ 40)⁻¹ = ((T ^ 20)⁻¹) ^ 2 := by rw [inv_pow, ← pow_mul]
  have hx2 : x ≤ 1 / 2 := by
    refine hx.trans ?_
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ T ^ 40 := by
      calc (2 : ℝ) ≤ T := by linarith
        _ ≤ T ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hsx : √x ≤ (T ^ 20)⁻¹ := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 20)⁻¹)]
    exact Real.sqrt_le_sqrt (h_lt_hyp_1052 ▸ hx)
  have hb := AnalyticZeroFree.abs_le_lem_310 hx0 hx2
  have h_step_hyp_16180 : x * T ^ 20 ≤ (T ^ 20)⁻¹ := by
    calc x * T ^ 20 ≤ (T ^ 40)⁻¹ * T ^ 20 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (T ^ 20)⁻¹ := by field_simp
  unfold AnalyticZeroFree.coreArithmeticDef_620
  have key : Real.binEntropy x + x * T ^ 20 ≤ (2 * (T ^ 10)⁻¹) ^ 2 := by
    have : (2 * (T ^ 10)⁻¹) ^ 2 = 4 * (T ^ 20)⁻¹ := by
      rw [mul_pow, inv_pow, ← pow_mul] <;> norm_num
    rw [this]; linarith
  calc √(Real.binEntropy x + x * T ^ 20) ≤ √((2 * (T ^ 10)⁻¹) ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * (T ^ 10)⁻¹ := Real.sqrt_sq (by positivity)

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs848
