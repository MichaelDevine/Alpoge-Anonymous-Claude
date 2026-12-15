import Proofs.MatrixLinear.MatrixLinearNs746PolynomialRingsNs1260
import Proofs.MatrixLinear.SMvpolyPolyMvpoly
import Proofs.ConvexMeasure.ConvexMeasureNs386ConvexMeasureEq
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.MatrixLinearNs746
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.ConvexMeasureNs386
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 absDef_314 artinGaloisDef_132 coefficientNorm matrixDef_792 matrixDef_106)
open MatrixLinearNs2372.MatrixLinearNs1428 (mvpolyPolySuppDef_10 sym)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 IsMatrixLinearIffPred110 IsMatrixLinearIffPred138 IsDetIffPred6 matrixMatrixDef_14 tau_2 polynomial_rings_eq_lem_2610 matrixLinearDef_1370 absDef_574 MatrixLinearNs2262 MatrixLinearNs1734 matrix_linear_eq_lem_9940)
section
variable {ι a b : Type} {R : Subalgebra ℂ (ι → ℂ)} {F : ι → Matrix a b ℂ}
theorem IsMatrixLinearLePred76 (h : ComplexAnalyticNs166 R F) : CombinatoricsGraphNs978 R F := fun i j => h (entryLinearMap ℂ ℂ i j)
theorem CombinatoricsGraphNs978.IsMatrixDetNeZeroPred8 [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (h : CombinatoricsGraphNs978 R F) : ComplexAnalyticNs166 R F :=
  ComplexAnalyticNs166.coreArithmeticDef_34 (E := b → ℂ) fun i => .coreArithmeticDef_34 fun j => .convexMeasureDef_16 (h i j)
end
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ s ξ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲) {F : MatrixLinearNs718 D μ₀}
section
variable (R : Type) [Field R] [CharZero R] {R' : Type} [Field R'] [CharZero R']
def convexMeasureDef_652 : IsPolynomialRingsEqPred490 n R →ₗ[R] AbelianHeightsNs14 (g + r) R := Fintype.linearCombination R fun i => mvpolyPolyMvpolyDef_106 R (e.ρ (Pi.single i 1))
variable {R}
theorem matrix_linear_eq_lem_12174 (x : IsPolynomialRingsEqPred490 n ℚ) : convexMeasureDef_652 e ℚ x = e.ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [convexMeasureDef_652, Fintype.linearCombination_apply, matrix_linear_eq_of_matrix_lem_182]
theorem matrix_eq_lem_2812 (f : R →+ R') (x : IsPolynomialRingsEqPred490 n R) : (convexMeasureDef_652 e R x).map f = convexMeasureDef_652 e R' (f ∘ x) := by
  ext; simp [convexMeasureDef_652, Fintype.linearCombination_apply, Matrix.sum_apply, mvpolyPolyMvpolyDef_106, mul_comm (x _), ← Rat.smul_def, mul_comm (f _), map_rat_smul]
theorem matrix_linear_eq_lem_3532 (x : IsPolynomialRingsEqPred490 n ℚ) : convexMeasureDef_652 e R (matrix_det_eq_lem_2 R x) = mvpolyPolyMvpolyDef_106 R (e.ρ x) := matrix_linear_eq_lem_12174 e x ▸ (matrix_eq_lem_2812 e (Rat.castHom R).toAddMonoidHom x).symm
theorem matrix_eq_lem_2294 (x y : IsPolynomialRingsEqPred490 n R) : convexMeasureDef_652 e R (ad D.L R x *ᵥ y) = convexMeasureDef_652 e R x * convexMeasureDef_652 e R y - convexMeasureDef_652 e R y * convexMeasureDef_652 e R x := sum_eq_of_matrix_lem_116 _ (fun i j => by
  rw [← matrix_eq_lem_2100, ← matrix_eq_lem_2100, ← show ∀ P Q : AbelianHeightsNs14 (g + r) ℚ, mvpolyPolyMvpolyDef_106 R (P - Q) = mvpolyPolyMvpolyDef_106 R P - mvpolyPolyMvpolyDef_106 R Q from map_sub (Rat.castHom R).mapMatrix,
    ← (e.matrix_linear_le_of_matrix_lem_2 _).2.2, ← matrix_linear_eq_lem_3532]
  exact congrArg (convexMeasureDef_652 e R) (funext fun k => by simp [matrix_det_eq_lem_2, ad, Pi.single_apply])) x y
theorem matrix_linear_eq_zero_lem_596 (x y : IsPolynomialRingsEqPred490 n R) : mvpolyPolyMvpolyDef_106 R e.α *ᵥ ad D.L R x *ᵥ y = ad B.D.L R (mvpolyPolyMvpolyDef_106 R e.α *ᵥ x) *ᵥ mvpolyPolyMvpolyDef_106 R e.α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, show mvpolyPolyMvpolyDef_106 R e.α * ad D.L R x = ad B.D.L R (mvpolyPolyMvpolyDef_106 R e.α *ᵥ x) * mvpolyPolyMvpolyDef_106 R e.α from
    matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, S.submodule_mem_lem_92, S.submodule_mem_lem_92, matrix_linear_eq_zero_lem_1356, (e.matrix_linear_le_of_matrix_lem_2 _).2.1]]
theorem inj {x : IsPolynomialRingsEqPred490 n R} (h : convexMeasureDef_652 e R x = 0) (h' : mvpolyPolyMvpolyDef_106 R e.α *ᵥ x = 0) : x = 0 := matrix_eq_zero_lem_294 fun φ => e.inj.2.1 _
  ((matrix_linear_eq_lem_12174 e _).symm.trans ((matrix_eq_lem_2812 e φ.toAddMonoidHom x).symm.trans (by rw [h]; exact Matrix.map_zero _ φ.map_zero)))
  (by rw [← matrix_linear_eq_zero_lem_1356, h']; exact funext fun _ => φ.map_zero)
theorem matrix_mem_lem_236 (x : IsPolynomialRingsEqPred490 n R) : convexMeasureDef_652 e R (W D R *ᵥ x) = convexMeasureDef_652 e R x * linearRecurrenceDef 1 0 0 0 - linearRecurrenceDef 1 0 0 0 * convexMeasureDef_652 e R x := by
  rw [W, matrix_eq_lem_2294, matrix_linear_eq_lem_3532, e.inj.2.2.1, show mvpolyPolyMvpolyDef_106 R (-OptimalSubvarieties.IsConvexMeasureLtPred g r) = -linearRecurrenceDef 1 0 0 0 from (map_neg (Rat.castHom R).mapMatrix _).trans
    (congrArg _ ((IsCoreArithmeticEqPred (Rat.castHom R) _ _ _ _).trans (by simp))), neg_mul, mul_neg, neg_sub_neg]
theorem top {s : IsPolynomialRingsEqPred490 n R} (h : s ∈ G D R 2) (x : IsPolynomialRingsEqPred490 n R) : ad D.L R s *ᵥ x ∈ G D R 2 := by
  rw [← matrix_linear_exists_lem_22 (D := D) x, mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_260 h (prod_eq_lem_6 x), matrix_linear_eq_zero_lem_1064 h (log_sum_prod_exists_lem x), add_zero, add_zero]
  exact matrix_linear_eq_zero_lem_640 h (matrix_abs_lt_lem_2 x)
end
theorem matrix_linear_eq_zero_lem_508 (h : s ∈ G D ℂ 2) : MatrixLinearNs2814 D.L (1 + ad D.L ℂ s) ∧ (1 + ad D.L ℂ s) * (1 + ad D.L ℂ (-s)) = 1 := by
  have z : ∀ u ∈ G D ℂ 2, ad D.L ℂ u * ad D.L ℂ s = 0 := fun u m => matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, matrix_linear_eq_zero_lem_1064 m (top h v), zero_mulVec]
  refine ⟨fun x => ?_, by rw [matrix_linear_eq_lem_11984, add_mul, mul_add, mul_add, mul_neg (ad D.L ℂ s), z s h]; simp⟩
  rw [add_mulVec, one_mulVec, matrix_linear_eq_lem_7480, add_mul (ad D.L ℂ x), mul_add (ad D.L ℂ (_ *ᵥ _)), z _ (top h x), matrix_linear_eq_lem_4996]
  noncomm_ring
theorem matrix_eq_lem_588 {a : CoreArithmeticNs1920 n ℝ} (h : IsMatrixLinearEqPred634 D μ₀ a) : MatrixLinearNs2814 D.L (matrixMatrixDef_14 a) ∧ matrixMatrixDef_14 a * matrixMatrixDef_14 a⁻¹ = 1 := by
  refine ⟨fun x => ?_, by rw [← core_arithmetic_eq_lem_13686, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
  have k : ∀ u, matrixMatrixDef_14 a * ad D.L ℂ (mvpoly_poly_eq_lem_10 u) = ad D.L ℂ (matrixMatrixDef_14 a *ᵥ mvpoly_poly_eq_lem_10 u) * matrixMatrixDef_14 a := fun u => by
    rw [matrixMatrixDef_14, ← matrix_linear_eq_of_matrix_lem_1158, matrix_eq_lem_400, matrix_eq_lem_400]; exact (core_arithmetic_eq_lem_13686 _ _).symm.trans ((congrArg matrixMatrixDef_14 (h.2.1 u)).trans (core_arithmetic_eq_lem_13686 _ _))
  rw [show x = mvpoly_poly_eq_lem_10 (re ∘ x) + I • mvpoly_poly_eq_lem_10 (im ∘ x) from funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I], mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480,
    matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, k, k]
theorem matrix_linear_exists_lem {a a' : CoreArithmeticNs1920 n ℂ} (h : MatrixLinearNs2814 D.L a ∧ a * a' = 1) (f : IsFrame D μ₀ μ F) (m : a' *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    IsFrame D μ₀ (a' *ᵥ μ) (aᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose a ▸ isUnit_det_of_right_inverse h.2)).trans f.2.2⟩
  change _ * (aᵀ * of F) = -(aᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.1, mulVec_mulVec, h.2, one_mulVec, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem IsConvexMeasureExistsPred2 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : (e.σ μ).1 ∈ absDef_574 g r ∧ (e.σ μ).2 ∈ B.D.X ∧ mvpoly_poly_eq_lem_10 (e.σ μ).2 = I • mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ μ ∧
    OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 = (2 * I) • convexMeasureDef_652 e ℂ μ := have := (e.pt μ _).1 ⟨m, rfl⟩; ⟨this.1.1, this.1.2, this.2⟩
variable (l : coefficientNorm) (M : IsMatrixLinearIffPred110) (MatrixLinearNs2616 : IsDetIffPred6) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include artinGaloisDef_260 h₀ in
theorem card_eq_lem_12 (f : IsFrame D μ₀ μ F) {x} (h : (of F)ᵀ *ᵥ x = 0) : ∃ z, x = ad D.L ℂ μ *ᵥ z + z := by
  obtain ⟨a, s, ha, hs, q⟩ := ((artinGaloisDef_260 n D μ₀ h₀).2.1 μ f.1).2.1
  have i : matrixMatrixDef_14 a * (1 + ad D.L ℂ s) * ((1 + ad D.L ℂ (-s)) * matrixMatrixDef_14 a⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (1 + _), (matrix_linear_eq_zero_lem_508 hs).2, one_mul, (matrix_eq_lem_588 ha).2]
  have k : (ad D.L ℂ μ + 1).rank = (ad D.L ℂ μ₀ + 1).rank := by
    rw [← rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse i), ← rank_mul_eq_right_of_isUnit_det _ (ad D.L ℂ μ₀ + 1)
      (isUnit_det_of_right_inverse i), add_mul, mul_add _ (ad D.L ℂ μ₀), (matrix_eq_lem_588 ha).1.mul (matrix_linear_eq_zero_lem_508 hs).1 μ₀, one_mul, mul_one, q]
    rfl
  have d := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have b := (ad D.L ℂ μ₀ + 1).rank_le_width
  obtain ⟨z, e⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.range (ad D.L ℂ μ + 1).mulVecLin) (S₂ := LinearMap.ker (of F)ᵀ.mulVecLin)
    (by
      rintro _ ⟨z, rfl⟩
      change (of F)ᵀ *ᵥ _ *ᵥ z = 0
      rw [mulVec_mulVec, Matrix.mul_add, show (of F)ᵀ * ad D.L ℂ μ = -(of F)ᵀ by
        rw [← transpose_neg, ← f.2.1, transpose_mul, transpose_transpose], Matrix.mul_one, neg_add_cancel, zero_mulVec]) (by
      rw [← Matrix.rank, rank_transpose, f.2.2, Module.finrank_fin_fun] at d
      rw [← Matrix.rank, k]
      have : matrixLinearDef_510 D μ₀ = n - (ad D.L ℂ μ₀ + 1).rank := rfl
      omega)).ge h
  exact ⟨z, by rw [← e, mulVecLin_apply, add_mulVec, one_mulVec]⟩
include l M MatrixLinearNs2616
theorem matrix_linear_mem_lem_2748 {a} (ha : IsMatrixLinearEqPred634 D μ₀ a) (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : (matrixLinearDef_1370 (e.σ (matrixMatrixDef_14 a *ᵥ μ)).1).map im = (matrixLinearDef_1370 (e.σ μ).1).map im := by
  have k : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, convexMeasureDef_652 e ℝ (ad D.L ℝ (im ∘ ((2 * I) • μ)) *ᵥ (re ∘ ((2 * I) • μ))) = linearRecurrenceDef 0 0 0 ((4 : ℝ) • (matrixLinearDef_1370 (e.σ μ).1).map im) :=
    fun μ m => by
      rw [← core_arithmetic_mem_lem_848 l M MatrixLinearNs2616 (IsConvexMeasureExistsPred2 e m).1, (IsConvexMeasureExistsPred2 e m).2.2.2, ← map_smul, matrix_eq_lem_2294]
      exact congrArg₂ (fun P Q => P * Q - Q * P) (matrix_eq_lem_2812 e imAddGroupHom _).symm (matrix_eq_lem_2812 e reAddGroupHom _).symm
  have z : mvpolyPolyMvpolyDef_106 ℝ e.α *ᵥ (im ∘ ((2 * I) • μ)) = 0 := funext fun i => by
    simpa [mvpoly_poly_eq_lem_10, mvpolyPolyMvpolyDef_106, mulVec, dotProduct, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] using congrArg im (congrFun (IsConvexMeasureExistsPred2 e m).2.2.1 i).symm
  have c : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ ((2 * I) • matrixMatrixDef_14 a *ᵥ μ) = a *ᵥ (f ∘ ((2 * I) • μ)) := fun f => by
    rw [← mulVec_smul]
    generalize (2 * I) • μ = ν
    exact funext fun i => by simp [matrixMatrixDef_14, mulVec, dotProduct, ← real_smul]
  have k' := k _ (ha.2.2.2.le ⟨μ, m, rfl⟩)
  erw [c imLm, c reLm, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 ha.2.1, ha.2.2.1 _ (sub_eq_zero.1 (inj e ?_ ?_)), k μ m] at k'
  · have := congrArg artin_galois_le_lem_2234 k'
    rw [core_arithmetic_eq_lem_17528, core_arithmetic_eq_lem_17528] at this
    exact smul_right_injective _ (by norm_num) this.symm
  · erw [map_sub, map_smul, matrix_mem_lem_236, k μ m, matrix_linear_le_lem_12.2 (by rw [core_arithmetic_eq_lem_17528])]
    simp
  · erw [mulVec_sub, mulVec_smul, matrix_linear_eq_zero_lem_596, matrix_linear_eq_zero_lem_596 e (im ∘ _), z]
    simp [sum_eq_zero_lem_176]
include artinGaloisDef_260 h₀
theorem shift (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (h : s ∈ G D ℂ 2) : let x := e.σ ((1 + ad D.L ℂ s) *ᵥ μ)
    x.2 = (e.σ μ).2 ∧ tau_2 x.1 = tau_2 (e.σ μ).1 ∧ polynomial_rings_eq_lem_2610 x.1 = polynomial_rings_eq_lem_2610 (e.σ μ).1 ∧ matrixLinearDef_1370 x.1 = matrixLinearDef_1370 (e.σ μ).1 + artin_galois_le_lem_2234 (convexMeasureDef_652 e ℂ s) := by
  have d := ((artinGaloisDef_260 n D μ₀ h₀).2.1 μ m).1
  refine ⟨funext fun i => ?_, core_arithmetic_eq_lem_14812 l M MatrixLinearNs2616 (IsConvexMeasureExistsPred2 e m).1 (IsConvexMeasureExistsPred2 e (d s h)).1 ?_⟩
  · have k : ∀ s ∈ G D ℂ 2, ((e.σ ((1 + ad D.L ℂ s) *ᵥ μ)).2 i : ℂ) = (e.σ μ).2 i + I * (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ad D.L ℂ s *ᵥ μ) i := fun s h => by
      have := (IsConvexMeasureExistsPred2 e (d s h)).2.2.1
      conv_rhs at this => rw [add_mulVec, one_mulVec, mulVec_add, smul_add, ← (IsConvexMeasureExistsPred2 e m).2.2.1]
      exact congrFun this i
    have a := congrArg im (k _ ((G D ℂ 2).smul_mem I h))
    conv_rhs at a => rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul]
    have b := congrArg re (k s h)
    simp only [Pi.smul_apply, smul_eq_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] at a b
    linarith
  · rw [← matrix_linear_le_lem_12.1 ((matrix_mem_lem_236 e s).symm.trans ((congrArg _ h).trans (map_smul _ _ _))), (IsConvexMeasureExistsPred2 e (d s h)).2.2.2, (IsConvexMeasureExistsPred2 e m).2.2.2, add_mulVec, one_mulVec,
      map_add, matrix_eq_lem_2294, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
theorem matrix_linear_prop_of_matrix_lem (f : IsFrame D μ₀ μ F) (x : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (c : ℂ) (h : (of F)ᵀ *ᵥ (c • μ₀ + ξ) = 0) :
    let H := OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ₀).1; let X := (2 * I) • convexMeasureDef_652 e ℂ ξ; let y := (e.σ μ).2; let y₁ := (e.σ μ₀).2
    (H + I • 1) * X = 0 ∧ (OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ).1 - I • 1) * (c • (H + I • 1) + X) = 0 ∧
      (B.D.pm y * B.D.pm y₁ + (1 - B.D.pm y) * (1 - B.D.pm y₁)) *ᵥ mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ξ = (c * I) • B.D.pm y *ᵥ mvpoly_poly_eq_lem_10 y₁ := by
  intro H X y y₁
  obtain ⟨z, q⟩ := card_eq_lem_12 artinGaloisDef_260 h₀ f h
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := IsConvexMeasureExistsPred2 e f.1
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := IsConvexMeasureExistsPred2 e (mem_connectedComponentIn h₀)
  obtain ⟨c1, c2⟩ := linear_recurrence_eq_lem_500 (X := X) (core_arithmetic_eq_lem_7212 MatrixLinearNs2616 mvpoly_poly_eq_lem_1986).1 (by
    rw [polynomial_rings_exists_lem_690, smul_mul_assoc, mul_smul_comm _ X, ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← matrix_eq_lem_2294, x, map_neg, smul_neg, smul_neg,
      neg_smul])
  refine ⟨by rw [add_mul, c1, smul_one_mul, neg_smul, neg_add_cancel], linear_recurrence_eq_lem_320 (core_arithmetic_eq_lem_7212 MatrixLinearNs2616 a1).1 (core_arithmetic_eq_lem_7212 MatrixLinearNs2616 mvpoly_poly_eq_lem_1986).1 (det_eq_lem_176 l M MatrixLinearNs2616 a1 mvpoly_poly_eq_lem_1986) c2 ?_, ?_⟩
  · rw [← linear_recurrence_eq_lem_486 (core_arithmetic_eq_lem_7212 MatrixLinearNs2616 a1).1 (convexMeasureDef_652 e ℂ z), polynomial_rings_exists_lem_690, smul_comm, ← map_smul _ c, ← smul_add, ← map_add, q, map_add, matrix_eq_lem_2294]
    congr 2
    rw [polynomial_rings_le_lem_1128, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  · have w : B.D.artinGaloisDef_152 y₁ *ᵥ mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ξ = -I • mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ξ := by
      rw [PolynomialRingsNs280.artinGaloisDef_152, polynomial_rings_eq_lem_3516, matrix_linear_eq_zero_lem_1314, smul_mulVec, ← matrix_linear_eq_zero_lem_596, x, mulVec_neg, smul_neg, neg_smul]
    have p : B.D.pm y₁ *ᵥ mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ξ = mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ ξ := by
      rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w, mulVec_smul, w]
      match_scalars; simp; norm_num
    have p' : I • B.D.pm y *ᵥ mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ (c • μ₀ + ξ) = 0 := by
      rw [q, mulVec_add, matrix_linear_eq_zero_lem_596, ← mulVec_smul, smul_add, ← smul_mulVec, ← matrix_linear_eq_zero_lem_1314, ← a3, mulVec_add, mulVec_mulVec _ (B.D.pm y)]
      erw [(ArtinGaloisNs2422.matrix_linear_eq_lem_12860 a2).2.1]
      rw [smul_mulVec, mulVec_smul, neg_smul, neg_add_cancel]
    rw [smul_eq_zero_iff_right I_ne_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at p'
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm y₁), one_mulVec, p, sub_self, mulVec_zero, add_zero, polynomial_rings_eq_lem_3516,
      mulVec_smul, smul_smul, mul_assoc, I_mul_I, mul_neg_one, neg_smul]
    exact eq_neg_of_add_eq_zero_right p'
theorem combinatorics_graph_exists_of_mvpoly_poly_lem_4 (ch : N.PolynomialRingsMapsNs) (core_arithmetic_eq_lem_4396 : N.IsArtinGaloisExistsPred448) : let R := linear_recurrence_le_lem {z : IsPolynomialRingsEqPred490 n ℂ × MatrixLinearNs718 D μ₀ | IsFrame D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2
    CombinatoricsGraphNs978 R (fun z => (e.σ z.1).1) ∧ ComplexAnalyticNs166 R fun z => B.D.co B.D.y₀ (e.σ z.1).2 := by
  intro R
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := IsConvexMeasureExistsPred2 e (mem_connectedComponentIn h₀)
  have b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (n := matrixLinearDef_510 D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
  obtain ⟨A, hA⟩ := toLin'.surjective ((Submodule.subtype _).comp b.equivFun.symm.toLinearMap)
  have eA : ∀ c, A *ᵥ c = b.equivFun.symm c := LinearMap.congr_fun hA
  have a1 : ∀ c, ad D.L ℂ μ₀ *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => eq_neg_of_add_eq_zero_left (by
    rw [eA]; simpa only [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec] using (b.equivFun.symm c).2)
  have dt := fun y m => (((ch B.D).1 _ polynomial_rings_eq_lem_4406).2 y m).2.2.1
  have u : ∀ z : IsPolynomialRingsEqPred490 n ℂ × MatrixLinearNs718 D μ₀, IsFrame D μ₀ z.1 z.2 → ((of z.2)ᵀ * A).det ≠ 0 := fun z f d => by
    obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 d
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_linear_prop_of_matrix_lem e l M MatrixLinearNs2616 artinGaloisDef_260 h₀ f (a1 c) 0 (by rwa [zero_smul, zero_add, mulVec_mulVec])
    rw [zero_smul, zero_add] at p2
    rw [zero_mul, zero_smul] at core_arithmetic_ne_zero_lem_70
    have := inj e ((smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1 ((det_eq_lem_176 l M MatrixLinearNs2616 (IsConvexMeasureExistsPred2 e f.1).1 mvpoly_poly_eq_lem_1986).mul_right_eq_zero.1
      (by rw [← sub_add_add_cancel (OptimalSubvarieties.matrixLinearDef_1292 _) (OptimalSubvarieties.matrixLinearDef_1292 _) (I • 1), add_mul, p2, p1, add_zero]))) (eq_zero_of_mulVec_eq_zero (dt _ (IsConvexMeasureExistsPred2 e f.1).2.1) core_arithmetic_ne_zero_lem_70)
    exact ne (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ((eA c).symm.trans this)))
  have prod_eq_of_mvpoly_poly_lem_28 : ComplexAnalyticNs166 R fun z => (of z.2)ᵀ := CombinatoricsGraphNs978.IsMatrixDetNeZeroPred8 fun i j => complex_analytic_ne_zero_lem_44 (j, i)
  obtain ⟨η, v⟩ : ∃ η : IsPolynomialRingsEqPred490 n ℂ × MatrixLinearNs718 D μ₀ → IsPolynomialRingsEqPred490 (matrixLinearDef_510 D μ₀) ℂ, ∀ z, IsFrame D μ₀ z.1 z.2 → ((of z.2)ᵀ * A) *ᵥ η z = (of z.2)ᵀ *ᵥ (-μ₀) :=
    ⟨fun z => ((of z.2)ᵀ * A)⁻¹ *ᵥ (of z.2)ᵀ *ᵥ (-μ₀), fun z f => by rw [mulVec_mulVec, mul_nonsing_inv _ (u z f).isUnit, one_mulVec]⟩
  have sum_mem_lem_1598 : ComplexAnalyticNs166 R η := .solve ((IsMatrixLinearLePred76 prod_eq_of_mvpoly_poly_lem_28).mul (IsMatrixLinearLePred76 (.const A))).IsMatrixDetNeZeroPred8 (prod_eq_of_mvpoly_poly_lem_28.matrix_linear_eq_lem_10708 (.const (-μ₀)) toLin'.toLinearMap) fun z f => ⟨u z f, v z f⟩
  have k := fun z (f : IsFrame D μ₀ z.1 z.2) => matrix_linear_prop_of_matrix_lem e l M MatrixLinearNs2616 artinGaloisDef_260 h₀ f (a1 (η z)) 1 (by
    rw [one_smul, mulVec_add, mulVec_mulVec, v z f, mulVec_neg, add_neg_cancel])
  let V := fun z => (OptimalSubvarieties.matrixLinearDef_1292 (e.σ μ₀).1 + I • 1 + (2 * I) • convexMeasureDef_652 e ℂ (A *ᵥ η z)) * matrixDef_106 (e.σ μ₀).1
  have h_step_hyp_58512 : CombinatoricsGraphNs978 R V := (IsMatrixLinearLePred76 ((ComplexAnalyticNs166.const _).add (sum_mem_lem_1598.matrix_linear_prop_of_mvpoly_poly_lem_16 ((2 * I) • convexMeasureDef_652 e ℂ ∘ₗ A.mulVecLin)))).mul (IsMatrixLinearLePred76 (.const _))
  refine ⟨fun i j => ComplexAnalyticNs166.solve (M := fun z => (V z).toRows₂ᵀ) (b := fun z => (V z).toRows₁ i) (η := fun z => (e.σ z.1).1 i)
    (CombinatoricsGraphNs978.IsMatrixDetNeZeroPred8 fun p q => h_step_hyp_58512 (.inr q) p) (.coreArithmeticDef_34 fun p => .convexMeasureDef_16 (h_step_hyp_58512 (.inl i) p)) (fun z f => ?_) (LinearMap.proj j),
    convex_measure_eq_lem_2788 ch core_arithmetic_eq_lem_4396 polynomial_rings_eq_lem_4406 (mem_connectedComponentIn B.D.mem) (fun z f => (IsConvexMeasureExistsPred2 e f.1).2.1)
      (.solve (.const 1) (sum_mem_lem_1598.matrix_linear_prop_of_mvpoly_poly_lem_16 ((mvpolyPolyMvpolyDef_106 ℂ e.α).mulVecLin ∘ₗ A.mulVecLin)) fun z f => ⟨by simp, ?_⟩)⟩
  · exact row MatrixLinearNs2616 (IsConvexMeasureExistsPred2 e f.1).1 mvpoly_poly_eq_lem_1986 (k z f).1 (by simpa only [one_smul] using (k z f).2.1) i
  · have := (k z f).2.2
    rw [one_mul] at this
    rw [one_mulVec, PolynomialRingsNs280.co, ← mulVec_smul, ← this, mulVec_mulVec, nonsing_inv_mul _ (dt _ (IsConvexMeasureExistsPred2 e f.1).2.1).isUnit, one_mulVec]
    rfl
end MixedShimura.MatrixLinearNs746
