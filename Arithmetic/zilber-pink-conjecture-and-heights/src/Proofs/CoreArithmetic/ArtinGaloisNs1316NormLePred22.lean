import Proofs.CombinatoricsGraph.ArtinGaloisNs1316AbelianHeightsNs16
import Proofs.CoreArithmetic.ArtinGaloisNs1316TensorLiouvilleEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs6MvpolyPolyExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
open PureShimura PureShimura.L Matrix Complex Filter Topology
open PureShimura.ComplexAnalyticNs6 (matrix_linear_eq_lem_128 deriv_eq_lem_138)
open PureShimura.MatrixLinearNs826.CoreArithmeticNs1408 (core_arithmetic_eq_lem_176 witt_subspace_exists_lem_2)
variable {D : PolynomialRingsNs280} (K : MatrixLinearNs826.CoreArithmeticNs812 D) (t : Fin K.N → (Fin K.N → ℂ) → ℂ) (e Ψ : CoreArithmeticNs1920 D.n ℂ) (v : Fin K.N → ℂ)

def IsNormLePred22 : Fin K.N → ℂ := ∑ i, convexMeasureDef_96 (matrix_linear_eq_lem_128 t) v ((matrix_linear_eq_lem_128 t v)⁻¹ᵀ i) i
def measurableDef_2 : IsPolynomialRingsEqPred490 D.n ℂ := tensor_liouville_eq_lem K *ᵥ (2 : ℂ) • IsNormLePred22 K t v
def matrixLinearDef_1624 : CoreArithmeticNs1920 D.n ℂ := D.e2 (K.B *ᵥ v) * D.e2 (measurableDef_2 K t v)
def coreArithmeticDef_2804 : CoreArithmeticNs1920 D.n ℂ := D.e2 (-measurableDef_2 K t v) * D.e2 (-(K.B *ᵥ v))
def schemesCurvesDef_666 : MatrixLinearNs2886 D (Fin K.N) := D.e2 (K.B *ᵥ v) * (tensor_liouville_eq_lem K * (matrix_linear_eq_lem_128 t v)ᵀ)
def ArtinGaloisNs516 := SchemesCurvesNs400 K e (matrixLinearDef_1624 K t v) (matrix_linear_eq_lem_128 t v) (matrix_linear_eq_lem_128 t v)⁻¹
def coreArithmeticDef_1510 := matrixDef_442 K e Ψ (matrixLinearDef_1624 K t v) (coreArithmeticDef_2804 K t v) (matrix_linear_eq_lem_128 t v) (matrix_linear_eq_lem_128 t v)⁻¹
def towerBound (r : Fin K.N) := coreArithmeticDef_1510 K t e Ψ v * convexMeasureDef_96 (ArtinGaloisNs516 K t e) v ((matrix_linear_eq_lem_128 t v)⁻¹ᵀ r)
variable {t e Ψ v} {d : Fin K.N → ℂ}
omit K in
theorem core_arithmetic_eq_zero_lem_140 {x : IsPolynomialRingsEqPred490 D.n ℂ} (h : ad D.L ℂ x ^ 3 = 0) : D.e2 x * D.e2 (-x) = 1 := by
  rw [pow_three] at h
  simp only [PolynomialRingsNs280.e2, matrix_linear_eq_lem_11984, pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, h, mul_zero]
  module
theorem linear_recurrence_exists_lem_106 (u : Fin K.N → ℂ) : ad D.L ℂ (tensor_liouville_eq_lem K *ᵥ u) ^ 3 = 0 := mvpoly_poly_coeff_eq_lem_76 fun a b => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact congrArg _ (ComplexAnalyticNs6.WittSubspaceNs1056.complexAnalyticDef_128 (E := (D.artinGaloisDef_152 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (ComplexAnalyticNs6.WittSubspaceNs1056.convexMeasureDef_696 D.mem)
    (ComplexAnalyticNs6.WittSubspaceNs1056.shift (matrix_linear_eq_lem_1864 K u)) b)
theorem core_arithmetic_eq_zero_lem_200 (u : Fin K.N → ℂ) : ad D.L ℂ (tensor_liouville_eq_lem K *ᵥ u) * tensor_liouville_eq_lem K = 0 ∧ K.A * ad D.L ℂ (tensor_liouville_eq_lem K *ᵥ u) = 0 := by
  have a : ad D.L ℂ (tensor_liouville_eq_lem K *ᵥ u) * tensor_liouville_eq_lem K = 0 := by
    have := matrix_eq_lem_1374 (CombinatoricsGraphNs1064.P.matrixLinearDef_184 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (matrix_linear_eq_lem_1864 K u)) (tensor_liouville_eq_lem K)
    rwa [matrix_eq_lem_1466, Matrix.zero_mul] at this
  refine ⟨a, ?_⟩
  rw [← matrix_eq_lem_2918, Matrix.mul_assoc, ← neg_neg (matrix_linear_mem_lem_2370 D.L ℂ * _), ← matrix_linear_eq_lem_290, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, a]
  simp
theorem core_arithmetic_eq_lem_19466 : matrixLinearDef_1624 K t v * tensor_liouville_eq_lem K = D.e2 (K.B *ᵥ v) * tensor_liouville_eq_lem K ∧ K.A * coreArithmeticDef_2804 K t v = K.A * D.e2 (-(K.B *ᵥ v)) := by
  obtain ⟨a, b⟩ := core_arithmetic_eq_zero_lem_200 K ((2 : ℂ) • IsNormLePred22 K t v)
  refine ⟨?_, ?_⟩
  · rw [matrixLinearDef_1624, Matrix.mul_assoc]; congr 1
    simp only [PolynomialRingsNs280.e2, measurableDef_2, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, a, Matrix.mul_zero, smul_zero, add_zero]
  · rw [coreArithmeticDef_2804, ← Matrix.mul_assoc]; congr 1
    simp only [PolynomialRingsNs280.e2, measurableDef_2, sq, matrix_linear_eq_lem_11984, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, neg_mul_neg, Matrix.mul_neg, matrix_eq_lem_1374 b, b,
      Matrix.zero_mul, smul_zero, add_zero, neg_zero]
theorem matrix_exists_lem_280 : CombinatoricsGraphNs324 (fun w => ad D.L ℂ (K.B *ᵥ w)) v ∧ convexMeasureDef_96 (fun w => ad D.L ℂ (K.B *ᵥ w)) v d = ad D.L ℂ (K.B *ᵥ d) := by
  have h := fun i j => (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp ((matrixDef_478 D.L ℂ).comp K.B.mulVecLin))).hasFDerivAt
    (x := v)
  exact ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => congrArg (· d) (h i j).fderiv⟩
theorem matrixDef_2 {f : (Fin K.N → ℂ) → Fin K.N → ℂ} (polynomial_rings_prop_lem_664 : DifferentiableAt ℂ f v) (dt : ∀ b, DifferentiableAt ℂ (t b) (f v))
    (i : ∀ᶠ w in 𝓝 v, ∀ b, t b (f w) = t b w) (n : (matrix_linear_eq_lem_128 t v).det ≠ 0) (n' : (matrix_linear_eq_lem_128 t (f v)).det ≠ 0) {ι : Type} {z : CoreArithmeticNs1920 D.n ℂ}
    {A : (Fin K.N → ℂ) → MatrixLinearNs2886 D ι} (a : CombinatoricsGraphNs324 A v) (a' : CombinatoricsGraphNs324 A (f v)) (h : ∀ᶠ w in 𝓝 v, A (f w) = z * A w) (r : Fin K.N) :
    convexMeasureDef_96 A (f v) ((matrix_linear_eq_lem_128 t (f v))⁻¹ᵀ r) = z * convexMeasureDef_96 A v ((matrix_linear_eq_lem_128 t v)⁻¹ᵀ r) := by
  have c : matrix_linear_eq_lem_128 t (f v) *ᵥ fderiv ℂ f v ((matrix_linear_eq_lem_128 t v)⁻¹ᵀ r) = matrix_linear_eq_lem_128 t v *ᵥ (matrix_linear_eq_lem_128 t v)⁻¹ᵀ r := funext fun b => by
    rw [← deriv_eq_lem_138, ← deriv_eq_lem_138, ← EventuallyEq.fderiv_eq (f₁ := fun w => t b (f w)) (i.mono fun w k => k b), fderiv_fun_comp v (dt b) polynomial_rings_prop_lem_664]
    rfl
  have c' := congrArg ((matrix_linear_eq_lem_128 t (f v))⁻¹ *ᵥ ·) c
  simp only [← suppSumDef, mul_nonsing_inv _ n.isUnit, mul_one] at c'
  rw [mulVec_mulVec, nonsing_inv_mul _ n'.isUnit, one_mulVec] at c'
  rw [← c', ← deriv_eq_of_diff_matrix_lem_4 a' polynomial_rings_prop_lem_664, complex_analytic_eq_of_matrix_lem_34 h, ((CombinatoricsGraphNs324.const z).mul a).2, matrix_eq_zero_lem_218, Matrix.zero_mul, zero_add]
variable (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448)
include artinGaloisDef_260
theorem tensor_liouville_eq_lem_22 : MatrixLinearNs2814 D.L (D.e2 (K.B *ᵥ v)) ∧ D.e2 (K.B *ᵥ v) * D.e2 (-(K.B *ᵥ v)) = 1 :=
  ⟨((artinGaloisDef_260 D).1 _ (witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K v))).2, core_arithmetic_eq_zero_lem_140 (witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K v))⟩
theorem IsConvexMeasureExistsPred2 (m : CoreArithmeticNs2922 e Ψ) (n : (matrix_linear_eq_lem_128 t v).det ≠ 0) : ArtinGaloisNs1088 e (matrixLinearDef_1624 K t v) (coreArithmeticDef_2804 K t v) (matrix_linear_eq_lem_128 t v) (matrix_linear_eq_lem_128 t v)⁻¹ := by
  have a := m.e2 (x := K.B *ᵥ v) (by rw [mulVec_mulVec, (m.tensor_liouville_eq_lem K).2.1, zero_mulVec])
  have b := m.e2 (x := measurableDef_2 K t v) (by rw [measurableDef_2, mulVec_mulVec, (m.tensor_liouville_eq_lem K).1, zero_mulVec])
  exact ⟨(tensor_liouville_eq_lem_22 K artinGaloisDef_260).1.mul ((artinGaloisDef_260 D).1 _ (linear_recurrence_exists_lem_106 K _)).2, by
    rw [matrixLinearDef_1624, coreArithmeticDef_2804, mul_assoc, matrix_eq_lem_1374 (core_arithmetic_eq_zero_lem_140 (x := measurableDef_2 K t v) (linear_recurrence_exists_lem_106 K _)), one_mul, (tensor_liouville_eq_lem_22 K artinGaloisDef_260).2], nonsing_inv_mul _ n.isUnit,
    by rw [matrixLinearDef_1624, matrix_eq_lem_1374 a.1, b.1], by rw [matrixLinearDef_1624, mul_assoc, b.2, a.2]⟩
theorem IsConvexMeasureEqPred148 : CombinatoricsGraphNs324 (fun w => D.e2 (K.B *ᵥ w)) v ∧ convexMeasureDef_96 (fun w => D.e2 (K.B *ᵥ w)) v d = D.e2 (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
  have c : ad D.L ℂ (K.B *ᵥ d) * ad D.L ℂ (K.B *ᵥ v) = ad D.L ℂ (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
    rw [← sub_eq_zero, ← matrix_linear_eq_lem_4996, MatrixLinearNs826.CoreArithmeticNs1408.abelian_heights_eq_of_ideal_prime_lem (core_arithmetic_eq_lem_176 K _) (core_arithmetic_eq_lem_176 K _), sum_eq_zero_lem_176]
  have z := MatrixLinearNs826.CoreArithmeticNs1408.det_eq_lem_342 c (witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)) (by rw [← matrix_linear_eq_lem_7480, ← mulVec_add, witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)])
    (by rw [← matrix_linear_eq_lem_7996, ← mulVec_sub, witt_subspace_exists_lem_2 artinGaloisDef_260 (core_arithmetic_eq_lem_176 K _)])
  obtain ⟨a, a'⟩ := matrix_exists_lem_280 K (v := v) (d := d)
  obtain ⟨b, b'⟩ := a.mul a (d := d)
  have h := fun i j => (((a i j).hasFDerivAt.const_add ((1 : CoreArithmeticNs1920 D.n ℂ) i j)).fun_add ((b i j).hasFDerivAt.const_mul (2 : ℂ)⁻¹))
  simp only [PolynomialRingsNs280.e2, sq]
  refine ⟨fun i j => (h i j).differentiableAt, Eq.trans (b := convexMeasureDef_96 (fun w => ad D.L ℂ (K.B *ᵥ w)) v d + (2 : ℂ)⁻¹ •
    convexMeasureDef_96 (fun w => ad D.L ℂ (K.B *ᵥ w) * ad D.L ℂ (K.B *ᵥ w)) v d) (Matrix.ext fun i j => congrArg (· d) (h i j).fderiv) ?_⟩
  rw [b', a', c, add_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc, z]
  module
theorem core_arithmetic_eq_lem_10620 (a : CombinatoricsGraphNs324 (matrix_linear_eq_lem_128 t) v) : CombinatoricsGraphNs324 (schemesCurvesDef_666 K t) v ∧ convexMeasureDef_96 (schemesCurvesDef_666 K t) v d =
    D.e2 (K.B *ᵥ v) * (ad D.L ℂ (K.B *ᵥ d) * (tensor_liouville_eq_lem K * (matrix_linear_eq_lem_128 t v)ᵀ) + tensor_liouville_eq_lem K * (convexMeasureDef_96 (matrix_linear_eq_lem_128 t) v d)ᵀ) := by
  obtain ⟨b, b'⟩ := (CombinatoricsGraphNs324.const (tensor_liouville_eq_lem K)).mul (B := fun w => (matrix_linear_eq_lem_128 t w)ᵀ) (d := d) fun i j => a j i
  obtain ⟨c, c'⟩ := (IsConvexMeasureEqPred148 K artinGaloisDef_260 (d := d)).1.mul b (d := d)
  refine ⟨c, c'.trans ?_⟩
  rw [b', (IsConvexMeasureEqPred148 K artinGaloisDef_260).2, matrix_eq_zero_lem_218, Matrix.zero_mul, zero_add, Matrix.mul_add, Matrix.mul_assoc]; rfl
theorem convex_measure_eq_lem_28 (a : CombinatoricsGraphNs324 (matrix_linear_eq_lem_128 t) v) (n : (matrix_linear_eq_lem_128 t v).det ≠ 0) :
    matrixLinearDef_1624 K t v *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = (-2 * I) • ∑ i, (convexMeasureDef_96 (schemesCurvesDef_666 K t) v ((matrix_linear_eq_lem_128 t v)⁻¹ᵀ i))ᵀ i := by
  have b : ∑ i, (convexMeasureDef_96 (schemesCurvesDef_666 K t) v ((matrix_linear_eq_lem_128 t v)⁻¹ᵀ i))ᵀ i = D.e2 (K.B *ᵥ v) *ᵥ ((I / 2) • mvpoly_poly_eq_lem_10 D.y₀ + tensor_liouville_eq_lem K *ᵥ IsNormLePred22 K t v) := by
    rw [← sum_eq_zero_lem_224 K (nonsing_inv_mul _ n.isUnit), IsNormLePred22, mulVec_sum, ← Finset.sum_add_distrib, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(core_arithmetic_eq_lem_10620 K artinGaloisDef_260 a).2]; rfl
  have c : ad D.L ℂ (measurableDef_2 K t v) *ᵥ mvpoly_poly_eq_lem_10 D.y₀ = -I • measurableDef_2 K t v := by rw [matrix_eq_lem_1910, neg_smul]; exact congrArg _ (matrix_linear_eq_lem_1864 K _)
  rw [b, matrixLinearDef_1624, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  rw [PolynomialRingsNs280.e2, sq, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, c, mulVec_smul, matrix_linear_eq_zero_lem_986, measurableDef_2, mulVec_smul]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem core_arithmetic_eq_lem_778 : (schemesCurvesDef_666 K t v)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_eq_lem_128 t v * (K.A * D.e2 (-(K.B *ᵥ v))) := by
  have := congrArg (· * D.e2 (-(K.B *ᵥ v))) ((tensor_liouville_eq_lem_22 K artinGaloisDef_260 (v := v)).1.matrix_linear_mem_lem_2370 (tensor_liouville_eq_lem_22 K artinGaloisDef_260).2)
  simp only [mul_assoc, (tensor_liouville_eq_lem_22 K artinGaloisDef_260).2, mul_one] at this
  simp only [schemesCurvesDef_666, transpose_mul, transpose_transpose, Matrix.mul_assoc, this, matrix_eq_lem_1374 (matrix_eq_lem_2918 K)]
variable (ch : N.PolynomialRingsMapsNs)
include ch
theorem convexMeasureDef_370 {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) (x : IsPolynomialRingsEqPred490 D.n ℂ) : (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x ↔ ∃ u, matrixLinearDef_1624 K t (K.cd y) *ᵥ tensor_liouville_eq_lem K *ᵥ u = x) ∧
    (D.pm y *ᵥ x = 0 ↔ K.A *ᵥ coreArithmeticDef_2804 K t (K.cd y) *ᵥ x = 0) := by
  have i := (tensor_liouville_eq_lem_22 K artinGaloisDef_260 (v := K.cd y)).2
  have m := CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy
  have c := (MatrixLinearNs826.CoreArithmeticNs1408.matrix_linear_prop_of_matrix_lem (RingHom.id ℂ) CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (CombinatoricsGraphNs1064.P.artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).1 m (D.e2 (-D.co D.y₀ y) *ᵥ x)).1
  simp only [mulVec_mulVec _ (matrixLinearDef_1624 K t _), mulVec_mulVec _ K.A, core_arithmetic_eq_lem_19466 K]
  rw [(K.bij.2 y hy).2.2] at i ⊢
  refine ⟨⟨fun h => ⟨(K.Bᵀ * matrix_linear_mem_lem_2370 D.L ℂ) *ᵥ ((CombinatoricsGraphNs1064.P.E D y)⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem y) *ᵥ x, ?_⟩, fun ⟨u, h⟩ => ?_⟩, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, matrix_eq_lem_310, mulVec_mulVec, mul_assoc, m.b, matrix_eq_lem_1374 (mul_nonsing_inv _ m.u), one_mul, h]
  · rw [← h, ← matrix_eq_lem_1466, ← Matrix.mul_assoc, mulVec_mulVec, matrix_eq_lem_1374 m.a]
  · rw [RingHom.coe_id, Function.id_comp, mulVec_mulVec x (CombinatoricsGraphNs1064.P.E D y), i, one_mulVec] at c
    rw [← c, ← mulVec_mulVec]
    exact ⟨fun h => by rw [← matrix_eq_lem_2438, ← mulVec_mulVec, h, mulVec_zero], fun h => by rw [← K.matrixLinearDef_184.2, ← mulVec_mulVec, h, mulVec_zero]⟩
omit ch in
theorem core_arithmetic_eq_lem_13958 (artinGaloisDef_132 : MatrixLinearNs826.IsArtinGaloisEqPred1432) {τ : Fin K.N → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {γ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ γ) (i : ∀ b, ∀ x ∈ D.X, τ b (arithmeticAction γ x) = τ b x)
    (core_arithmetic_eq_lem_15176 : v ∈ K.Ω) (a : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) v)
    (a' : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) (K.cd (arithmeticAction γ (K.pt v)))) :
    schemesCurvesDef_666 K (fun b w => τ b (K.pt w)) (K.cd (arithmeticAction γ (K.pt v))) = CombinatoricsGraphNs1064.IsAbsPropPred2 D γ * schemesCurvesDef_666 K (fun b w => τ b (K.pt w)) v := by
  obtain ⟨matrix_linear_mem_lem_1776, -, matrix_linear_mem_lem_616⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_812 g
  obtain ⟨hy, ev⟩ := K.bij.1 v core_arithmetic_eq_lem_15176
  have hy' := (matrix_linear_mem_lem_616 _ hy).1
  have u := mul_nonsing_inv _ matrix_linear_mem_lem_1776.1
  have k : (schemesCurvesDef_666 K (fun b w => τ b (K.pt w)) (K.cd (arithmeticAction γ (K.pt v))))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * CombinatoricsGraphNs1064.IsAbsPropPred2 D γ =
      (schemesCurvesDef_666 K (fun b w => τ b (K.pt w)) v)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ := by
    rw [core_arithmetic_eq_lem_778 K artinGaloisDef_260, core_arithmetic_eq_lem_778 K artinGaloisDef_260]
    refine Matrix.ext_iff_mulVec.2 fun x => funext fun b => ?_
    have c := ((artinGaloisDef_132 D K _ matrix_linear_mem_lem_1776 _ hy _ (matrix_linear_mem_lem_616 _ hy)).2.2.2 0 (τ b) ((MatrixLinearNs826.CoreArithmeticNs1408.core_arithmetic_iff_lem_150 K hy').2 (a' b))).2 x
    have q : (fun w => MatrixLinearNs826.diff_on_diff_eq_lem_22 D (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) 0 (τ b) (K.pt w)) =ᶠ[𝓝 v] fun w => τ b (K.pt w) := by
      filter_upwards [K.op.1.mem_nhds core_arithmetic_eq_lem_15176] with w hw
      have hx := (K.bij.1 w hw).1
      rw [MatrixLinearNs826.diff_on_diff_eq_lem_22, (artinGaloisDef_132 D K _ matrix_linear_mem_lem_1776 _ hx _ (matrix_linear_mem_lem_616 _ hx)).1, i b _ hx, pow_zero, div_one]
    rw [MatrixLinearNs826.CoreArithmeticNs1408.deriv_eq_of_diff_lem_42 K hy (by rw [ev]; exact ((a b).congr q.symm).differentiableAt), ev, q.fderiv_eq, Nat.cast_zero, zero_mul, zero_mul, sub_zero, MatrixLinearNs826.diff_on_diff_eq_lem_22,
      (artinGaloisDef_132 D K _ matrix_linear_mem_lem_1776 _ hy _ (matrix_linear_mem_lem_616 _ hy)).1, MatrixLinearNs826.CoreArithmeticNs1408.deriv_eq_of_diff_lem_42 K hy' (a' b).differentiableAt] at c
    simp only [← mulVec_mulVec, ← deriv_eq_lem_138]
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, div_one] at c
    exact c.symm
  replace k := k.trans (congrArg (_ * ·) (MatrixLinearNs2814.matrix_linear_mem_lem_2370 matrix_linear_mem_lem_1776.2 u).symm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul] at k
  have := congrArg (fun X : Matrix (Fin K.N) (Fin D.n) ℂ => X * ((CombinatoricsGraphNs1064.IsAbsPropPred2 D γ)⁻¹ * (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹)) k
  simp only [Matrix.mul_assoc, matrix_eq_lem_1374 u, one_mul, linear_recurrence_eq_lem_486, Matrix.mul_one] at this
  exact transpose_injective this

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
