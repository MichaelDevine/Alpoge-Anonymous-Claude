import Proofs.PolynomialRings.PolynomialRingsNs1194CoreArithmeticNs2564
import Proofs.ComplexAnalytic.ComplexAnalyticNs104CoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinear406

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1194.PolynomialRingsNs2342
open Matrix Complex PureShimura PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs104 PolynomialRingsNs120
open scoped ComplexOrder MatrixOrder
variable {D : PolynomialRingsNs280} {y y₁ : IsPolynomialRingsEqPred490 D.n ℝ} {u v : IsPolynomialRingsEqPred490 D.n ℂ} {s t : ℂ}

theorem det_le_lem_16 (u v : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_2 D u v = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ v := toBilin'_apply' _ _ _
theorem sumDef_80 (u v : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_2 D u v = matrixLinearDef_2 D v u := by rw [det_le_lem_16, det_le_lem_16, L.matrix_linear_eq_lem_2948]
theorem linear_recurrence_eq_lem_476 (h : ∀ u, matrixLinearDef_2 D u v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (L.det_ne_zero_lem_14 D.mem) (funext fun i => by
  simpa [det_le_lem_16] using h (Pi.single i 1))
theorem polynomialRingsDef_692 (a x : IsPolynomialRingsEqPred490 D.n ℂ) : star (ad D.L ℂ a *ᵥ x) = ad D.L ℂ (star a) *ᵥ star x := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem matrix_linear_eq_of_mvpoly_poly_lem_4 (y : IsPolynomialRingsEqPred490 D.n ℝ) : star (mvpoly_poly_eq_lem_10 y) = mvpoly_poly_eq_lem_10 y := funext fun _ => conj_ofReal _
theorem sum_eq_lem_62 (u v : IsPolynomialRingsEqPred490 D.n ℂ) : (matrixLinearDef_2 D (star u) (star v)).re = (matrixLinearDef_2 D u v).re := by
  rw [← conj_re (matrixLinearDef_2 D u v)]; simp [det_le_lem_16, matrix_linear_mem_lem_2370, mulVec, dotProduct]
theorem polynomial_rings_eq_lem_2330 (h : D.artinGaloisDef_152 y *ᵥ u = s • u) : D.artinGaloisDef_152 y *ᵥ star u = star s • star u := by
  rw [← star_smul, ← h, PolynomialRingsNs280.artinGaloisDef_152, polynomialRingsDef_692, matrix_linear_eq_of_mvpoly_poly_lem_4]
theorem matrix_linear_eq_zero_lem_1342 (h : D.artinGaloisDef_152 y *ᵥ u = s • u) (k : D.artinGaloisDef_152 y *ᵥ v = t • v) (n : s + t ≠ 0) : matrixLinearDef_2 D u v = 0 := by
  have := complex_analytic_eq_lem_522 (D := D) (mvpoly_poly_eq_lem_10 y) u v
  rw [show ad D.L ℂ _ *ᵥ u = _ from h, show ad D.L ℂ _ *ᵥ v = _ from k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left n
theorem polynomial_rings_eq_of_matrix_lem_166 (y : IsPolynomialRingsEqPred490 D.n ℝ) : (D.exp_norm_exists_lem_6 y).map ofReal = -(matrix_linear_mem_lem_2370 D.L ℂ * (1 + (D.artinGaloisDef_152 y * D.artinGaloisDef_152 y + D.artinGaloisDef_152 y * D.artinGaloisDef_152 y))) := by
  rw [PolynomialRingsNs280.exp_norm_exists_lem_6, two_smul, L.matrix_linear_mem_lem_940, PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_994, sq]
  show ofRealHom.mapMatrix _ = _
  simp only [map_neg, map_mul, map_add, map_one]
  rfl
theorem matrix_linear_mem_of_norm_lem_8 (y : IsPolynomialRingsEqPred490 D.n ℝ) (u v : IsPolynomialRingsEqPred490 D.n ℂ) : u ⬝ᵥ (D.exp_norm_exists_lem_6 y).map ofReal *ᵥ v =
    -matrixLinearDef_2 D u (v + (D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ v + D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ v)) := by
  simp only [polynomial_rings_eq_of_matrix_lem_166, det_le_lem_16, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec]
theorem nat_deg_exists_lem_2 (h : y ∈ D.X) (e : D.artinGaloisDef_152 y *ᵥ v = s • v) (i : s * s = -1) : matrixLinearDef_38 D y v = (matrixLinearDef_2 D (star v) v).re ∧ 0 ≤ (matrixLinearDef_2 D (star v) v).re := by
  have a : matrixLinearDef_38 D y v = (matrixLinearDef_2 D (star v) v).re := by
    rw [matrixLinearDef_38, matrix_linear_mem_of_norm_lem_8, e, mulVec_smul, e, smul_smul, i]; simp
  exact ⟨a, a ▸ (le_def.1 ((L.artin_galois_lt_lem_414 (core_arithmetic_mem_lem_1270 h).2).posSemidef.dotProduct_mulVec_nonneg v)).1⟩
variable (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244)
include hc ce
theorem matrixDef_10 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) (e : D.artinGaloisDef_152 y₁ *ᵥ v = I • v) :
    D.artinGaloisDef_152 y *ᵥ D.e2 (D.co y₁ y) *ᵥ v = I • D.e2 (D.co y₁ y) *ᵥ v := by
  obtain ⟨r1, r⟩ := rel hc ce h₁ h
  have s := shift r1
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ v = 0 :=
    complexAnalyticDef_128 (E := (D.artinGaloisDef_152 y₁).mulVecLin) (W := (ad D.L ℂ (D.co y₁ y)).mulVecLin) artinGaloisDef_232 (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 h₁)) s v
  have e : ad D.L ℂ (mvpoly_poly_eq_lem_10 y₁) *ᵥ v = I • v := e
  refine linear_recurrence_eq_lem_486 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 h)) (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, L.matrix_linear_eq_lem_7996, L.matrix_linear_eq_lem_7480, L.matrix_linear_eq_zero_lem_1314, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.artinGaloisDef_152 y *ᵥ _)) ?_
  simp only [PolynomialRingsNs280.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module
theorem matrix_linear_le_lem_1132 (h : y ∈ D.X) (h₁ : y₁ ∈ D.X) (e : IsPolynomialRingsEqPred490 D.n ℂ) : matrixLinearDef_38 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ matrixLinearDef_38 D y (D.pm y *ᵥ e) := by
  obtain ⟨β, hβ, -, x⟩ := matrix_linear_eq_of_matrix_lem_4 hc ce h₁ h
  have r := (rel hc ce h₁ h).1
  have abelianHeightsDef_260 := core_arithmetic_eq_lem_19226 (core_arithmetic_mem_lem_1270 h₁) (D.e2 (-D.co y₁ y) *ᵥ e)
  have mvpoly_poly_eq_lem_1986 := polynomial_rings_eq_lem_2330 abelianHeightsDef_260
  have u1 := core_arithmetic_eq_lem_19226 (core_arithmetic_mem_lem_1270 h) e
  have h_step_hyp_15034 : star (-I) = I := by simp
  have h_step_hyp_31546 : star I = -I := by simp
  rw [h_step_hyp_15034] at mvpoly_poly_eq_lem_1986
  have WittSubspaceNs1172 := matrixDef_10 hc ce h₁ h mvpoly_poly_eq_lem_1986
  have n : matrixLinearDef_2 D (D.e2 (D.co y₁ y) *ᵥ star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y *ᵥ e) =
      matrixLinearDef_2 D (star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) := by
    rw [complex_analytic_eq_lem_216 y, matrix_linear_mem_lem_1780 WittSubspaceNs1172, complex_analytic_eq_lem_216 y₁, matrix_linear_mem_lem_1780 mvpoly_poly_eq_lem_1986]
    generalize star (D.pm y₁ *ᵥ _) = b
    simp only [PolynomialRingsNs280.e2, L.matrix_linear_eq_lem_11984, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mul_neg, neg_mulVec, ← mulVec_mulVec, map_add, map_smul,
      map_neg, complex_analytic_eq_lem_522, neg_neg, LinearMap.add_apply, LinearMap.smul_apply]
  have a : ad D.L ℂ (mvpoly_poly_eq_lem_10 β) = (2 : ℂ)⁻¹ • (ad D.L ℂ (D.co y₁ y) + ad D.L ℂ (star (D.co y₁ y))) := by
    rw [← L.matrix_linear_eq_lem_7480, ← L.matrix_linear_eq_zero_lem_1314, x, Lie.IsMvpolyPolyMvpolyLePred2, star_add, star_smul, matrix_linear_eq_of_mvpoly_poly_lem_4, matrix_linear_eq_of_mvpoly_poly_lem_4, h_step_hyp_31546]
    exact congrArg _ (by module)
  rw [(nat_deg_exists_lem_2 h₁ abelianHeightsDef_260 artinGaloisDef_232).1, (nat_deg_exists_lem_2 h u1 artinGaloisDef_232).1]
  generalize D.pm y₁ *ᵥ _ = w, D.pm y *ᵥ e = u at *
  generalize D.co y₁ y = ξ at *
  obtain ⟨k, hk⟩ : ∃ k, ad D.L ℂ ξ *ᵥ star w = k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ k = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (2 : ℂ)⁻¹ • ad D.L ℂ (star ξ) *ᵥ k = d := ⟨_, rfl⟩
  have linear_recurrence_eq_lem_486 : D.artinGaloisDef_152 y₁ *ᵥ k = (0 : ℂ) • k := by
    rw [← hk, PolynomialRingsNs280.artinGaloisDef_152, shift r, show ad D.L ℂ _ *ᵥ star w = _ from mvpoly_poly_eq_lem_1986, mulVec_smul]; module
  have c1 : D.artinGaloisDef_152 y₁ *ᵥ c = -I • c := by
    rw [← hc, mulVec_smul, PolynomialRingsNs280.artinGaloisDef_152, shift r, show ad D.L ℂ _ *ᵥ k = _ from linear_recurrence_eq_lem_486, mulVec_smul]; module
  have d1 : D.artinGaloisDef_152 y₁ *ᵥ d = I • d := by
    rw [← hd, mulVec_smul, PolynomialRingsNs280.artinGaloisDef_152, shift (polynomial_rings_eq_lem_2330 r), show ad D.L ℂ _ *ᵥ k = _ from linear_recurrence_eq_lem_486, mulVec_smul, h_step_hyp_15034]; module
  have B : D.e2 ξ *ᵥ star w = star w + k + c := by
    rw [PolynomialRingsNs280.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hk, hc]
  have abelian_heights_le_lem_112 : ad D.L ℂ (mvpoly_poly_eq_lem_10 β) *ᵥ k = c + d := by rw [a, smul_mulVec, add_mulVec, smul_add, hc, hd]
  have p1 := (le_def.1 ((L.artin_galois_lt_lem_414 hβ.2).posSemidef.dotProduct_mulVec_nonneg k)).1
  have linear_recurrence_eq_lem_500 : ∀ z, matrixLinearDef_2 D (star k) (D.artinGaloisDef_152 y₁ *ᵥ z) = 0 := fun z => by
    rw [PolynomialRingsNs280.artinGaloisDef_152, complex_analytic_eq_lem_522, show ad D.L ℂ _ *ᵥ star k = _ from polynomial_rings_eq_lem_2330 linear_recurrence_eq_lem_486]; simp
  rw [show (Lie.matrixMatrixDef_250 D.L y₁ * (1 - ad D.L ℝ β ^ 2) : CoreArithmeticNs1920 D.n ℝ).map ofReal = (D.exp_norm_exists_lem_6 y₁).map ofReal * (1 - ad D.L ℂ (mvpoly_poly_eq_lem_10 β) * ad D.L ℂ (mvpoly_poly_eq_lem_10 β)) by
    rw [matrix_eq_lem_994, sq]
    show ofRealHom.mapMatrix _ = _
    simp only [map_sub, map_mul, map_one]
    rfl, ← mulVec_mulVec, matrix_linear_mem_of_norm_lem_8, map_add, map_add, linear_recurrence_eq_lem_500, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, complex_analytic_eq_lem_522, abelian_heights_le_lem_112, ← matrix_linear_eq_of_mvpoly_poly_lem_4 β, ← polynomialRingsDef_692, abelian_heights_le_lem_112] at p1
  have SchemesCurvesNs650 := polynomial_rings_eq_lem_2330 WittSubspaceNs1172
  rw [h_step_hyp_31546] at SchemesCurvesNs650
  have p2 := (nat_deg_exists_lem_2 h (v := u - star (D.e2 ξ *ᵥ star w)) (by rw [mulVec_sub, u1, SchemesCurvesNs650, smul_sub]) artinGaloisDef_232).2
  have core_arithmetic_ne_zero_lem_70 := (nat_deg_exists_lem_2 h₁ d1 I_mul_I).2
  have q := sum_eq_lem_62 u (D.e2 ξ *ᵥ star w)
  rw [sumDef_80 u, n] at q
  rw [star_sub, star_star, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, n, sub_re, sub_re, sub_re, q,
    sumDef_80 (D.e2 ξ *ᵥ star w), B] at p2
  have core_arithmetic_le_lem_4728 : I + I ≠ 0 := by simp [← two_mul]
  have core_arithmetic_le_lem_2850 : -I + -I ≠ 0 := by simp [← two_mul]
  simp only [star_add, star_star, map_add, LinearMap.add_apply, sumDef_80 w (star w), matrix_linear_eq_zero_lem_1342 abelianHeightsDef_260 linear_recurrence_eq_lem_486 (by simp), matrix_linear_eq_zero_lem_1342 abelianHeightsDef_260 c1 core_arithmetic_le_lem_2850, matrix_linear_eq_zero_lem_1342 (polynomial_rings_eq_lem_2330 linear_recurrence_eq_lem_486) mvpoly_poly_eq_lem_1986 (by simp),
    matrix_linear_eq_zero_lem_1342 (polynomial_rings_eq_lem_2330 linear_recurrence_eq_lem_486) c1 (by simp), matrix_linear_eq_zero_lem_1342 (polynomial_rings_eq_lem_2330 c1) mvpoly_poly_eq_lem_1986 (h_step_hyp_15034.symm ▸ core_arithmetic_le_lem_4728), matrix_linear_eq_zero_lem_1342 (polynomial_rings_eq_lem_2330 c1) linear_recurrence_eq_lem_486 (by simp), matrix_linear_eq_zero_lem_1342 (polynomial_rings_eq_lem_2330 c1) d1 (h_step_hyp_15034.symm ▸ core_arithmetic_le_lem_4728),
    matrix_linear_eq_zero_lem_1342 (polynomial_rings_eq_lem_2330 d1) c1 (h_step_hyp_31546.symm ▸ core_arithmetic_le_lem_2850), add_re, sub_re, neg_re, zero_re] at p1 p2
  linarith
theorem matrix_linear_exists_lem_1406 : AbsStruct106 := fun D y h y₁ h₁ e => by
  have := nat_deg_exists_lem_2 h (core_arithmetic_eq_lem_19226 (core_arithmetic_mem_lem_1270 h) e) artinGaloisDef_232
  linarith [matrix_linear_le_lem_1132 hc ce h h₁ e, this.1, this.2]

omit hc ce in
theorem MatrixLinearSizeNs {n : ℕ} {Q W Z : CoreArithmeticNs1920 n ℂ} (q : Q.PosDef) (e : Zᴴ * Q * Z = Q * W) (t : W.trace = 0) : Z = 0 := by
  obtain ⟨B, b, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 q.isStrictlyPositive
  obtain ⟨B', mvpoly_poly_eq_lem_1986⟩ := b.exists_right_inv
  have polynomial_rings_eq_lem_4406 := mul_eq_one_comm.1 mvpoly_poly_eq_lem_1986
  have polynomial_rings_eq_lem_3516 : B'ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, mvpoly_poly_eq_lem_1986, conjTranspose_one]
  rw [star_eq_conjTranspose] at e
  have : B * Z * B' = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [conjTranspose_mul, conjTranspose_mul, show B'ᴴ * (Zᴴ * Bᴴ) * (B * Z * B') = B * W * B' by
      linear_combination (norm := noncomm_ring) B'ᴴ * e * B' + polynomial_rings_eq_lem_3516 * B * W * B', trace_mul_comm, ← mul_assoc, polynomial_rings_eq_lem_4406, one_mul, t])
  linear_combination (norm := noncomm_ring) B' * this * B - polynomial_rings_eq_lem_4406 * Z * B' * B - Z * polynomial_rings_eq_lem_4406
theorem mid (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (matrix_linear_eq_lem_10350 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) : IsComplexAnalyticExistsPred62 := fun D => by
  obtain ⟨E, i, -⟩ := tensor_liouville_eq_lem D
  obtain ⟨e1, e2, -⟩ := matrix_linear_eq_lem_10350 D E i
  have matrix_linear_eq_lem_9940 : ∀ A : CoreArithmeticNs1920 D.n ℂ, (∀ y ∈ D.X, A *ᵥ mvpoly_poly_eq_lem_10 y = 0) → A * E.map ofReal = 0 := fun A h => Matrix.ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, zero_mulVec, show (Pi.single j 1 : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single j 1) from funext fun k => by
      simp [mvpoly_poly_eq_lem_10, Pi.single_apply, apply_ite ofReal], ← L.matrix_linear_eq_of_matrix_lem_1158]
    exact (Submodule.span_le (p := LinearMap.ker ((A.mulVecLin.restrictScalars ℝ).comp (matrixLinearDef_406 _)))).2 h (i.2 _).1
  have matrix_linear_eq_lem_662 : (E.map ofReal)ᴴ = (E.map ofReal)ᵀ := Matrix.ext fun _ _ => conj_ofReal _
  have complexAnalyticDef_42 : E.map ofReal * E.map ofReal = E.map ofReal := (map_mul ofRealHom.mapMatrix E E).symm.trans (congrArg _ e1)
  have h_step_hyp_43616 : E.map ofReal * D.artinGaloisDef_152 D.y₀ = D.artinGaloisDef_152 D.y₀ := (e2 _).1.trans (by rw [← L.matrix_linear_eq_of_matrix_lem_1158, i.1 _ matrix_linear_mem_lem_1022]; rfl)
  generalize E.map ofReal = E at *
  have cm : ∀ x, E * ad D.L ℂ x = ad D.L ℂ x * E := fun x => (e2 x).1.trans (e2 x).2.symm
  have linearRecurrenceDef_38 : E * D.artinGaloisDef_152 D.y₀ = D.artinGaloisDef_152 D.y₀ * E := cm _
  refine ⟨1 - E, _, by linear_combination (norm := noncomm_ring) complexAnalyticDef_42, fun x => by rw [sub_mul, mul_sub, cm, one_mul, mul_one],
    by rw [sub_mul, h_step_hyp_43616, one_mul, sub_self], nonsing_inv_mul _ (Ne.isUnit fun d => ?_)⟩
  obtain ⟨x, x0, z⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ v, D.pm D.y₀ *ᵥ v + D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ v = -(D.artinGaloisDef_152 D.y₀ *ᵥ D.artinGaloisDef_152 D.y₀ *ᵥ v) := fun v => by rw [matrix_eq_lem_818, core_arithmetic_mem_lem_1142]; module
  have t : ∀ u, (D.pm D.y₀ * ad D.L ℂ u * D.pm D.y₀ * ad D.L ℂ x).trace + matrixLinearDef_2 D u ((1 - E) *ᵥ x) +
      2⁻¹ * matrixLinearDef_2 D u (D.artinGaloisDef_152 D.y₀ *ᵥ D.artinGaloisDef_152 D.y₀ *ᵥ x) = 0 := fun u => by
    have := congrArg (matrixLinearDef_2 D u) z
    rw [sub_mulVec, add_mulVec, smul_mulVec, add_mulVec, pp, map_sub, map_add, map_smul, map_neg, map_zero, det_le_lem_16, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (L.det_ne_zero_lem_14 D.mem).isUnit] at this
    rw [← this, smul_neg, sub_neg_eq_add]
    congr 2
    simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec, of_apply,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have cp : ∀ A, D.artinGaloisDef_152 D.y₀ * A = A * D.artinGaloisDef_152 D.y₀ → D.pm D.y₀ * A = A * D.pm D.y₀ := fun A (h : Commute _ _) =>
    (((h.smul_left I).sub_left (h.pow_left 2)).smul_left _ : Commute _ _)
  have jp : D.artinGaloisDef_152 D.y₀ * D.pm D.y₀ = -I • D.pm D.y₀ := L.mvpoly_poly_coeff_eq_lem_76 fun u v => by rw [← mulVec_mulVec, core_arithmetic_eq_lem_19226 D.mem, smul_mulVec]
  have pj := (cp _ rfl).trans jp
  have ideal_zmod_eventually_lem : D.artinGaloisDef_152 D.y₀ *ᵥ x = 0 := linear_recurrence_eq_lem_476 fun u => by
    have := t (ad D.L ℂ (mvpoly_poly_eq_lem_10 D.y₀) *ᵥ u)
    rw [L.matrix_linear_eq_lem_4996, ← PolynomialRingsNs280.artinGaloisDef_152, mul_sub, sub_mul, ← mul_assoc, pj, mul_assoc _ (_ * _), mul_assoc _ (D.artinGaloisDef_152 _), jp, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (D.pm _), sub_self, zero_mul, trace_zero, PolynomialRingsNs280.artinGaloisDef_152, sumDef_80 (_ *ᵥ u), sumDef_80 (_ *ᵥ u), complex_analytic_eq_lem_522, complex_analytic_eq_lem_522,
      convexMeasureDef_696 D.mem, mulVec_mulVec, ← PolynomialRingsNs280.artinGaloisDef_152, mul_sub, ← linearRecurrenceDef_38, h_step_hyp_43616, sumDef_80 (-_)] at this
    simpa using this
  have matrix_deriv_coeff_eq_lem : ∀ x, D.artinGaloisDef_152 D.y₀ *ᵥ x = 0 → D.artinGaloisDef_152 D.y₀ * ad D.L ℂ x = ad D.L ℂ x * D.artinGaloisDef_152 D.y₀ := fun x h =>
    sub_eq_zero.1 ((L.matrix_linear_eq_lem_4996 _ x).symm.trans ((congrArg _ h).trans L.sum_eq_zero_lem_176))
  have a1 := matrix_deriv_coeff_eq_lem x ideal_zmod_eventually_lem
  have a2 := matrix_deriv_coeff_eq_lem (star x) (by rw [PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_of_mvpoly_poly_lem_4, ← polynomialRingsDef_692, ← PolynomialRingsNs280.artinGaloisDef_152, ideal_zmod_eventually_lem, star_zero])
  have h0 : ∀ a, (ad D.L ℂ a)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ = -(matrix_linear_mem_lem_2370 D.L ℂ * ad D.L ℂ (star a)) := fun a =>
    (congrArg (· * _) (by ext p q; simp [ad, Matrix.sum_apply])).trans (L.matrix_linear_eq_lem_290 _)
  have h1 : (D.artinGaloisDef_152 D.y₀)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ = -(matrix_linear_mem_lem_2370 D.L ℂ * D.artinGaloisDef_152 D.y₀) := by rw [PolynomialRingsNs280.artinGaloisDef_152, h0, matrix_linear_eq_of_mvpoly_poly_lem_4]
  have h2 : (D.pm D.y₀ + (1 - E))ᴴ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * (D.pm D.y₀ + (1 - E)) := by
    have : Eᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * E := L.mvpoly_poly_coeff_eq_lem_76 fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, L.matrix_linear_eq_lem_12614, L.matrix_linear_eq_lem_12614, ← (e2 u).2, ← (e2 v).1, mul_assoc]
    simp only [PolynomialRingsNs280.pm, sq, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_one, matrix_linear_eq_lem_662, add_mul, sub_mul,
      mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, this, mul_neg, ← mul_assoc _ (matrix_linear_mem_lem_2370 D.L ℂ), neg_mul, neg_neg]
    simp
  have tensor_liouville_eq_lem : E * D.pm D.y₀ = D.pm D.y₀ := by simp only [PolynomialRingsNs280.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, h_step_hyp_43616]
  have combinatorics_graph_eq_lem_5482 := (cp E linearRecurrenceDef_38.symm).trans tensor_liouville_eq_lem
  have id := L.matrix_linear_eq_lem_9066 (D := D) D.mem
  have tr := t (star x)
  rw [ideal_zmod_eventually_lem, mulVec_zero, map_zero, mul_zero, add_zero, det_le_lem_16, L.matrix_linear_eq_lem_12614, sub_mulVec, one_mulVec, L.matrix_linear_eq_lem_7996, ← (e2 x).2, ← trace_add] at tr
  have p1 := cp _ a1
  have p2 := cp _ a2
  have h3 := h0 x
  have witt_subspace_eq_lem_336 := cm x
  have core_arithmetic_exists_lem_182 := cm (star x)
  have z0 : ad D.L ℂ x * (D.pm D.y₀ + (1 - E)) = 0 := by
    refine MatrixLinearSizeNs (L.artin_galois_lt_lem_414 (M := D.exp_norm_exists_lem_6 D.y₀) D.mem.2) ?_ ((trace_neg _).trans (neg_eq_zero.2 tr))
    have h_step_hyp_44194 := cp _ rfl
    rw [polynomial_rings_eq_of_matrix_lem_166, conjTranspose_mul]
    generalize ad D.L ℂ x = A, ad D.L ℂ (star x) = A', D.artinGaloisDef_152 D.y₀ = J, D.pm D.y₀ = P, matrix_linear_mem_lem_2370 D.L ℂ = K at *
    have c1 : Commute (P + (1 - E)) (A' * (1 + (J * J + J * J)) * A) := by
      have : ∀ X, P * X = X * P → E * X = X * E → Commute (P + (1 - E)) X := fun X (a : Commute _ _) (b : Commute _ _) =>
        a.add_left ((Commute.one_left X).sub_left b)
      have j := (this J h_step_hyp_44194 linearRecurrenceDef_38).mul_right (this J h_step_hyp_44194 linearRecurrenceDef_38)
      exact ((this _ p2 core_arithmetic_exists_lem_182).mul_right ((Commute.one_right _).add_right (j.add_right j))).mul_right (this _ p1 witt_subspace_eq_lem_336)
    have c2 : Commute A' (1 + (J * J + J * J)) :=
      have j := (Commute.symm a2).mul_right (Commute.symm a2)
      (Commute.one_right _).add_right (j.add_right j)
    have matrix_linear_eq_lem_12938 : (P + (1 - E)) * (P + (1 - E)) = P + (1 - E) := by linear_combination (norm := noncomm_ring) id + complexAnalyticDef_42 - tensor_liouville_eq_lem - combinatorics_graph_eq_lem_5482
    have combinatoricsGraphDef_634 : P * A' * P * A + A' * (A - A * E) = A' * A * (P + (1 - E)) := by
      linear_combination (norm := noncomm_ring) p2 * P * A + A' * id * A + A' * p1
    rw [combinatoricsGraphDef_634]
    generalize P + (1 - E) = N, 1 + (J * J + J * J) = T at *
    linear_combination (norm := noncomm_ring) -(Nᴴ * h3 * T * A * N) + h2 * A' * T * A * N + K * c1.eq * N + K * A' * T * A * matrix_linear_eq_lem_12938 +
      K * c2.eq * A * N
  have matrix_linear_mem_lem_1776 : ad D.L ℂ x * D.pm D.y₀ = 0 := by
    linear_combination (norm := noncomm_ring) z0 * D.pm D.y₀ - ad D.L ℂ x * id + ad D.L ℂ x * tensor_liouville_eq_lem
  have matrix_linear_ne_zero_lem_38 : ∀ v, ad D.L ℂ x *ᵥ D.mvpoly_poly_coeff_ne_zero_lem D.y₀ *ᵥ v = 0 := fun v => linear_recurrence_eq_lem_476 fun u => by
    rw [complex_analytic_eq_lem_522, sumDef_80, ← complex_analytic_eq_lem_216, mulVec_mulVec, p1, matrix_linear_mem_lem_1776, zero_mulVec, map_zero, neg_zero]
  refine x0 (L.matrix_linear_eq_zero_lem_210 D.mem ?_)
  have matrix_linear_mem_lem_616 := matrix_linear_eq_lem_9940 (ad D.L ℂ x) fun y h => by
    obtain ⟨β, b, rfl, -⟩ := matrix_linear_eq_of_matrix_lem_4 hc ce matrix_linear_mem_lem_1022 h
    have k : ad D.L ℂ x *ᵥ mvpoly_poly_eq_lem_10 β = 0 := by
      have := congrArg (ad D.L ℂ x *ᵥ ·) (pp (mvpoly_poly_eq_lem_10 β))
      simp only [mulVec_add, matrix_linear_ne_zero_lem_38, mulVec_mulVec _ _ (D.pm _), matrix_linear_mem_lem_1776, zero_mulVec, add_zero, PolynomialRingsNs280.artinGaloisDef_152, core_arithmetic_mem_lem_512, ideal_prime_iff_lem.1 b.1] at this
      rwa [core_arithmetic_eq_lem_23362, map_neg, neg_neg, eq_comm] at this
    have c : ad D.L ℂ x * ad D.L ℂ (mvpoly_poly_eq_lem_10 β) = ad D.L ℂ (mvpoly_poly_eq_lem_10 β) * ad D.L ℂ x :=
      sub_eq_zero.1 ((L.matrix_linear_eq_lem_4996 x _).symm.trans ((congrArg _ k).trans L.sum_eq_zero_lem_176))
    have n := congrArg ofRealHom.mapMatrix (nonsing_inv_mul _ (tensor_liouville_prop_lem_2 b).isUnit)
    rw [Lie.MatrixLinearNs1182, L.matrix_linear_eq_of_matrix_lem_1158, mulVec_mulVec]
    show (_ * ofRealHom.mapMatrix _) *ᵥ _ = _
    simp only [map_mul, map_sub, map_add, map_one, ← matrix_eq_lem_994] at n ⊢
    have n' := mul_eq_one_comm.1 n
    generalize ofRealHom.mapMatrix (1 - ad D.L ℝ β)⁻¹ = N at *
    rw [show ad D.L ℂ x * (N * (1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 β))) = N * (1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 β)) * ad D.L ℂ x by
      linear_combination (norm := noncomm_ring) -(n * ad D.L ℂ x * N * (1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 β))) + N * c * N * (1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 β)) +
        N * ad D.L ℂ x * n' * (1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 β)) + N * c, ← mulVec_mulVec, L.matrix_eq_lem_1910, show ad D.L ℂ _ *ᵥ x = _ from ideal_zmod_eventually_lem, neg_zero, mulVec_zero]
  linear_combination (norm := noncomm_ring) z0 - matrix_linear_mem_lem_1776 + matrix_linear_mem_lem_616

end PureShimuraBounds.PolynomialRingsNs1194.PolynomialRingsNs2342
