import Proofs.ComplexAnalytic.MatrixLinearNs1428AnalyticExpNorm
import Proofs.MatrixLinear.PureShimuraPolynomialRingsEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.MatrixLinearNs746
open Matrix Complex PureShimura
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 absDef_314 artinGaloisDef_132 coefficientNorm matrixDef_792 matrixDef_106)
open MatrixLinearNs2372.MatrixLinearNs1428 (mvpolyPolySuppDef_10 sym)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 IsMatrixLinearIffPred110 IsMatrixLinearIffPred138 IsDetIffPred6 matrixMatrixDef_14 tau_2 polynomial_rings_eq_lem_2610 matrixLinearDef_1370 absDef_574 MatrixLinearNs2262 MatrixLinearNs1734 matrix_linear_eq_lem_9940)
section
variable {g r : ℕ} {R R' : Type} [Field R] [Field R'] (f : R →+* R')
theorem matrix_linear_ne_zero_lem_760 : (J (Fin g) R).map f = J (Fin g) R' := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem IsCoreArithmeticEqPred (c : R) (a : AbelianHeightsNs14 g R) (v : MatrixLinearNs2262 g r R) (S : MatrixLinearNs1734 r R) : (linearRecurrenceDef c a v S).map f = linearRecurrenceDef (f c) (a.map f) (v.map f) (S.map f) := by
  have := fun i j => show f (J (Fin g) R i j) = _ from congrFun (congrFun (matrix_linear_ne_zero_lem_760 f) i) j
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
    simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, this, mul_apply, one_apply, apply_ite f]
theorem core_arithmetic_eq_lem_13686 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : matrixMatrixDef_14 (A * B) = matrixMatrixDef_14 A * matrixMatrixDef_14 B := Matrix.map_mul (f := ofRealHom)
end
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜] {H H₀ X : 𝒜}
theorem linear_recurrence_eq_lem_476 (h : H * H = -1) : (H - I • 1) * H = -I • (H - I • 1) ∧ H * (H + I • 1) = I • (H + I • 1) ∧
    (H - I • 1) * (H + I • 1) = 0 ∧ (H + I • 1) * (H - I • 1) = 0 := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> simp
theorem linear_recurrence_eq_lem_486 (h : H * H = -1) (Z : 𝒜) : (H - I • 1) * (H * Z - Z * H + (2 * I) • Z) * (H + I • 1) = 0 := by
  obtain ⟨a, b, -⟩ := linear_recurrence_eq_lem_476 h
  generalize H - I • 1 = P at *
  generalize H + I • 1 = Q at *
  rw [mul_add, mul_sub, ← mul_assoc, a, add_mul, sub_mul, mul_assoc P (Z * H), mul_assoc Z, b]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  module
theorem linear_recurrence_eq_lem_500 (h : H * H = -1) (e : H * X - X * H = -(2 * I) • X) : H * X = -I • X ∧ X * H = I • X := by
  have a : H * _ = H * _ := congrArg (H * ·) e
  have b : _ * H = _ * H := congrArg (· * H) e
  rw [mul_sub, ← mul_assoc, h, mul_smul_comm, neg_one_mul] at a
  rw [sub_mul, mul_assoc X, h, smul_mul_assoc, mul_neg_one, mul_assoc] at b
  have s : H * X + X * H = 0 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1
    (by linear_combination (norm := module) a + b)
  exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • s,
    by linear_combination (norm := module) (2 : ℂ)⁻¹ • s - (2 : ℂ)⁻¹ • e⟩
theorem linear_recurrence_eq_lem_320 (h : H * H = -1) (h₀ : H₀ * H₀ = -1) (u : IsUnit (H + H₀)) (x : X * H₀ = I • X) {c : ℂ}
    (e : (H - I • 1) * (c • H₀ + X) * (H + I • 1) = 0) : (H - I • 1) * (c • (H₀ + I • 1) + X) = 0 := u.mul_left_eq_zero.1 (by
  rw [show H + H₀ = (H + I • 1) + (H₀ - I • 1) by abel, mul_add _ (H + I • 1), mul_assoc _ _ (H₀ - I • 1), add_mul _ X, smul_mul_assoc,
    (linear_recurrence_eq_lem_476 h₀).2.2.2, mul_sub X, x, mul_smul_comm, mul_one, sub_self, smul_zero, add_zero, mul_zero, add_zero, smul_add, add_right_comm,
    mul_add _ _ (c • I • 1), add_mul _ _ (H + I • 1), e, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
    (linear_recurrence_eq_lem_476 h).2.2.1, smul_zero, smul_zero, add_zero])
end
variable {g r : ℕ} {T T' : ArtinGaloisNs1088 (g + r)}
section
variable {R : Type} [Field R] {c : R} {a : AbelianHeightsNs14 g R} {v : MatrixLinearNs2262 g r R} {S : MatrixLinearNs1734 r R} {X : AbelianHeightsNs14 (g + r) R}
def artin_galois_le_lem_2234 {R : Type} (X : AbelianHeightsNs14 (g + r) R) : MatrixLinearNs1734 r R := X.submatrix (fun i => matrix_linear_eq_lem_9940 g r (.inr (.inl i))) fun j => matrix_linear_eq_lem_9940 g r (.inr (.inr j))
theorem core_arithmetic_eq_lem_17528 : artin_galois_le_lem_2234 (linearRecurrenceDef c a v S) = S := by ext; simp [artin_galois_le_lem_2234, linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
theorem core_arithmetic_eq_lem_4232 (i j) : linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inl j)) = a i j := by simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
theorem matrix_linear_eq_zero_lem_1672 (i j) : linearRecurrenceDef c a v S (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = v i j := by simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
theorem det_ne_zero_lem_28 (hc : c ≠ 0) (ha : a.det ≠ 0) : (linearRecurrenceDef c a v S).det ≠ 0 := by
  rw [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, det_reindex_self]
  intro e
  obtain ⟨u, ne, h⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨p, l, t, rfl⟩ : ∃ p l t, u = Sum.elim p (Sum.elim l t) :=
    ⟨u ∘ .inl, u ∘ .inr ∘ .inl, u ∘ .inr ∘ .inr, by ext (i | i | i) <;> rfl⟩
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, fromRows_mulVec, zero_mulVec, zero_add,
    smul_mulVec, one_mulVec] at h
  obtain rfl : t = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inr j))
  obtain rfl : p = 0 := eq_zero_of_mulVec_eq_zero ha (funext fun i => by simpa using congrFun h (.inl i))
  obtain rfl : l = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inl j))
  exact ne (by simp)
theorem matrix_linear_le_lem_12 [CharZero R] : X * linearRecurrenceDef 1 0 0 0 - linearRecurrenceDef 1 0 0 0 * X = (2 : R) • X ↔ X = linearRecurrenceDef 0 0 0 (artin_galois_le_lem_2234 X) := by
  rw [show (linearRecurrenceDef 1 0 0 0 : AbelianHeightsNs14 (g + r) R) = diagonal (Sum.elim 0 (Sum.elim (-1) 1) ∘ (matrix_linear_eq_lem_9940 g r).symm) by
    ext i j
    obtain ⟨i | i | i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
      simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, diagonal_apply, one_apply, apply_ite (Neg.neg : R → R)], ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm (X i j), ← sub_mul, mul_eq_mul_right_iff]
  obtain ⟨i | i | i, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective j <;>
    simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, artin_galois_le_lem_2234] <;> norm_num
end
section
variable (l : coefficientNorm) (M : IsMatrixLinearIffPred110) (MatrixLinearNs2616 : IsDetIffPred6) (h : T ∈ absDef_574 g r)
include MatrixLinearNs2616 h
theorem core_arithmetic_eq_lem_7212 : OptimalSubvarieties.matrixLinearDef_1292 T * OptimalSubvarieties.matrixLinearDef_1292 T = -1 ∧ OptimalSubvarieties.matrixLinearDef_1292 T * matrixDef_106 T = I • matrixDef_106 T ∧ matrixDef_792 T * OptimalSubvarieties.matrixLinearDef_1292 T = -I • matrixDef_792 T := by
  have u := (MatrixLinearNs2616 g r T h).1.isUnit
  refine ⟨?_, (((MatrixLinearNs2616 g r T h).2.1 _).2 rfl).1, ?_⟩
  · rw [OptimalSubvarieties.matrixLinearDef_1292, mul_assoc, mul_assoc (OptimalSubvarieties.matrixLinearDef_1116 T), mul_assoc (OptimalSubvarieties.matrixLinearDef_1116 T), nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc _ _ (OptimalSubvarieties.matrixLinearDef_1116 T)⁻¹,
      show fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) = (-1 : AbelianHeightsNs14 (g + r) ℂ) by
        simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg], neg_one_mul, mul_neg, mul_nonsing_inv _ u]
  · rw [OptimalSubvarieties.matrixLinearDef_1292, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show matrixDef_792 T * OptimalSubvarieties.matrixLinearDef_1116 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AbelianHeightsNs14 (g + r) ℂ) =
      -I • (matrixDef_792 T * OptimalSubvarieties.matrixLinearDef_1116 T) by
      rw [OptimalSubvarieties.matrixLinearDef_1116, mul_fromCols, show matrixDef_792 T * matrixDef_106 T = 0 by simp [matrixDef_792, matrixDef_106, fromCols_mul_fromRows], fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
include M
theorem core_arithmetic_eq_lem_3720 : (OptimalSubvarieties.matrixLinearDef_1292 T).map re = linearRecurrenceDef 0 (artinGaloisDef_132 (tau_2 T)) (-(artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T))
    (-((2 : ℝ) • (matrixLinearDef_1370 T).map im) - (2 : ℝ)⁻¹ • matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)) ∧ (OptimalSubvarieties.matrixLinearDef_1292 T).map im = linearRecurrenceDef 1 0 (polynomial_rings_eq_lem_2610 T) ((2 : ℝ) • (matrixLinearDef_1370 T).map re) := by
  suffices e : OptimalSubvarieties.matrixLinearDef_1292 T = matrixMatrixDef_14 _ + I • matrixMatrixDef_14 _ by rw [e]; constructor <;> ext <;> simp [matrixMatrixDef_14] <;> rfl
  rw [(MatrixLinearNs2616 g r T h).2.2.1, show ∀ c a v S, matrixMatrixDef_14 (linearRecurrenceDef c a v S : AbelianHeightsNs14 (g + r) ℝ) = _ from IsCoreArithmeticEqPred ofRealHom,
    show ∀ c a v S, matrixMatrixDef_14 (linearRecurrenceDef c a v S : AbelianHeightsNs14 (g + r) ℝ) = _ from IsCoreArithmeticEqPred ofRealHom, ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
  generalize artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T = w
  generalize matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) w = b
  congr 1
  · simp
  all_goals ext; apply Complex.ext <;> simp [matrixMatrixDef_14]
include l
theorem core_arithmetic_mem_lem_848 : (OptimalSubvarieties.matrixLinearDef_1292 T).map im * (OptimalSubvarieties.matrixLinearDef_1292 T).map re - (OptimalSubvarieties.matrixLinearDef_1292 T).map re * (OptimalSubvarieties.matrixLinearDef_1292 T).map im = linearRecurrenceDef 0 0 0 ((4 : ℝ) • (matrixLinearDef_1370 T).map im) := by
  rw [(core_arithmetic_eq_lem_3720 M MatrixLinearNs2616 h).1, (core_arithmetic_eq_lem_3720 M MatrixLinearNs2616 h).2, ((M g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [PolynomialRingsNs660]) ((l g).1 (tau_2 T) h.2).2.1,
    show ∀ w, matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) (-w) = -matrixLinearDef_962 (polynomial_rings_eq_lem_2610 T) w from fun w => by simp [matrixLinearDef_962, sub_eq_add_neg, add_comm]]
  congr 1
  · simp
  · simp
  · module
variable (h' : T' ∈ absDef_574 g r)
include h'
theorem det_eq_lem_176 : IsUnit (OptimalSubvarieties.matrixLinearDef_1292 T + OptimalSubvarieties.matrixLinearDef_1292 T') := by
  rw [(MatrixLinearNs2616 g r T h).2.2.1, (MatrixLinearNs2616 g r T' h').2.2.1, ← one_smul ℂ (linearRecurrenceDef I (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T'))) _ _), ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1,
    isUnit_iff_isUnit_det]
  refine (det_ne_zero_lem_28 (by simp [← two_mul]) ?_).isUnit
  have p := (((l g).1 (tau_2 T) h.2).2.2.1.add ((l g).1 (tau_2 T') h'.2).2.2.1).det_pos.ne'
  rw [MatrixLinearNs2372.matrixMatrixDef_250, MatrixLinearNs2372.matrixMatrixDef_250, ← neg_add, ← mul_add, ← neg_mul, det_mul] at p
  rw [one_smul, show matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) + matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T')) = ofRealHom.mapMatrix (artinGaloisDef_132 (tau_2 T) + artinGaloisDef_132 (tau_2 T')) from
    (map_add ofRealHom.mapMatrix _ _).symm,
    ← RingHom.map_det]
  exact ofReal_ne_zero.2 (right_ne_zero_of_mul p)
theorem core_arithmetic_eq_lem_14812 {S : MatrixLinearNs1734 r ℂ} (e : OptimalSubvarieties.matrixLinearDef_1292 T' = OptimalSubvarieties.matrixLinearDef_1292 T + (linearRecurrenceDef 0 0 0 S * OptimalSubvarieties.matrixLinearDef_1292 T - OptimalSubvarieties.matrixLinearDef_1292 T * linearRecurrenceDef 0 0 0 S)) :
    tau_2 T' = tau_2 T ∧ polynomial_rings_eq_lem_2610 T' = polynomial_rings_eq_lem_2610 T ∧ matrixLinearDef_1370 T' = matrixLinearDef_1370 T + S := by
  have p : PolynomialRingsNs660 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) := by
    have := congrArg ofRealHom.mapMatrix ((l g).1 _ h.2).2.1
    rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply _ (J _ _), matrix_linear_ne_zero_lem_760] at this
  rw [(MatrixLinearNs2616 g r T h).2.2.1, (MatrixLinearNs2616 g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [PolynomialRingsNs660]) p, ← one_smul ℂ (linearRecurrenceDef 0 _ _ _),
    ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : tau_2 T' = tau_2 T := (l g).2.1 h'.2 h.2 (Matrix.map_injective ofReal_injective
    (show matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T')) = matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) by simpa using e.2.1))
  have b : polynomial_rings_eq_lem_2610 T' = polynomial_rings_eq_lem_2610 T := Matrix.ext fun i j => by simpa [matrixMatrixDef_14] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, show ∀ w : MatrixLinearNs2262 g r ℂ, matrixLinearDef_962 0 w = 0 from fun w => by simp [matrixLinearDef_962]] at c
  exact ⟨a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination (norm := module) c)⟩
end
theorem row (MatrixLinearNs2616 : IsDetIffPred6) (h : T ∈ absDef_574 g r) (h' : T' ∈ absDef_574 g r) {X : AbelianHeightsNs14 (g + r) ℂ} (p1 : (OptimalSubvarieties.matrixLinearDef_1292 T' + I • 1) * X = 0)
    (p2 : (OptimalSubvarieties.matrixLinearDef_1292 T - I • 1) * (OptimalSubvarieties.matrixLinearDef_1292 T' + I • 1 + X) = 0) (i) : let V := (OptimalSubvarieties.matrixLinearDef_1292 T' + I • 1 + X) * matrixDef_106 T'
    V.toRows₂ᵀ.det ≠ 0 ∧ V.toRows₂ᵀ *ᵥ T i = V.toRows₁ i := by
  have witt_subspace_eq_lem_336 := congrArg (fun P : AbelianHeightsNs14 (g + r) ℂ => matrixDef_792 T * P * matrixDef_106 T') p2
  beta_reduce at witt_subspace_eq_lem_336
  have core_arithmetic_exists_lem_182 : (OptimalSubvarieties.matrixLinearDef_1292 T' + I • 1) * matrixDef_106 T' = (I + I) • matrixDef_106 T' := by
    rw [Matrix.add_mul, (core_arithmetic_eq_lem_7212 MatrixLinearNs2616 h').2.1, Matrix.smul_mul, Matrix.one_mul, add_smul]
  have matrix_linear_ne_zero_lem_334 : (OptimalSubvarieties.matrixLinearDef_1292 T' + I • 1) * ((OptimalSubvarieties.matrixLinearDef_1292 T' + I • 1 + X) * matrixDef_106 T') = ((I + I) * (I + I)) • matrixDef_106 T' := by
    rw [← Matrix.mul_assoc, mul_add _ _ X, p1, add_zero, Matrix.mul_assoc, core_arithmetic_exists_lem_182, Matrix.mul_smul, core_arithmetic_exists_lem_182, smul_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, (core_arithmetic_eq_lem_7212 MatrixLinearNs2616 h).2.2, Matrix.mul_smul, Matrix.mul_one, ← sub_smul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_zero, Matrix.zero_mul, smul_eq_zero_iff_right (by simp [Complex.ext_iff]; norm_num)] at witt_subspace_eq_lem_336
  generalize (OptimalSubvarieties.matrixLinearDef_1292 T' + I • 1 + X) * matrixDef_106 T' = V at *
  rw [← fromRows_toRows V, matrixDef_792, fromCols_mul_fromRows, one_mul, neg_mul, add_neg_eq_zero] at witt_subspace_eq_lem_336
  refine ⟨fun d => ?_, by rw [witt_subspace_eq_lem_336, mulVec_transpose]; rfl⟩
  obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 ((det_transpose _).symm.trans d)
  have := congrArg (· *ᵥ c) matrix_linear_ne_zero_lem_334
  beta_reduce at this
  rw [← mulVec_mulVec, ← fromRows_toRows V, fromRows_mulVec, witt_subspace_eq_lem_336, ← mulVec_mulVec, q, mulVec_zero, Sum.elim_zero_zero, mulVec_zero] at this
  exact ne (funext fun j => by simpa [matrixDef_106, smul_mulVec, fromRows_mulVec, ← two_mul] using congrFun this (.inr j))
end MixedShimura.MatrixLinearNs746
