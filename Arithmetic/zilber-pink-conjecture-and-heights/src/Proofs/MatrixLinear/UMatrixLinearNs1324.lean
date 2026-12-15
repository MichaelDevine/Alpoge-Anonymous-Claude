import Proofs.CoreArithmetic.RProdLt50
import Proofs.CombinatoricsGraph.HArtinGalois260
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixEq1202
import Proofs.CombinatoricsGraph.MatrixLinearNs2372BaseMvpolyPolyEq
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMatrix

set_option autoImplicit false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.U
open Matrix Complex
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR PolynomialRingsNs660 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568 matrixMatrixDef_250 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 CombinatoricsGraphNs10)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
variable {g M : ℕ} {τ : ArtinGaloisNs1088 g} {S : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ} {β : ℝ}

def MatrixLinearNs1324 (S : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ) : Prop := Sᵀ * J (Fin g) ℝ * S = 0 ∧ Function.Injective S.mulVec ∧
  ∃ Z : Matrix (artinGaloisDef_1040 g) (Fin g) ℤ, S = Z.map (Int.castRingHom ℝ)
def SchemesCurvesNs400 (τ : ArtinGaloisNs1088 g) (S : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ) : ℝ := (Sᵀ * matrixMatrixDef_250 τ * S).det
def core_arithmetic_eq_zero_lem_70 (τ : ArtinGaloisNs1088 g) (S : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ) : ℂ := (matrixDef_792 τ * S.map ofReal).det
def nu_2 (M : ℕ) (τ : ArtinGaloisNs1088 g) : ℝ := (‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ 2) ^ 2 * (τ.map im).det

theorem matrix_iff_lem_172 (τ : ArtinGaloisNs1088 g) : τ = matrixMatrixDef_14 (τ.map re) + I • matrixMatrixDef_14 (τ.map im) :=
  Matrix.ext fun i j => (re_add_im (τ i j)).symm.trans (congrArg _ (mul_comm _ _))
theorem subsetLogPrice (h : τ ∈ absDef_314 g) (l : Sᵀ * J (Fin g) ℝ * S = 0) : SchemesCurvesNs400 τ S * (τ.map im).det = ‖core_arithmetic_eq_zero_lem_70 τ S‖ ^ 2 := by
  have u := h.2.det_pos.ne'.isUnit
  have core_arithmetic_le_lem_1694 := mul_nonsing_inv _ u
  have y2 := nonsing_inv_mul _ u
  have matrixLinearDef_1608 : (τ.map re)ᵀ = τ.map re := h.1.map _
  have IsMatrixSumEqPred2 : (τ.map im)ᵀ = τ.map im := h.1.map _
  have e := matrix_iff_lem_172 τ
  rw [SchemesCurvesNs400, core_arithmetic_eq_zero_lem_70, matrixMatrixDef_250, artinGaloisDef_132, ← fromRows_toRows S, matrixDef_792, fromRows_map, fromCols_mul_fromRows]
  rw [← fromRows_toRows S] at l
  generalize τ.map re = X, τ.map im = Y, S.toRows₁ = A, S.toRows₂ = B at *
  generalize Y⁻¹ = Z at *
  simp only [transpose_fromRows, J, fromBlocks_multiply, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_neg] at l ⊢
  have e1 : A.map ofReal + -(τ * B.map ofReal) = matrixMatrixDef_14 (A - X * B) - I • matrixMatrixDef_14 (Y * B) := by
    rw [e, map_sub, map_mul, map_mul, add_mul, smul_mul_assoc]
    exact (sub_eq_add_neg _ _).symm.trans (sub_sub _ _ _).symm
  have e2 : ∀ a b : Matrix (Fin g) (Fin g) ℝ, (matrixMatrixDef_14 a - I • matrixMatrixDef_14 b)ᴴ = matrixMatrixDef_14 aᵀ + I • matrixMatrixDef_14 bᵀ := fun a b =>
    Matrix.ext fun i j => by simp [MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_1272]
  have matrix_linear_eq_lem_9940 : ∀ a b d e : Matrix (Fin g) (Fin g) ℝ, (matrixMatrixDef_14 a + I • matrixMatrixDef_14 b) * matrixMatrixDef_14 Z * (matrixMatrixDef_14 d - I • matrixMatrixDef_14 e) =
      matrixMatrixDef_14 (a * Z * d + b * Z * e) + I • matrixMatrixDef_14 (b * Z * d - a * Z * e) := fun a b d e => by
    simp only [map_add, map_sub, map_mul, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, I_mul_I,
      neg_smul, one_smul]
    abel
  have matrix_linear_eq_lem_662 := congrArg det (matrix_linear_eq_lem_9940 (A - X * B)ᵀ (Y * B)ᵀ (A - X * B) (Y * B))
  have d : ∀ a : Matrix (Fin g) (Fin g) ℝ, (matrixMatrixDef_14 a).det = (a.det : ℝ) := fun a => (ofRealHom.map_det a).symm
  rw [← e2, det_mul, det_mul, det_conjTranspose, mul_right_comm, ← e1, transpose_sub, transpose_mul, transpose_mul, matrixLinearDef_1608, IsMatrixSumEqPred2,
    mul_assoc Bᵀ Y, core_arithmetic_le_lem_1694, mul_assoc _ Z (Y * B), ← mul_assoc Z, y2, show Bᵀ * 1 * (A - X * B) - (Aᵀ - Bᵀ * X) * (1 * B) = 0 by
      rw [← l]; simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel, map_zero, smul_zero, add_zero, d, d, show star _ * _ = _ from conj_mul' _] at matrix_linear_eq_lem_662
  rw [← mul_one (_ ^ 2), ← det_one (n := Fin g), ← y2, det_mul Z, ← mul_assoc (_ ^ 2), show _ * Z.det = _ by exact_mod_cast matrix_linear_eq_lem_662]
  congr 2
  clear * -
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_mul, mul_zero]
  abel

theorem det_card_abs_le_lem (h : τ ∈ absDef_314 g) (l : MatrixLinearNs1324 S) : 0 < SchemesCurvesNs400 τ S :=
  (((matrix_linear_eq_lem_7998 g).1 τ h).2.2.1.conjTranspose_mul_mul_same l.2.1).det_pos

theorem low (h : τ ∈ absDef_314 g) (l : MatrixLinearNs1324 S) (matrix_linear_eq_lem_4104 : 0 < β) (b : ∀ i j, |(artinGaloisDef_132 τ * J (Fin g) ℝ) i j| ≤ β) :
    1 ≤ ((Fintype.card (artinGaloisDef_1040 g) ^ 2 + 1) * β) ^ g * SchemesCurvesNs400 τ S := by
  obtain ⟨a1, -, a2, -⟩ := (matrix_linear_eq_lem_7998 g).1 τ h
  obtain ⟨t, ht⟩ : ∃ t, t = (Fintype.card (artinGaloisDef_1040 g) ^ 2 + 1) * β := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have e : matrixMatrixDef_250 τ * (artinGaloisDef_132 τ * J (Fin g) ℝ) = -1 := by rw [matrixMatrixDef_250, neg_mul, mul_assoc, ← mul_assoc (artinGaloisDef_132 τ), a1, neg_one_mul, mul_neg, neg_neg, J_squared]
  generalize artinGaloisDef_132 τ * J (Fin g) ℝ = N at b e
  have mvpolyPolyIdealDef_138 : (t • matrixMatrixDef_250 τ - 1).PosSemidef := .of_dotProduct_mulVec_nonneg ((a2.smul t0).1.sub isHermitian_one) fun v => by
    have linear_recurrence_eq_lem_476 : ∀ i, v i * v i ≤ v ⬝ᵥ v := fun i => Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
    have linear_recurrence_eq_lem_486 : -((N *ᵥ v) ⬝ᵥ v) ≤ Fintype.card (artinGaloisDef_1040 g) • Fintype.card (artinGaloisDef_1040 g) • (β * v ⬝ᵥ v) := by
      simp only [dotProduct, mulVec, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ _ fun j _ => (neg_le_abs _).trans ?_
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (b i j) (abs_le.2 ⟨by nlinarith [linear_recurrence_eq_lem_476 i, linear_recurrence_eq_lem_476 j, sq_nonneg (v i + v j)], by
        nlinarith [linear_recurrence_eq_lem_476 i, linear_recurrence_eq_lem_476 j, sq_nonneg (v i - v j)]⟩ : _ ≤ v ⬝ᵥ v) (abs_nonneg _) matrix_linear_eq_lem_4104.le
    have linear_recurrence_eq_lem_500 := a2.posSemidef.dotProduct_mulVec_nonneg (t • v + N *ᵥ v)
    have linear_recurrence_eq_lem_320 : (N *ᵥ v) ⬝ᵥ matrixMatrixDef_250 τ *ᵥ v = -(v ⬝ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, show (matrixMatrixDef_250 τ)ᵀ = matrixMatrixDef_250 τ from a2.1, mulVec_mulVec, e, neg_mulVec, one_mulVec, neg_dotProduct]
    have linear_recurrence_eq_lem_844 : 0 ≤ β * v ⬝ᵥ v := mul_nonneg matrix_linear_eq_lem_4104.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    simp only [star_trivial, mulVec_add, mulVec_smul, mulVec_mulVec, e, neg_mulVec, one_mulVec, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_neg, linear_recurrence_eq_lem_320, smul_eq_mul, sub_mulVec, smul_mulVec, dotProduct_sub, nsmul_eq_mul] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 ⊢
    refine le_of_mul_le_mul_left ?_ t0
    have : t * v ⬝ᵥ v = _ := congrArg (· * v ⬝ᵥ v) ht
    linarith
  obtain ⟨-, i, Z, rfl⟩ := l
  have p := PosDef.one.conjTranspose_mul_mul_same i
  have k := (det_eq_zero_of_matrix_lem_14 _ _ p (mvpolyPolyIdealDef_138.conjTranspose_mul_mul_same (Z.map (Int.castRingHom ℝ)))).1
  rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul, det_smul, Fintype.card_fin, ht] at k
  refine le_trans ?_ k
  replace p := p.det_pos
  rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, eq_intCast] at p ⊢
  exact_mod_cast p

theorem matrix_det_exists_lem_14 {c : ℝ} (c0 : 0 < c) : ∃ ε > 0, ∀ (τ : ArtinGaloisNs1088 g) S, CombinatoricsGraphNs10 c τ → MatrixLinearNs1324 S → ε ≤ SchemesCurvesNs400 τ S * (τ.map im).det := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (c * c) • (1 : Matrix (Fin g) (Fin g) ℝ) := ⟨_, rfl⟩
  have p : Y.PosDef := hY ▸ PosDef.one.smul (mul_pos c0 c0)
  obtain ⟨β, hβ⟩ := (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun X => of.symm (fromBlocks (of X * Y⁻¹) (-(Y + of X * Y⁻¹ * of X)) Y⁻¹ (-(Y⁻¹ * of X)) * J (Fin g) ℝ))
    (Continuous.continuousOn (show Continuous fun X : Matrix (Fin g) (Fin g) ℝ =>
      fromBlocks (X * Y⁻¹) (-(Y + X * Y⁻¹ * X)) Y⁻¹ (-(Y⁻¹ * X)) * J (Fin g) ℝ by fun_prop))
  refine ⟨Y.det / ((Fintype.card (artinGaloisDef_1040 g) ^ 2 + 1) * (|β| + 1)) ^ g, div_pos p.det_pos (by positivity), fun τ S r l => ?_⟩
  have mvpolyPolyIdealDef_138 : (τ.map im - Y).PosSemidef := .of_dotProduct_mulVec_nonneg (r.1.2.1.sub p.1) fun v => by
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, hY, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc,
      dotProduct, Finset.mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => mul_le_mul (r.2.1 i) (pow_two _).ge (mul_self_nonneg _)
      (c0.le.trans (r.2.1 i))) c0.le) (r.2.2.2.1 v)
  let σ : ℂ → ArtinGaloisNs1088 g := fun ζ => matrixMatrixDef_14 (τ.map re) + I • matrixMatrixDef_14 Y + ζ • matrixMatrixDef_14 (τ.map im - Y)
  have s1 : ∀ ζ, (σ ζ).map im = Y + ζ.im • (τ.map im - Y) := fun ζ => Matrix.ext fun i j => by simp [σ, MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_1272, -map_sub]
  have s2 : ∀ ζ : ℂ, 0 ≤ ζ.im → σ ζ ∈ absDef_314 g := fun ζ z => ⟨(((r.1.1.map _).map _).add ((IsSymm.map p.1 _).smul _)).add
    ((IsSymm.map mvpolyPolyIdealDef_138.1 _).smul _), s1 ζ ▸ p.add_posSemidef (mvpolyPolyIdealDef_138.smul z)⟩
  obtain ⟨q, -, hq⟩ := H.wittSubspaceDef_946 (matrixDef_792 (σ 0) * S.map ofReal) (fromCols 0 (-matrixMatrixDef_14 (τ.map im - Y)) * S.map ofReal) 0
  replace hq : ∀ ζ, q.eval ζ = core_arithmetic_eq_zero_lem_70 (σ ζ) S := fun ζ => by
    have : matrixDef_792 (σ ζ) = matrixDef_792 (σ 0) + ζ • fromCols 0 (-matrixMatrixDef_14 (τ.map im - Y)) := by
      ext i (j | j) <;> simp [matrixDef_792, σ, -map_sub, add_comm]
    rw [hq, core_arithmetic_eq_zero_lem_70, this, Matrix.add_mul, Matrix.smul_mul, smul_zero, add_zero]
    rfl
  have k := CombinatoricsGraphNs1064.Y.mono q fun ζ z o => (mul_pos (det_card_abs_le_lem (s2 ζ z) l) (s2 ζ z).2.det_pos).ne' (by rw [subsetLogPrice (s2 ζ z) l.1, ← hq, o]; simp)
  have witt_subspace_eq_lem_2272 := s1 0
  rw [zero_im, zero_smul, add_zero] at witt_subspace_eq_lem_2272
  rw [hq, hq, show σ I = τ by simp only [σ, map_sub, smul_sub, add_add_sub_cancel]; exact (matrix_iff_lem_172 τ).symm] at k
  rw [subsetLogPrice r.1 l.1, div_le_iff₀' (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) (by positivity))
  rw [← subsetLogPrice (s2 0 le_rfl) l.1, witt_subspace_eq_lem_2272, ← mul_assoc]
  refine le_mul_of_one_le_left p.det_pos.le (low (s2 0 le_rfl) l (by positivity) fun i j => ?_)
  rw [artinGaloisDef_132, witt_subspace_eq_lem_2272, show (σ 0).map re = τ.map re from Matrix.ext fun i j => by simp [σ, MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_1272]]
  exact ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (hβ (τ.map re) (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (pi_norm_le_iff_of_nonneg (by norm_num)).2 (r.2.2.2.2 i)))))).trans
      (by linarith [le_abs_self β])

theorem matrix_linear_mem_lem_2426 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (h : τ ∈ absDef_314 g) : MatrixLinearNs2372.arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨l1, sqrtNormIntegralDef, -, core_arithmetic_le_lem_2090⟩ := abelian_heights_eq_lem_1568 g
  exact l1 _ τ ▸ ((core_arithmetic_le_lem_2090 _ (sqrtNormIntegralDef γ).1).2 τ h).1
theorem IsPolynomialRingsEqPred284 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) : (γ.1.map (Int.castRingHom ℝ))ᵀ * J (Fin g) ℝ * γ.1.map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
  have e : J (Fin g) ℝ = (J (Fin g) ℤ).map (Int.castRingHom ℝ) := by ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [e, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, SymplecticGroup.mem_iff'.1 γ.2]
theorem matrix_norm_le_lem (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) : γ.1.map (Int.castRingHom ℝ) * (γ⁻¹.1.map (Int.castRingHom ℝ) * S) = S := by
  rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem MatrixLinearNs1324.arithmeticAction (l : MatrixLinearNs1324 S) (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) : MatrixLinearNs1324 (γ.1.map (Int.castRingHom ℝ) * S) := by
  refine ⟨?_, fun u v e => l.2.1 ?_, l.2.2.elim fun Z e => ⟨γ.1 * Z, by rw [e, Matrix.map_mul]⟩⟩
  · rw [← l.1]
    nth_rw 2 [← IsPolynomialRingsEqPred284 γ]
    simp only [transpose_mul, Matrix.mul_assoc]
  · rw [← matrix_norm_le_lem (S := S) γ⁻¹, inv_inv, ← mulVec_mulVec, e, mulVec_mulVec]
theorem matrix_linear_eq_lem_10220 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (h : τ ∈ absDef_314 g) : SchemesCurvesNs400 (MatrixLinearNs2372.arithmeticAction γ.1 τ) (γ.1.map (Int.castRingHom ℝ) * S) = SchemesCurvesNs400 τ S := by
  have e : γ.1.map (Int.castRingHom ℝ) * artinGaloisDef_132 τ = artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction γ.1 τ) * γ.1.map (Int.castRingHom ℝ) := (MatrixLinearNs2372.CoreArithmeticNs4000.core_arithmetic_mem_lem_172 abelian_heights_eq_lem_1568 γ h).2
  rw [SchemesCurvesNs400, SchemesCurvesNs400, matrixMatrixDef_250, matrixMatrixDef_250]
  nth_rw 2 [← IsPolynomialRingsEqPred284 γ]
  simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, e]

variable {𝒯 : _} (L : MatrixLinearNs2372.ConvexMeasureCellNs8 g M 𝒯)
include L
theorem norm_eq_lem_282 (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (h : τ ∈ absDef_314 g) : nu_2 M (MatrixLinearNs2372.arithmeticAction γ.1 τ) = nu_2 M τ := by
  have d := (((abelian_heights_eq_lem_1568 g).2.1 γ).2 τ h).1
  have v := R.convex_measure_eq_lem_7024 (M := γ.1.map (Int.castRingHom ℝ)) (τ := τ) (σ := MatrixLinearNs2372.arithmeticAction γ.1 τ) (W := MatrixLinearNs2372.den γ.1 τ) (by
    rw [show matrixMatrixDef_14 (γ.1.map (Int.castRingHom ℝ)) = γ.1.map (Int.cast : ℤ → ℂ) from Matrix.ext fun i j => ofReal_intCast _, matrixDef_106, matrixDef_106, fromRows_mul, MatrixLinearNs2372.arithmeticAction,
      nonsing_inv_mul_cancel_right _ _ d.isUnit, Matrix.one_mul, MatrixLinearNs2372.den]
    nth_rw 1 [← fromBlocks_toBlocks (γ.1.map _)]
    rw [fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one])
  have k := congrArg det (IsPolynomialRingsEqPred284 γ)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (isUnit_det_J _ _).ne_zero, mul_self_eq_one_iff] at k
  rw [k.resolve_right fun z => by
    nlinarith [h.2.det_pos, mul_pos (matrix_linear_mem_lem_2426 γ h).2.det_pos (pow_pos (norm_pos_iff.2 d) 2)], one_mul] at v
  rw [nu_2, nu_2, (MatrixLinearNs2372.core_arithmetic_le_lem_1154 g M 𝒯 L).2.2.2.2.2.2.1 γ τ h, v]
  ring

theorem derivDef_82 : ∃ ε > 0, ∃ C ≥ 0, ∀ τ ∈ absDef_314 g, (∀ S, MatrixLinearNs1324 S → ε ≤ nu_2 M τ * SchemesCurvesNs400 τ S) ∧
    ∀ β > 0, (∀ i j, |(artinGaloisDef_132 τ * J (Fin g) ℝ) i j| ≤ β) → nu_2 M τ ≤ C * β ^ g := by
  obtain ⟨-, -, c, c', -, c0, l, -, matrix_linear_exists_lem_470, -, b⟩ := id L
  obtain ⟨C, δ, δ0, d⟩ := b.decay
  obtain ⟨ε, e0, h⟩ := matrix_det_exists_lem_14 (g := g) (c0.trans_le l)
  refine ⟨(δ ^ 2) ^ 2 * ε, by positivity, (|C| ^ 2) ^ 2 * (Fintype.card (artinGaloisDef_1040 g) ^ 2 + 1) ^ g, by positivity, fun τ m => ?_⟩
  obtain ⟨γ, r⟩ := matrix_linear_exists_lem_470 τ m
  obtain ⟨⟨i, d1⟩, d2, -⟩ := d _ ((MatrixLinearNs2372.matrix_linear_eq_lem_7884 g).2.1 _ _ _ c0 l r)
  rw [← norm_eq_lem_282 L γ m, nu_2]
  refine ⟨fun S s => ?_, fun β matrix_linear_eq_lem_4104 k => ?_⟩
  · rw [← matrix_linear_eq_lem_10220 γ m, mul_assoc, mul_comm (det _)]
    exact mul_le_mul (by have := d1.trans (norm_le_pi_norm _ i); gcongr) (h _ _ r (s.arithmeticAction γ)) e0.le (by positivity)
  have s : MatrixLinearNs1324 (fromRows 1 0 : Matrix (artinGaloisDef_1040 g) (Fin g) ℝ) := ⟨by simp [J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows],
    fun u v e => funext fun i => by simpa using congrFun e (.inl i), fromRows 1 0, by simp [fromRows_map]⟩
  have linear_recurrence_eq_lem_486 := low m (s.arithmeticAction γ⁻¹) matrix_linear_eq_lem_4104 k
  have linear_recurrence_eq_lem_500 := subsetLogPrice r.1 s.1
  rw [← matrix_linear_eq_lem_10220 γ m, matrix_norm_le_lem] at linear_recurrence_eq_lem_486
  rw [show core_arithmetic_eq_zero_lem_70 _ _ = 1 by simp [core_arithmetic_eq_zero_lem_70, matrixDef_792, fromRows_map, fromCols_mul_fromRows], norm_one, one_pow] at linear_recurrence_eq_lem_500
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (by have := (pi_norm_le_iff_of_nonneg (abs_nonneg C)).2 fun i => (d2 i).trans (le_abs_self C); gcongr)
    ((le_mul_of_one_le_left r.1.2.det_pos.le linear_recurrence_eq_lem_486).trans_eq (by rw [mul_assoc, linear_recurrence_eq_lem_500, mul_one])) r.1.2.det_pos.le (by positivity)

end PureShimura.CoreArithmeticNs3740.U
