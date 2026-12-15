import Proofs.CoreArithmetic.MatrixLinearNs6MatrixLinearEq
import Proofs.MatrixLinear.SMatrixLinearEqPart2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.MatrixLinearNs6
open Matrix PureShimura PureShimura.L MixedShimura.S
open MatrixLinearNs2372 (AbelianHeightsNs14 PolynomialRingsNs660 absDef_314 artinGaloisDef_132 coefficientNorm ArtinGaloisNs1088)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 IsMatrixLinearIffPred110 MatrixLinearNs2262 MatrixLinearNs1734)
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : SchemesCurvesNs262 n} {ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ} {τ : ArtinGaloisNs1088 g} {x y : IsPolynomialRingsEqPred490 n ℝ} {a : AbelianHeightsNs14 g ℝ}

theorem matrix_linear_lt_of_matrix_lem_6 {ι κ : Type} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (h : Q.PosDef) {V : Matrix ι κ ℝ} (z : V ≠ 0) :
    0 < (Vᵀ * Q * V).trace := by
  obtain ⟨j, c⟩ : ∃ j, V.col j ≠ 0 := by_contra fun c => z (Matrix.ext fun i j => congrFun (not_not.1 fun q => c ⟨j, q⟩) i)
  rw [Matrix.mul_assoc]
  exact Finset.sum_pos' (fun j _ => h.posSemidef.dotProduct_mulVec_nonneg (V.col j)) ⟨j, Finset.mem_univ j, h.dotProduct_mulVec_pos c⟩
theorem matrix_linear_eq_zero_lem_1270 (h : PolynomialRingsNs660 a) (c : ∀ b, PolynomialRingsNs660 b → a * b = b * a) : a = 0 := matrix_eq_lem_776 fun u => by
  have j := J_squared (Fin g) ℝ
  have e := c (vecMulVec u u * J (Fin g) ℝ) (by simp [PolynomialRingsNs660, J_transpose, mul_assoc])
  have e' : a * vecMulVec u u + vecMulVec u u * aᵀ = 0 := by
    rw [PolynomialRingsNs660] at h
    linear_combination (norm := noncomm_ring) (a * vecMulVec u u + vecMulVec u u * aᵀ) * j - e * J (Fin g) ℝ - vecMulVec u u * h * J (Fin g) ℝ
  have := congrArg (fun A => u ⬝ᵥ A *ᵥ a *ᵥ u) e'
  simp only [add_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    zero_mulVec, dotProduct_zero, dotProduct_mulVec u aᵀ, vecMul_transpose] at this
  have p : ∀ w : MatrixLinearNs2372.artinGaloisDef_1040 g → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain q | q := mul_eq_zero.1 (show (a *ᵥ u) ⬝ᵥ (a *ᵥ u) * (u ⬝ᵥ u) = 0 by
    nlinarith [mul_nonneg (p (a *ᵥ u)) (p u), mul_self_nonneg (u ⬝ᵥ a *ᵥ u)]) <;> simp [dotProduct_self_eq_zero.1 q]
theorem matrix_linear_eq_lem_10462 (c : ℝ) (a : AbelianHeightsNs14 g ℝ) : linearRecurrenceDef c a (0 : MatrixLinearNs2262 g r ℝ) 0 =
    reindex (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r) (fromBlocks a 0 0 (fromBlocks (-c • 1) 0 0 (c • 1))) := by simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920]
theorem matrix_linear_eq_lem_2180 {q a' : AbelianHeightsNs14 g ℝ} (e : aᵀ * q = -(q * a')) (c : ℝ) :
    (linearRecurrenceDef c a (0 : MatrixLinearNs2262 g r ℝ) 0)ᵀ * reindex (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r) (fromBlocks q 0 0 1) =
      -(reindex (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r) (fromBlocks q 0 0 1) * linearRecurrenceDef (-c) a' 0 0) := by
  simp only [matrix_linear_eq_lem_10462, transpose_submatrix, reindex_apply, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective j <;> simp [e]
def IsMatrixLinearExistsPred544 (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ) (τ : ArtinGaloisNs1088 g) (y : IsPolynomialRingsEqPred490 n ℝ) : Prop := τ ∈ absDef_314 g ∧ artinGaloisDef_56 ρ ℝ y = linearRecurrenceDef 0 ((2 : ℝ)⁻¹ • artinGaloisDef_132 τ) 0 0
namespace PolynomialRingsNs1260
variable (P : PolynomialRingsNs1260 𝔲 D ρ)
include P
theorem sum_eq_lem_32 {Q : AbelianHeightsNs14 (g + r) ℝ} (h : Q.PosDef) : ∃ H : CoreArithmeticNs1920 n ℝ, H.PosDef ∧
    ∀ x x', (artinGaloisDef_56 ρ ℝ x)ᵀ * Q = -(Q * artinGaloisDef_56 ρ ℝ x') → (ad D.L ℝ x)ᵀ * H = -(H * ad D.L ℝ x') := by
  obtain ⟨H, e⟩ : ∃ H : CoreArithmeticNs1920 n ℝ, ∀ u v, u ⬝ᵥ H *ᵥ v = ((artinGaloisDef_56 ρ ℝ u)ᵀ * Q * artinGaloisDef_56 ρ ℝ v * Q⁻¹).trace :=
    ⟨of fun i j => ((mvpolyPolyMvpolyDef_106 ℝ (ρ (Pi.single i 1)))ᵀ * Q * mvpolyPolyMvpolyDef_106 ℝ (ρ (Pi.single j 1)) * Q⁻¹).trace, fun u v => by
      simp only [matrix_linear_eq_lem_7934, transpose_sum, transpose_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, dotProduct, mulVec, of_apply,
        smul_eq_mul, mul_comm (v _)]⟩
  have s : Qᵀ = Q := h.1
  have s' : Q⁻¹ᵀ = Q⁻¹ := h.inv.1
  have i := mul_nonsing_inv Q h.det_pos.ne'.isUnit
  have i' := mul_eq_one_comm.1 i
  refine ⟨H, PosDef.of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial _).trans (mvpoly_poly_coeff_eq_lem_76 fun u v => ?_)) fun u z => ?_,
    fun x x' q => mvpoly_poly_coeff_eq_lem_76 fun u v => ?_⟩
  · rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, e, e, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, s, s']
    rw [trace_mul_comm, mul_assoc _ Q]
  · let f := reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := g + r) (n := g + r))
    have := LT.A.poly_exists_lem_24 (Q := f Q) (A := f (artinGaloisDef_56 ρ ℝ u)) (B := f (-(Q⁻¹ * (artinGaloisDef_56 ρ ℝ u)ᵀ * Q))) (h.submatrix finSumFinEquiv.symm.injective)
      (by rw [show (f (artinGaloisDef_56 ρ ℝ u))ᵀ = f (artinGaloisDef_56 ρ ℝ u)ᵀ from rfl, ← map_mul, ← map_mul, ← map_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc, i,
        one_mul]) fun c => z (P.matrix_inj_exists_lem_4 ((f.map_eq_zero_iff.1 c).trans (map_zero _).symm))
    rw [← map_mul, show ∀ A, (f A).trace = A.trace from fun A => Equiv.sum_comp finSumFinEquiv.symm fun i => A i i, mul_neg, trace_neg,
      neg_neg_iff_pos, mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc] at this
    rwa [star_trivial, e]
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, e, e, P.core_arithmetic_eq_lem_19390, P.core_arithmetic_eq_lem_19390,
      eq_neg_iff_add_eq_zero, ← trace_add, ← sub_eq_zero.2 (trace_mul_comm ((artinGaloisDef_56 ρ ℝ u)ᵀ * Q * artinGaloisDef_56 ρ ℝ v * Q⁻¹) (artinGaloisDef_56 ρ ℝ x)ᵀ), ← trace_sub,
      transpose_sub, transpose_mul, transpose_mul]
    generalize (artinGaloisDef_56 ρ ℝ u)ᵀ = U, (artinGaloisDef_56 ρ ℝ x)ᵀ = X, Q⁻¹ = Q' at *
    refine congrArg trace ?_
    linear_combination (norm := noncomm_ring) U * q * artinGaloisDef_56 ρ ℝ v * Q' - U * Q * artinGaloisDef_56 ρ ℝ v * (Q' * q * Q' - Q' * X * i - i' * artinGaloisDef_56 ρ ℝ x' * Q')
theorem convex_measure_le_lem_18 (M : IsMatrixLinearIffPred110) (l : coefficientNorm) (h : IsMatrixLinearExistsPred544 ρ τ y) : ConvexMeasureNs26 D y := by
  obtain ⟨core_arithmetic_le_lem_5742, xs, tensorLiouvilleDef_130, -⟩ := (l g).1 τ h.1
  have e := h.2
  rw [MatrixLinearNs2372.matrixMatrixDef_250] at tensorLiouvilleDef_130
  generalize artinGaloisDef_132 τ = X at core_arithmetic_le_lem_5742 xs tensorLiouvilleDef_130 e
  have matrixDef_400 : ∀ {κ : Type} (B : Matrix (MatrixLinearNs2372.artinGaloisDef_1040 g) κ ℝ), X * (X * B) = -B := fun B => by
    rw [← Matrix.mul_assoc, core_arithmetic_le_lem_5742, Matrix.neg_mul, Matrix.one_mul]
  have matrix_linear_eq_lem_4104 : ∀ {x c a v S}, artinGaloisDef_56 ρ ℝ x = linearRecurrenceDef c a v S →
      artinGaloisDef_56 ρ ℝ (ad D.L ℝ y *ᵥ x) = linearRecurrenceDef 0 ((2 : ℝ)⁻¹ • (X * a - a * X)) ((2 : ℝ)⁻¹ • (X * v)) 0 := fun q => by
    rw [P.core_arithmetic_eq_lem_6946 M e q]; simp [matrixLinearDef_962, smul_sub]
  have mvpolyPolyDef_720 : ∀ {x c a}, artinGaloisDef_56 ρ ℝ x = linearRecurrenceDef c a 0 0 → artinGaloisDef_56 ρ ℝ (matrixDef_210 D.L y *ᵥ x) = linearRecurrenceDef c (-(X * a * X)) 0 0 := fun q => by
    rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, matrix_linear_eq_lem_4104 (matrix_linear_eq_lem_4104 q), q, matrix_linear_eq_lem_9388 M,
      matrix_linear_eq_lem_9472 M, core_arithmetic_eq_lem_3184 M]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, matrixDef_400, core_arithmetic_le_lem_5742]
    exact ⟨by simp, by rw [mul_neg_one]; module, by simp, by simp⟩
  have sumDef_200 := (P.matrixLinearDef_936 M).2 ⟨_, _, e⟩
  refine ⟨sumDef_200, fun x m => ?_, ⟨fun i => ∑ j, mvpolyPolyMvpolyDef_106 ℝ (ρ (Pi.single i 1)) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inl j))) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j))),
    fun v m => ?_⟩, fun s m => P.matrix_inj_exists_lem_4 ?_⟩
  · obtain ⟨c, a, q⟩ := (P.matrixLinearDef_936 M).1 m
    refine ⟨P.matrix_inj_exists_lem_4 ?_, fun x0 k => ?_⟩
    · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, map_neg, matrix_linear_eq_lem_4104 (matrix_linear_eq_lem_4104 (matrix_linear_eq_lem_4104 q)), matrix_linear_eq_lem_4104 q, inj_eq_lem_498 M,
        core_arithmetic_eq_lem_3184 M]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, matrixDef_400, core_arithmetic_le_lem_5742, mul_neg, neg_mul, mul_one]
      exact ⟨by simp, by module, by simp, by simp⟩
    obtain ⟨H, hp, ha⟩ := P.sum_eq_lem_32 (Q := reindex (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r) (fromBlocks (-(J (Fin g) ℝ * X)) 0 0 1)) (PosDef.submatrix
      (PosDef.of_dotProduct_mulVec_pos (isHermitian_fromBlocks_iff.2 ⟨tensorLiouvilleDef_130.1, by simp, by simp, isHermitian_one⟩) fun u z => by
        rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
        simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
        by_cases c : u ∘ Sum.inl = 0
        · simpa [c] using PosDef.one.dotProduct_mulVec_pos (x := u ∘ Sum.inr) fun d => z (funext (Sum.rec (congrFun c) (congrFun d)))
        · exact add_pos_of_pos_of_nonneg (tensorLiouvilleDef_130.dotProduct_mulVec_pos c) (PosDef.one.posSemidef.dotProduct_mulVec_nonneg _))
      (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).symm.injective)
    have polynomialRingsDef_692 := (P.coreArithmeticDef_62 M q).1
    obtain ⟨z, rfl, q'⟩ : ∃ z, x = z - c • matrix_det_eq_lem_2 ℝ D.w ∧ artinGaloisDef_56 ρ ℝ z = linearRecurrenceDef 0 a 0 0 := ⟨x + c • matrix_det_eq_lem_2 ℝ D.w, by simp, by
      rw [map_add, map_smul, q, P.core_arithmetic_iff_lem_702 M, matrix_linear_eq_lem_9388 M, matrix_linear_eq_lem_9472 M]; simp⟩
    have a1 := ha z (matrixDef_210 D.L y *ᵥ z) (by
      rw [q', mvpolyPolyDef_720 q']
      simpa using matrix_linear_eq_lem_2180 (r := r) (a' := -(X * a * X)) (by
        rw [PolynomialRingsNs660] at polynomialRingsDef_692; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * core_arithmetic_le_lem_5742 * a * X - polynomialRingsDef_692 * X) 0)
    have a2 := ha (matrix_det_eq_lem_2 ℝ D.w) (-matrix_det_eq_lem_2 ℝ D.w) (by
      rw [map_neg, P.core_arithmetic_iff_lem_702 M, inj_eq_lem_498 M]; simpa using matrix_linear_eq_lem_2180 (r := r) (a := 0) (a' := 0) (by simp) (-1))
    have t : ∀ u, (matrixDef_210 D.L y *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_det_eq_lem_2 ℝ D.w = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_det_eq_lem_2 ℝ D.w := fun u => by
      rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, matrix_linear_eq_zero_lem_654, smul_zero, add_zero]
    have linear_recurrence_eq_lem_486 : z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_det_eq_lem_2 ℝ D.w = 0 := by
      have u := hp.det_pos.ne'.isUnit
      have := t z
      rw [matrix_linear_eq_lem_12614 z, ← trace_transpose, transpose_mul, ← mul_nonsing_inv_cancel_right H (_ * _) u, mul_assoc _ _ H, a1, mul_neg,
        ← mul_assoc, a2, matrix_linear_eq_lem_11984, mul_neg, neg_neg, neg_mul, trace_neg, mul_assoc H, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u,
        ← matrix_linear_eq_lem_12614, matrix_linear_eq_lem_2948 (matrix_det_eq_lem_2 ℝ D.w), t] at this
      linarith
    have linear_recurrence_eq_lem_500 : c * (matrix_det_eq_lem_2 ℝ D.w ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_det_eq_lem_2 ℝ D.w) = 0 := by simpa [linear_recurrence_eq_lem_486] using k
    have absDef_436 : matrixDef_210 D.L y *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w := P.matrix_inj_exists_lem_4 (by rw [mvpolyPolyDef_720 (P.core_arithmetic_iff_lem_702 M), P.core_arithmetic_iff_lem_702 M]; simp)
    have := LT.A.poly_exists_lem_24 hp a1 fun c0 => x0 (by
      obtain rfl : a = 0 := matrix_linear_eq_zero_lem_1270 polynomialRingsDef_692 fun b hb => by
        obtain ⟨u, p⟩ := P.combinatorics_graph_eq_lem_462 M 0 hb 0 isSymm_zero
        have := P.core_arithmetic_eq_lem_6946 M q' p
        rw [c0, zero_mulVec, map_zero, ← matrix_linear_eq_zero_lem_534 M, core_arithmetic_eq_lem_3184 M] at this
        exact sub_eq_zero.1 this.2.1.symm
      refine P.matrix_inj_exists_lem_4 (q.trans (.trans ((core_arithmetic_eq_lem_3184 M).2 ⟨(mul_eq_zero.1 linear_recurrence_eq_lem_500).symm.imp_left fun linear_recurrence_eq_lem_320 => ?_, rfl, rfl, rfl⟩)
        ((matrix_linear_eq_zero_lem_534 M).trans (map_zero _).symm)))
      obtain ⟨u, p⟩ := P.combinatorics_graph_eq_lem_462 M (0 : ℝ) abs_prod_exists_lem_2 0 isSymm_one
      have := P.core_arithmetic_eq_lem_6946 M (P.core_arithmetic_iff_lem_702 M) p
      rw [show ad D.L ℝ (matrix_det_eq_lem_2 ℝ D.w) = 0 from by_contra fun c1 => (LT.A.poly_exists_lem_24 hp a2 c1).ne (by
        rw [← matrix_linear_eq_lem_12614, mulVec_neg, dotProduct_neg, linear_recurrence_eq_lem_320, neg_zero]), zero_mulVec, map_zero, ← matrix_linear_eq_zero_lem_534 M, core_arithmetic_eq_lem_3184 M] at this
      exact by_contra fun abelianHeightsDef_526 => by simpa [matrixLinearDef_962] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero abelianHeightsDef_526⟩) ⟨0, Nat.pos_of_ne_zero abelianHeightsDef_526⟩)
    rw [← matrix_linear_eq_lem_12614] at this
    change _ ⬝ᵥ (_ * matrixDef_210 D.L y) *ᵥ _ < 0
    rw [← mulVec_mulVec, mulVec_sub, mulVec_smul, absDef_436, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, k, sub_dotProduct,
      smul_dotProduct, matrix_linear_eq_lem_2948 (matrix_det_eq_lem_2 ℝ D.w), t, linear_recurrence_eq_lem_486]
    simpa using this
  · obtain ⟨V, q⟩ := (P.sum_eq_lem_26 M).1 m
    refine ⟨P.matrix_inj_exists_lem_4 ?_, fun v0 => ?_⟩
    · rw [smul_mulVec, pow_two, ← mulVec_mulVec, map_smul, map_neg, matrix_linear_eq_lem_4104 (matrix_linear_eq_lem_4104 q), q, inj_eq_lem_498 M, matrix_linear_eq_lem_9388 M, core_arithmetic_eq_lem_3184 M]
      exact ⟨by simp, by simp, by rw [Matrix.mul_smul, matrixDef_400]; module, by simp⟩
    have := matrix_linear_lt_of_matrix_lem_6 tensorLiouvilleDef_130 (V := V) fun c => v0 (P.matrix_inj_exists_lem_4 (by rw [q, c, matrix_linear_eq_zero_lem_534 M, map_zero]))
    refine this.trans_eq (.trans ?_ (?_ : ∑ j, artinGaloisDef_56 ρ ℝ (ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inl j)))
      (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = _))
    · simp only [P.core_arithmetic_eq_lem_6946 M q (matrix_linear_eq_lem_4104 q), core_arithmetic_iff_lem_266]
      refine congrArg trace ?_
      simp only [matrixLinearDef_962, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Vᵀ,
        eq_neg_of_add_eq_zero_left xs, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
      module
    · simp only [matrix_linear_eq_lem_7934, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm.trans (by simp only [mul_comm])
  · obtain ⟨S, q⟩ := (P.coreArithmeticDef_14 M).1 m
    rw [matrix_linear_eq_lem_4104 q, map_zero, ← matrix_linear_eq_zero_lem_534 M]; simp
end PolynomialRingsNs1260
end MixedShimura.MatrixLinearNs6
