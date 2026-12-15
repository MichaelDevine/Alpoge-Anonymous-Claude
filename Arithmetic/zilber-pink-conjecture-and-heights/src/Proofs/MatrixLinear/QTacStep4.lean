import Proofs.PolynomialRings.CoreArithmeticNs1968CoeffStruct6
import Proofs.MatrixLinear.CoreArithmeticNs2402PolynomialRingsExists
import Proofs.CoreArithmetic.LPolyCoeffNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.Q
open Matrix Complex PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.L
variable {D : PolynomialRingsNs280} {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q q' : CoreArithmeticNs1920 s.s.N ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
  {c z : IsPolynomialRingsEqPred490 s.s.N ℂ}

variable (s) in
theorem tac_step_4 : ArtinGaloisNs636 s.H s.μ ℂ := (⟨s.hH.1.matrix_linear_mem_lem_2370.isUnit, by norm_num, fun i => by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ : ArtinGaloisNs636 s.H s.μ ℚ).map (Rat.castHom ℂ)
variable (s) in
def coeff_eq_lem_2 : IsPolynomialRingsEqPred490 s.s.N ℂ := I • (tac_step_4 s).h
theorem matrix_linear_eq_zero_lem_1454 : CoreArithmeticNs158 s.H.L (coeff_eq_lem_2 s) ∧ coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L (coeff_eq_lem_2 s)) = MatrixLinearNs16 s.H (-s.μ) ℂ ∧ coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L (coeff_eq_lem_2 s)) = MatrixLinearNs16 s.H s.μ ℂ := by
  have t : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1 := fun i => by
    have := abs_le.1 ((tac_step_4 s).w i); omega
  rw [CoreArithmeticNs158, IsPolyCoeffNatDegNeZeroPred, coeff_eq_lem_2, matrix_linear_eq_zero_lem_1314, ArtinGaloisNs636.linear_recurrence_eq_lem_392, smul_smul, I_mul_I, neg_one_smul]
  simp only [coreArithmeticDef_2384, coreArithmeticDef_1290, PolynomialRingsNs1498, MatrixLinearNs16, diagonal_neg, diagonal_mul_diagonal, diagonal_sub, diagonal_add, ← diagonal_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg diagonal (funext fun i => ?_) <;> rcases t i with h | h | h <;>
    norm_num [h, dotProduct_neg]
theorem matrix_linear_eventually_lem_2 {n : ℕ} (L : MatrixMatrixSumStruct n) (c : IsPolynomialRingsEqPred490 n ℂ) : (coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred L c))ᵀ * matrix_linear_mem_lem_2370 L ℂ = matrix_linear_mem_lem_2370 L ℂ * coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred L c) := by
  have a : (IsPolyCoeffNatDegNeZeroPred L c)ᵀ * matrix_linear_mem_lem_2370 L ℂ = -(matrix_linear_mem_lem_2370 L ℂ * IsPolyCoeffNatDegNeZeroPred L c) := by
    rw [IsPolyCoeffNatDegNeZeroPred, transpose_smul, smul_mul_assoc, matrix_linear_eq_lem_290, mul_smul_comm, smul_neg]
  rw [coreArithmeticDef_2384, coreArithmeticDef_1290, transpose_smul, smul_mul_assoc, mul_smul_comm, transpose_sub, transpose_mul]
  exact congrArg _ (by linear_combination (norm := noncomm_ring) (IsPolyCoeffNatDegNeZeroPred L c)ᵀ * a - a * IsPolyCoeffNatDegNeZeroPred L c - a)
theorem core_arithmetic_le_lem_5026 : CoreArithmeticNs3786 s.H.L (coeff_eq_lem_2 s) z ↔ MatrixLinearNs16 s.H (-s.μ) ℂ *ᵥ z = z := by rw [CoreArithmeticNs3786, matrix_linear_eq_zero_lem_1454.2.1]
theorem matrix_linear_iff_lem_392 {c' : IsPolynomialRingsEqPred490 s.s.N ℂ} : coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L c') * coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L c) = coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L c) ↔
    coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L c) * coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L c') = coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L c) := by
  simpa only [one_mul, mul_one] using det_sum_exists_lem (g := 1) (g' := 1) (tac_step_4 s).k (matrix_linear_eventually_lem_2 _ c) (matrix_linear_eventually_lem_2 _ c') (by simp)
theorem matrix_linear_iff_lem_258 (IsCoreArithmeticLtPred24 : CoreArithmeticNs158 s.H.L c) : CoreArithmeticNs3786 s.H.L (coeff_eq_lem_2 s) (coeff_eq_lem_2 s - c) ↔ MatrixLinearNs16 s.H (-s.μ) ℂ * coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L c) = coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L c) ∧
    MatrixLinearNs16 s.H s.μ ℂ * coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L c) = MatrixLinearNs16 s.H s.μ ℂ := by
  have pp : ∀ {c}, CoreArithmeticNs158 s.H.L c → ∀ v, CoreArithmeticNs3786 s.H.L c (coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L c) *ᵥ v) := fun {c} h v => by
    rw [CoreArithmeticNs3786, mulVec_mulVec]
    refine congrArg (· *ᵥ v) ?_
    unfold CoreArithmeticNs158 at h
    simp only [coreArithmeticDef_2384, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, h]
    module
  rw [← matrix_linear_eq_zero_lem_1454.2.1, ← matrix_linear_eq_zero_lem_1454.2.2]
  refine ⟨fun u => ⟨ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.statement_type_bridge matrix_linear_eq_zero_lem_1454.1 IsCoreArithmeticLtPred24 _).2 (pp IsCoreArithmeticLtPred24 v)),
    matrix_linear_iff_lem_392.1 (ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.statement_type_bridge matrix_linear_eq_zero_lem_1454.1 IsCoreArithmeticLtPred24 _).1 (pp matrix_linear_eq_zero_lem_1454.1 v)))⟩,
    fun ⟨a, b⟩ => ?_⟩
  have a' := matrix_linear_iff_lem_392.1 a
  have b' := matrix_linear_iff_lem_392.2 b
  have e : ad s.H.L ℂ (I • (coeff_eq_lem_2 s - c)) = coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L (coeff_eq_lem_2 s)) - coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L c) + (coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L c) - coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L (coeff_eq_lem_2 s))) := by
    rw [matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_7996, smul_sub, ← IsPolyCoeffNatDegNeZeroPred, ← IsPolyCoeffNatDegNeZeroPred]
    simp only [coreArithmeticDef_2384, coreArithmeticDef_1290]
    module
  rw [matrix_linear_eq_zero_lem_1454.2.1] at a b' e
  rw [matrix_linear_eq_zero_lem_1454.2.2] at a' b e
  have w := fun i => abs_le.1 ((tac_step_4 s).w i)
  suffices k : IsMultiplicativeSpectrumPoint s.H {v | 1 ≤ v ⬝ᵥ s.μ} (ad s.H.L ℂ (I • (coeff_eq_lem_2 s - c))) from core_arithmetic_le_lem_5026.2 (matrix_linear_eq_zero_lem_504 (Λ := ⊤) fun i n => ⟨by
    have : 1 ≤ s.H.wt i ⬝ᵥ s.μ := (tac_step_4 s).schemesCurvesDef_666 k i (mul_ne_zero I_ne_zero n)
    have := w i
    rw [dotProduct_neg]; omega, trivial⟩)
  rw [e]
  refine IsMultiplicativeSpectrumPoint.add (fun i j n => ?_) fun i j n => ?_
  · have h1 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans (congrArg₂ (· - ·) CoreArithmeticNs170 a')) i j
    have h2 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans ((congrArg₂ (· - ·) CoreArithmeticNs170 b).trans (sub_self _))) i j
    generalize MatrixLinearNs16 s.H s.μ ℂ - coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L c) = X at n h1 h2
    simp only [MatrixLinearNs16, mul_diagonal, diagonal_mul, Matrix.zero_apply] at h1 h2
    have := w i
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
  · have h1 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans (congrArg₂ (· - ·) a CoreArithmeticNs170)) i j
    have h2 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans ((congrArg₂ (· - ·) b' CoreArithmeticNs170).trans (sub_self _))) i j
    generalize coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L c) - MatrixLinearNs16 s.H (-s.μ) ℂ = X at n h1 h2
    simp only [MatrixLinearNs16, mul_diagonal, diagonal_mul, Matrix.zero_apply, dotProduct_neg] at h1 h2
    have := w j
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
theorem matrix_linear_iff_lem_928 (a : MatrixLinearNs2814 s.H.L q) (e : q * q' = 1) : CoreArithmeticNs3732 s.H s.μ q ↔ CoreArithmeticNs3786 s.H.L (coeff_eq_lem_2 s) (coeff_eq_lem_2 s - q *ᵥ coeff_eq_lem_2 s) := by
  have e' := mul_eq_one_comm.1 e
  rw [matrix_linear_iff_lem_258 (a.IsCoreArithmeticLtPred24 e matrix_linear_eq_zero_lem_1454.1), a.IsPolyCoeffNatDegNeZeroPred e, core_arithmetic_eq_lem_17558 e', core_arithmetic_eq_lem_15668 e', matrix_linear_eq_zero_lem_1454.2.1, matrix_linear_eq_zero_lem_1454.2.2, (tac_step_4 s).matrix_iff_lem_112]
  exact ⟨fun ⟨h, k⟩ => ⟨by rw [← mul_assoc, k], by rw [← mul_assoc, ← mul_assoc, h, mul_assoc, e, mul_one]⟩, fun ⟨h, k⟩ =>
    ⟨by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) k,
      by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) h⟩⟩

variable (E S) in
structure CoreArithmeticStepNs2 : Prop where
  sum_eq_lem_1098 : ∀ z, E *ᵥ S *ᵥ z = z
  matrix_linear_eq_lem_13958 : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v
  as : ∀ a z, ad D.L ℂ a *ᵥ S *ᵥ z = S *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z
  ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ v = 0
theorem surj_iff_lem_2 {v : IsPolynomialRingsEqPred490 D.n ℂ} (k : ∀ z, z ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem)
  (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
theorem matrix_linear_exists_of_surj_lem_2 (u : Function.Surjective E.mulVec) (matrix_linear_eq_lem_13958 : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v)
    (ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.artinGaloisDef_152 y *ᵥ v = 0) : ∃ S, CoreArithmeticStepNs2 E S := by
  obtain ⟨T, t⟩ : ∃ T : Matrix (Fin D.n) (Fin s.s.N) ℂ, ∀ v z, v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ T *ᵥ z = (E *ᵥ v) ⬝ᵥ matrix_linear_mem_lem_2370 s.H.L ℂ *ᵥ z :=
    ⟨(matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * (Eᵀ * matrix_linear_mem_lem_2370 s.H.L ℂ), fun v z => by
      rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_14 D.mem).isUnit, ← mulVec_mulVec, dotProduct_mulVec v,
        vecMul_transpose]⟩
  have as : ∀ a z, ad D.L ℂ a *ᵥ T *ᵥ z = T *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z := fun a z => sub_eq_zero.1 (surj_iff_lem_2 fun v => by
    rw [mulVec_sub, dotProduct_sub, t, ← neg_neg (v ⬝ᵥ _), ← matrix_eq_lem_1636, t, matrix_linear_eq_lem_13958, matrix_eq_lem_1636, neg_neg, sub_self])
  obtain ⟨R, r⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (E * T).mulVecLin).2 fun z e =>
    (tac_step_4 s).core_arithmetic_eq_of_tendsto_lem fun y => by
      obtain ⟨v, rfl⟩ := u y
      rw [mulVecLin_apply, ← mulVec_mulVec] at e
      refine (t v z).symm.trans ((matrix_linear_eq_lem_12614 _ _).trans (isNilpotent_trace_of_isNilpotent
        ⟨2, ext_iff_mulVec.2 fun w => ?_⟩).eq_zero)
      rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 _ w, as, mulVec_neg, as, mulVec_neg, as, e, sum_eq_zero_lem_176]
      simp)).exists_right_inv
  have l : ∀ z, R *ᵥ E *ᵥ T *ᵥ z = z := fun z => by
    rw [mulVec_mulVec z, mulVec_mulVec, mul_eq_one_comm.1 r, one_mulVec]
  have r' : ∀ z, E *ᵥ T *ᵥ R *ᵥ z = z := fun z => by rw [mulVec_mulVec _ E, mulVec_mulVec, r, one_mulVec]
  exact ⟨T * R, fun z => by rw [← mulVec_mulVec, r'], matrix_linear_eq_lem_13958, fun a z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, as, ← l (_ *ᵥ R *ᵥ z), ← as, matrix_linear_eq_lem_13958, r'], ker⟩
namespace CoreArithmeticStepNs2
variable (h : CoreArithmeticStepNs2 E S)
include h
theorem polynomialRingsDef_692 (z : IsPolynomialRingsEqPred490 s.s.N ℂ) (v : IsPolynomialRingsEqPred490 D.n ℂ) : ad D.L ℂ (S *ᵥ z) *ᵥ v = S *ᵥ ad s.H.L ℂ z *ᵥ E *ᵥ v := by
  rw [matrix_eq_lem_1910, h.as, matrix_eq_lem_1910, mulVec_neg, neg_neg]
theorem polynomial_rings_eq_lem_2330 (m : y ∈ D.X) : S *ᵥ E *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y := sub_eq_zero.1 (surj_iff_lem_2 fun z => by
  rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_7996, (ext_iff_mulVec.2 fun v => by
    rw [h.polynomialRingsDef_692, ← h.as, eq_comm, ← sub_eq_zero, ← mulVec_sub]
    exact (h.ker _).1 (by rw [mulVec_sub, h.sum_eq_lem_1098, sub_self]) y m : ad D.L ℂ (S *ᵥ E *ᵥ mvpoly_poly_eq_lem_10 y) = ad D.L ℂ (mvpoly_poly_eq_lem_10 y)), sub_self,
    mul_zero, trace_zero])
theorem matrix_linear_eq_lem_6418 (a v : IsPolynomialRingsEqPred490 D.n ℂ) : E *ᵥ coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred D.L a) *ᵥ v = coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v ∧
    E *ᵥ coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred D.L a) *ᵥ v = coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v := by
  simp only [coreArithmeticDef_2384, coreArithmeticDef_1290, IsPolyCoeffNatDegNeZeroPred, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.matrix_linear_eq_lem_13958, and_self]
theorem matrix_linear_eq_lem_954 (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L (E *ᵥ mvpoly_poly_eq_lem_10 y)) * E = E * D.mvpoly_poly_coeff_ne_zero_lem y ∧ coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L (E *ᵥ mvpoly_poly_eq_lem_10 y)) * E = E * D.pm y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, core_arithmetic_iff_lem_1020, core_arithmetic_eq_lem_25652, h.matrix_linear_eq_lem_6418, implies_true, and_self]
theorem matrix_linear_eq_lem_8184 (a : IsPolynomialRingsEqPred490 D.n ℂ) (z : IsPolynomialRingsEqPred490 s.s.N ℂ) : coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred D.L a) *ᵥ S *ᵥ z = S *ᵥ coreArithmeticDef_2384 (IsPolyCoeffNatDegNeZeroPred s.H.L (E *ᵥ a)) *ᵥ z ∧
    coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred D.L a) *ᵥ S *ᵥ z = S *ᵥ coreArithmeticDef_1290 (IsPolyCoeffNatDegNeZeroPred s.H.L (E *ᵥ a)) *ᵥ z := by
  simp only [coreArithmeticDef_2384, coreArithmeticDef_1290, IsPolyCoeffNatDegNeZeroPred, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.as, and_self]
theorem IsCoreArithmeticLtPred24 (m : y ∈ D.X) : CoreArithmeticNs158 s.H.L (E *ᵥ mvpoly_poly_eq_lem_10 y) := ext_iff_mulVec.2 fun z => by
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ m) : CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 y))
  simpa only [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, ← mulVec_mulVec, mulVec_smul, h.matrix_linear_eq_lem_13958, h.sum_eq_lem_1098] using this
theorem polynomial_rings_eq_lem_90 (a : MatrixLinearNs2814 s.H.L q) (e : q * q' = 1) : CoreArithmeticStepNs2 (q * E) (S * q') := by
  refine ⟨fun z => ?_, fun b v => ?_, fun b z => ?_, fun v => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h.sum_eq_lem_1098, mulVec_mulVec, e, one_mulVec]
  · simp only [← mulVec_mulVec, h.matrix_linear_eq_lem_13958, a.matrix_linear_le_of_matrix_lem_2]
  · simp only [← mulVec_mulVec, h.as, (a.core_arithmetic_eq_lem_90 e).matrix_linear_le_of_matrix_lem_2]
    rw [mulVec_mulVec _ q', mul_eq_one_comm.1 e, one_mulVec]
  · rw [← h.ker, ← mulVec_mulVec]
    exact map_eq_zero_iff q.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
end CoreArithmeticStepNs2
theorem matrix_linear_iff_lem_922 (m : y ∈ D.X) : CoreArithmeticNs3762.Frame s.s y E ↔ (∃ S, CoreArithmeticStepNs2 E S) ∧ CoreArithmeticNs3786 s.H.L (coeff_eq_lem_2 s) (coeff_eq_lem_2 s - E *ᵥ mvpoly_poly_eq_lem_10 y) := by
  have complexAnalyticDef_38 : ∀ a, s.H.wt a ⬝ᵥ -s.μ = -1 ↔ s.s.w a = 2 := fun a => by
    have := s.hH.2.2 a; rw [dotProduct_neg, Fin.ext_iff, Fin.val_two]; omega
  have polynomial_rings_lt_lem_158 : ∀ a, s.H.wt a ⬝ᵥ s.μ = -1 ↔ s.s.w a = 0 := fun a => by
    have := s.hH.2.2 a; rw [Fin.ext_iff, Fin.val_zero]; omega
  have k : ∀ S, CoreArithmeticStepNs2 E S → (CoreArithmeticNs3786 s.H.L (coeff_eq_lem_2 s) (coeff_eq_lem_2 s - E *ᵥ mvpoly_poly_eq_lem_10 y) ↔
      ∀ a, (s.s.w a ≠ 2 → E a ᵥ* D.mvpoly_poly_coeff_ne_zero_lem y = 0) ∧ (s.s.w a = 0 → E a ᵥ* D.pm y = E a)) := fun S h => by
    have c : ∀ P Q : CoreArithmeticNs1920 s.s.N ℂ, P * E = Q * E ↔ P = Q := fun P Q => ⟨fun e => ext_iff_mulVec.2 fun z => by
      rw [← h.sum_eq_lem_1098 z, mulVec_mulVec (S *ᵥ z), e, mulVec_mulVec (S *ᵥ z)], fun e => by rw [e]⟩
    rw [matrix_linear_iff_lem_258 (h.IsCoreArithmeticLtPred24 m), ← c (_ * coreArithmeticDef_2384 _), ← c (_ * coreArithmeticDef_1290 _), Matrix.mul_assoc, Matrix.mul_assoc, (h.matrix_linear_eq_lem_954 y).1, (h.matrix_linear_eq_lem_954 y).2,
      forall_and]
    refine and_congr ?_ ?_ <;> simp only [← Matrix.ext_iff, MatrixLinearNs16, diagonal_mul, complexAnalyticDef_38, polynomial_rings_lt_lem_158] <;>
      refine forall_congr' fun a => ?_ <;> split_ifs with b <;> simp [b, funext_iff, mul_apply', vecMul, eq_comm]
  rw [CoreArithmeticNs3762.Frame, ← s.hH.2.1]
  refine ⟨fun ⟨a, b, c, _, d⟩ => ?_, fun ⟨⟨S, h⟩, u⟩ => ?_⟩
  · obtain ⟨S, h⟩ := matrix_linear_exists_of_surj_lem_2 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin)
      (a.trans (Module.finrank_fin_fun ℂ).symm))) (fun a v => by rw [mulVec_mulVec, b, mulVec_mulVec]) c
    exact ⟨⟨S, h⟩, (k S h).2 d⟩
  have r : ∀ P : CoreArithmeticNs1920 s.s.N ℂ, (P * E).rank = P.rank := fun P => (rank_mul_le_left _ _).antisymm ((congrArg rank
    (ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, h.sum_eq_lem_1098])).trans_le (rank_mul_le_left _ S))
  refine ⟨by rw [← Matrix.one_mul E, r, rank_one, Fintype.card_fin], fun a => ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, h.matrix_linear_eq_lem_13958, mulVec_mulVec], h.ker, ?_, (k S h).1 u⟩
  obtain ⟨a, b⟩ := (matrix_linear_iff_lem_258 (h.IsCoreArithmeticLtPred24 m)).1 u
  rw [← matrix_linear_eq_zero_lem_1454.2.2, ← matrix_linear_iff_lem_392, matrix_linear_eq_zero_lem_1454.2.1] at b
  rw [← (h.matrix_linear_eq_lem_954 y).1, r, ((congrArg rank a.symm).trans_le (rank_mul_le_left _ _)).antisymm
      ((congrArg rank b.symm).trans_le (rank_mul_le_left _ _)), ← rank_transpose,
    ← rank_mul_eq_left_of_isUnit_det _ _ (tac_step_4 s).k, matrix_eq_zero_lem_24, rank_mul_eq_right_of_isUnit_det _ _ (tac_step_4 s).k, MatrixLinearNs16, rank_diagonal]
  exact (Fintype.card_congr (s.s.low.trans (Equiv.subtypeEquivRight fun a => by simp [polynomial_rings_lt_lem_158])).symm).trans (Fintype.card_fin _)

variable (E S) in
def lift (q : CoreArithmeticNs1920 s.s.N ℂ) : CoreArithmeticNs1920 D.n ℂ := S * q * E + (1 - S * E)
theorem mvpoly_poly_eq_lem_922 (v : IsPolynomialRingsEqPred490 D.n ℂ) : lift E S q *ᵥ v = S *ᵥ q *ᵥ E *ᵥ v + (v - S *ᵥ E *ᵥ v) := by
  simp only [lift, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
theorem core_arithmetic_eq_lem_198 : lift E S 1 = 1 := by rw [lift, Matrix.mul_one, add_sub_cancel]
theorem CoreArithmeticStepNs2.mvpoly_poly_eq_lem_790 (h : CoreArithmeticStepNs2 E S) (v : IsPolynomialRingsEqPred490 D.n ℂ) : E *ᵥ lift E S q *ᵥ v = q *ᵥ E *ᵥ v := by
  simp only [mvpoly_poly_eq_lem_922, mulVec_add, mulVec_sub, h.sum_eq_lem_1098, sub_self, add_zero]
theorem CoreArithmeticStepNs2.matrix_linear_eq_lem_102 (h : CoreArithmeticStepNs2 E S) : lift E S q * lift E S q' = lift E S (q * q') := ext_iff_mulVec.2 fun v => by
  rw [← mulVec_mulVec, mvpoly_poly_eq_lem_922, h.mvpoly_poly_eq_lem_790, mvpoly_poly_eq_lem_922, mvpoly_poly_eq_lem_922, ← mulVec_mulVec, add_sub_cancel_left]
theorem CoreArithmeticStepNs2.matrix_linear_iff_lem_750 (h : CoreArithmeticStepNs2 E S) (a : MatrixLinearNs2814 s.H.L q) : MatrixLinearNs2814 D.L (lift E S q) := fun b => ext_iff_mulVec.2 fun v => by
  simp only [← mulVec_mulVec, mvpoly_poly_eq_lem_922, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7996, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, h.as, h.polynomialRingsDef_692, h.matrix_linear_eq_lem_13958,
    h.sum_eq_lem_1098, a.matrix_linear_le_of_matrix_lem_2]
  abel
theorem CoreArithmeticStepNs2.matrix_linear_iff_lem_826 (h : CoreArithmeticStepNs2 E S) (f : CoreArithmeticNs3786 s.H.L (coeff_eq_lem_2 s) (coeff_eq_lem_2 s - E *ᵥ mvpoly_poly_eq_lem_10 y)) (m : y ∈ D.X) (a : MatrixLinearNs2814 s.H.L q) (e : q * q' = 1) :
    x ∈ D.X ∧ CoreArithmeticNs3762.Frame s.s x (q' * E) ↔ N.IsTensorLiouvilleMemPred2 D (lift E S q) y x := and_congr_right fun k => by
  have e' := mul_eq_one_comm.1 e
  have h' := h.polynomial_rings_eq_lem_90 (a.core_arithmetic_eq_lem_90 e) e'
  have c : ∀ z, q *ᵥ q' *ᵥ z = z := fun z => by rw [mulVec_mulVec, e, one_mulVec]
  rw [matrix_linear_iff_lem_922 k, and_iff_right ⟨_, h'⟩, core_arithmetic_iff_lem_1020]
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := congrArg (S *ᵥ ·) (a.up e ((u.statement_type_bridge matrix_linear_eq_zero_lem_1454.1 (h'.IsCoreArithmeticLtPred24 k) _).1 (f.core_arithmetic_prop_lem_12 u)))
    simp only [← mulVec_mulVec, c, ← (h.matrix_linear_eq_lem_8184 _ _).1, sub_sub_sub_cancel_left] at this
    rwa [mulVec_sub q, c, mulVec_sub S, h.polynomial_rings_eq_lem_2330 k, ← add_zero (S *ᵥ _), ← sub_self (mvpoly_poly_eq_lem_10 y), ← congrArg (mvpoly_poly_eq_lem_10 y - ·) (h.polynomial_rings_eq_lem_2330 m),
      ← mvpoly_poly_eq_lem_922] at this
  · have := (a.core_arithmetic_eq_lem_90 e).up e' ((h.matrix_linear_eq_lem_6418 _ _).1.symm.trans (congrArg (E *ᵥ ·) u))
    rw [mulVec_sub, h.mvpoly_poly_eq_lem_790, mulVec_sub, mulVec_mulVec _ q' q, e', one_mulVec, mulVec_mulVec] at this
    simpa only [sub_sub_sub_eq, add_sub_add_right_eq_sub, sub_add_cancel, sub_sub, add_sub_cancel] using
      f.core_arithmetic_prop_lem_12 ((f.statement_type_bridge matrix_linear_eq_zero_lem_1454.1 (h.IsCoreArithmeticLtPred24 m) _).2 ((this.statement_type_bridge (h'.IsCoreArithmeticLtPred24 k) (h.IsCoreArithmeticLtPred24 m) _).1 this))

end PureShimura.CoreArithmeticNs1968.Q
