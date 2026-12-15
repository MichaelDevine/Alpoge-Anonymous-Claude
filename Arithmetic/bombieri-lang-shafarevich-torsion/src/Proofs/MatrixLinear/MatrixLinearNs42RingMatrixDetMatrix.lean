import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixLinearNs42
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixDetMatrixDef_16 (E a : Matrix ι ι ℤ) : Matrix ι ι ℤ := E.det • (E.adjugate * aᵀ * E)

section ring
variable {R : Type} [CommRing R]
theorem det_eq_of_matrix_lem_178 {E p q a : Matrix ι ι R} (hE : E * p = q * E) (ha : aᵀ * q = q * aᵀ) :
    E.det • (E.adjugate * aᵀ * E) * p = p * (E.det • (E.adjugate * aᵀ * E)) := by
  have k : E.det • (E.adjugate * q) = E.det • (p * E.adjugate) := by
    calc E.det • (E.adjugate * q) = E.adjugate * q * (E * E.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = E.adjugate * (q * E) * E.adjugate := by simp only [Matrix.mul_assoc]
      _ = E.adjugate * (E * p) * E.adjugate := by rw [hE]
      _ = E.adjugate * E * p * E.adjugate := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  calc E.det • (E.adjugate * aᵀ * E) * p = E.det • (E.adjugate * (aᵀ * q) * E) := by
        rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc, hE]
    _ = E.det • (E.adjugate * q) * aᵀ * E := by rw [ha]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = E.det • (p * E.adjugate) * aᵀ * E := by rw [k]
    _ = _ := by simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem det_eq_of_matrix_lem_30 (E a : Matrix ι ι ℤ) :
    IsAbsPropPred2 R (matrixDetMatrixDef_16 E a) = (IsAbsPropPred2 R E).det • ((IsAbsPropPred2 R E).adjugate * (IsAbsPropPred2 R a)ᵀ * IsAbsPropPred2 R E) := by
  have e : IsAbsPropPred2 R E.adjugate = (IsAbsPropPred2 R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (IsAbsPropPred2 R E).det := (Int.castRingHom R).map_det E
  have t : IsAbsPropPred2 R aᵀ = (IsAbsPropPred2 R a)ᵀ := by ext; simp
  have s : ∀ (c : ℤ) (X : Matrix ι ι ℤ), IsAbsPropPred2 R (c • X) = (c : R) • IsAbsPropPred2 R X := fun c X => by
    ext; simp only [IsAbsPropPred2, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [matrixDetMatrixDef_16, s, matrix_eq_lem_372, matrix_eq_lem_372, t, e, d]

theorem matrix_eq_lem_1348 (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (IsAbsPropPred2 R a).trace :=
  AddMonoidHom.map_trace (Int.castRingHom R) a
end ring

def absDef_436 {R : Type} [CommRing R] (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace

open scoped MatrixOrder in
theorem matrix_linear_lt_of_matrix_lem {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < absDef_436 E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [absDef_436, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

variable {Γ : Type} [Group Γ]

theorem matrix_linear_mem_of_matrix_lem_18 {L : WittSubspaceNs1120 Γ ι} {χ : Γ → CoreArithmeticNs2548} {E : Matrix ι ι ℤ} {Δ : Subgroup Γ} (hinv : MatrixLinearNs92 χ L E)
    {a : Matrix ι ι ℤ} (ha : a ∈ Hom L L Δ) : matrixDetMatrixDef_16 E a ∈ Hom L L Δ := by
  obtain ⟨-, ⟨mvpolyPolySumDef_28, hQ⟩, hE⟩ := hinv
  refine ⟨?_, fun s hs => ?_⟩
  · have sym : (L.jᵀ * IsAbsPropPred2 ℝ E)ᵀ = L.jᵀ * IsAbsPropPred2 ℝ E := by
      have := hQ.1
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have sk : (IsAbsPropPred2 ℝ E)ᵀ = -IsAbsPropPred2 ℝ E := by
      rw [← matrix_eq_lem_2754, ← mvpolyPolySumDef_28]; ext; simp
    rw [transpose_mul, transpose_transpose, sk] at sym
    have h_coeff_hyp_8 : IsAbsPropPred2 ℝ E * L.j = -L.jᵀ * IsAbsPropPred2 ℝ E := by rw [Matrix.neg_mul, ← sym, Matrix.neg_mul, neg_neg]
    have hc : (IsAbsPropPred2 ℝ a)ᵀ * -L.jᵀ = -L.jᵀ * (IsAbsPropPred2 ℝ a)ᵀ := by
      rw [Matrix.mul_neg, Matrix.neg_mul, ← transpose_mul, ← transpose_mul, ha.1]
    rw [det_eq_of_matrix_lem_30]
    exact det_eq_of_matrix_lem_178 h_coeff_hyp_8 hc
  · have m1 : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have t : (L.ρ s⁻¹)ᵀ * (L.ρ s)ᵀ = 1 := by rw [← transpose_mul, m1, transpose_one]
    have h_step_hyp_59776 : IsAbsPropPred2 CoreArithmeticNs2548 E * L.ρ s = (χ s • (L.ρ s⁻¹)ᵀ) * IsAbsPropPred2 CoreArithmeticNs2548 E := by
      calc IsAbsPropPred2 CoreArithmeticNs2548 E * L.ρ s = (L.ρ s⁻¹)ᵀ * (L.ρ s)ᵀ * IsAbsPropPred2 CoreArithmeticNs2548 E * L.ρ s := by rw [t, Matrix.one_mul]
        _ = (L.ρ s⁻¹)ᵀ * ((L.ρ s)ᵀ * IsAbsPropPred2 CoreArithmeticNs2548 E * L.ρ s) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE s, Matrix.mul_smul, Matrix.smul_mul]
    have hc : (IsAbsPropPred2 CoreArithmeticNs2548 a)ᵀ * (χ s • (L.ρ s⁻¹)ᵀ) = (χ s • (L.ρ s⁻¹)ᵀ) * (IsAbsPropPred2 CoreArithmeticNs2548 a)ᵀ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← transpose_mul, ← transpose_mul, ha.2 _ (inv_mem hs)]
    rw [det_eq_of_matrix_lem_30]
    exact det_eq_of_matrix_lem_178 h_step_hyp_59776 hc
end TorsionPoints.P.MatrixLinearNs42

open Matrix TorsionPoints.P.MatrixLinearNs42 in
theorem TorsionPoints.P.matrix_linear_eventually_lem_2 (h_step_hyp_51826 : TorsionPoints.IsPolynomialRingsExistsPred32) : TorsionPoints.IsMatrixLinearEqZeroPred12 := by
  intro Γ ι _ _ _ L χ E Δ hinv
  have hinv' := hinv
  obtain ⟨-, ⟨-, hQ⟩, -⟩ := hinv'
  have d : ((E.det : ℤ) : ℝ) = (IsAbsPropPred2 ℝ E).det := (Int.castRingHom ℝ).map_det E
  have schemes_curves_eq_lem_3268 : (IsAbsPropPred2 ℝ E).det ≠ 0 := fun h => by
    have := hQ.det_pos
    rw [det_mul, h, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨fun a ha => ⟨E.det.natAbs ^ 2, matrixDetMatrixDef_16 E a, ?_, matrix_linear_mem_of_matrix_lem_18 hinv ha, ?_⟩, fun y hy h0 => ?_⟩
  · have : E.det ≠ 0 := fun h => schemes_curves_eq_lem_3268 (by rw [← d, h, Int.cast_zero])
    exact pow_pos (Int.natAbs_pos.2 this) 2
  · have hm : ((E.det.natAbs ^ 2 : ℕ) : ℝ) = (IsAbsPropPred2 ℝ E).det ^ 2 := by
      rw [← d]; first | simp [sq_abs] | (push_cast; simp [sq_abs])
    have hc : L.jᵀ * (IsAbsPropPred2 ℝ a)ᵀ = (IsAbsPropPred2 ℝ a)ᵀ * L.jᵀ := by rw [← transpose_mul, ← transpose_mul, ha.1]
    rw [det_eq_of_matrix_lem_30, ← Nat.cast_smul_eq_nsmul ℝ, hm]
    calc L.jᵀ * IsAbsPropPred2 ℝ E * ((IsAbsPropPred2 ℝ E).det • ((IsAbsPropPred2 ℝ E).adjugate * (IsAbsPropPred2 ℝ a)ᵀ * IsAbsPropPred2 ℝ E))
        = (IsAbsPropPred2 ℝ E).det • (L.jᵀ * (IsAbsPropPred2 ℝ E * (IsAbsPropPred2 ℝ E).adjugate) * (IsAbsPropPred2 ℝ a)ᵀ * IsAbsPropPred2 ℝ E) := by
          rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      _ = (IsAbsPropPred2 ℝ E).det ^ 2 • (L.jᵀ * (IsAbsPropPred2 ℝ a)ᵀ * IsAbsPropPred2 ℝ E) := by
          rw [mul_adjugate]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, sq]
      _ = _ := by rw [hc, Matrix.mul_assoc]
  · by_contra core_arithmetic_ne_zero_lem_86
    have IsPolynomialRingsExistsPred146 : IsAbsPropPred2 ℝ y ≠ 0 := fun e => core_arithmetic_ne_zero_lem_86 (by ext i k; simpa using congrFun (congrFun e i) k)
    have p := matrix_linear_lt_of_matrix_lem hQ hy.1 IsPolynomialRingsExistsPred146
    have e : (((y * matrixDetMatrixDef_16 E y).trace : ℤ) : ℝ) = absDef_436 (IsAbsPropPred2 ℝ E) (IsAbsPropPred2 ℝ y) (IsAbsPropPred2 ℝ y) := by
      rw [matrix_eq_lem_1348, matrix_eq_lem_372, det_eq_of_matrix_lem_30]
      simp only [absDef_436, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [h0 _ (matrix_linear_mem_of_matrix_lem_18 hinv hy), Int.cast_zero] at e
    rw [← e] at p
    exact lt_irrefl _ p
