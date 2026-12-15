import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
import Proofs.MatrixLinear.MatrixLinearNs440CoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs440
variable {g : ℕ}

open scoped MatrixOrder in
theorem polynomial_rings_ne_zero_lem_2 {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = Q := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hQ.posSemidef.nonneg
  exact ⟨P, by rw [hP, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_eq_lem_1460 (A B : AbelianHeightsNs14 g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem matrix_linear_eq_lem_1430 (A B : AbelianHeightsNs14 g ℚ) : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
theorem matrix_linear_eq_zero_lem_526 (a : ℚ) (A : AbelianHeightsNs14 g ℚ) : toR (a • A) = (a : ℝ) • toR A := by ext i j; simp [toR]
theorem matrix_linear_eq_zero_lem_1258 : toR (0 : AbelianHeightsNs14 g ℚ) = 0 := by ext i j; simp [toR]
theorem matrix_linear_eq_lem_7458 (A : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 A) = A.map (Int.castRingHom ℝ) := by ext i j; simp [toR, combinatoricsGraphDef_32]
theorem matrix_linear_mem_lem_1104 (A : AbelianHeightsNs14 g ℚ) : (toR A).trace = (A.trace : ℚ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
theorem submodule_mem_lem_302 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} (h : A ∈ 𝔩) : toR A ∈ matrixLinearDef_666 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩

theorem submodule_le_lem_170 {𝔩 : Lie g} (W : Submodule ℝ (AbelianHeightsNs14 g ℝ)) (h : ∀ A ∈ 𝔩, toR A ∈ W) : matrixLinearDef_666 𝔩 ≤ W :=
  Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact h A hA)

theorem submodule_abs_mem_lem_8 {𝔩 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔩) : ∀ Y ∈ matrixLinearDef_666 𝔩, PolynomialRingsNs660 Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have h1 := congrArg toR (h A hA)
    have matrix_eq_zero_lem_168 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [toR, J, Matrix.one_apply, apply_ite]
    rw [matrix_linear_eq_lem_1430, matrix_eq_lem_766, matrix_eq_lem_766, matrix_eq_zero_lem_168, matrix_linear_eq_zero_lem_1258] at h1
    exact h1
  | zero => simp [PolynomialRingsNs660]
  | add x y _ _ hx hy =>
    unfold PolynomialRingsNs660 at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold PolynomialRingsNs660 at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

theorem matrix_linear_mem_lem_1346 {𝔥 𝔫 : Lie g} (h : 𝔥 ≤ 𝔫.normalizer) : ∀ a ∈ matrixLinearDef_666 𝔥, ∀ z ∈ matrixLinearDef_666 𝔫, a * z - z * a ∈ matrixLinearDef_666 𝔫 := by
  intro a ha z hz
  refine submodule_le_lem_170 ((matrixLinearDef_666 𝔫).comap (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z)) (fun A hA => ?_) ha
  refine submodule_le_lem_170 ((matrixLinearDef_666 𝔫).comap (LinearMap.mulLeft ℝ (toR A) - LinearMap.mulRight ℝ (toR A)))
    (fun B hB => ?_) hz
  change toR A * toR B - toR B * toR A ∈ matrixLinearDef_666 𝔫
  rw [← matrix_eq_lem_766, ← matrix_eq_lem_766, ← matrix_eq_lem_1460]
  exact submodule_mem_lem_302 ((LieSubalgebra.mem_normalizer_iff _ A).1 (h hA) B hB)

theorem matrix_linear_eq_zero_of_submodule_abs_lem_2 {𝔫 : Lie g}
    (h : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) (y : AbelianHeightsNs14 g ℝ)
    (hy : ∀ z ∈ matrixLinearDef_666 𝔫, ∀ z' ∈ matrixLinearDef_666 𝔫, (y * (z * z' - z' * z)).trace = 0) : ∀ w ∈ matrixLinearDef_666 𝔫, (y * w).trace = 0 := by
  intro w hw
  refine submodule_le_lem_170 (LinearMap.ker (Matrix.traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ y)) (fun A hA => ?_) hw
  change (y * toR A).trace = 0
  have hA' := h A hA
  clear hA
  induction hA' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, B, hB, rfl⟩ := hx
    rw [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766]
    exact hy _ (submodule_mem_lem_302 hA) _ (submodule_mem_lem_302 hB)
  | zero => rw [matrix_linear_eq_zero_lem_1258, Matrix.mul_zero, Matrix.trace_zero]
  | add x z _ _ hx hz => rw [matrix_linear_eq_lem_1430, Matrix.mul_add, Matrix.trace_add, hx, hz, add_zero]
  | smul a x _ hx => rw [matrix_linear_eq_zero_lem_526, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem bound (m N : ℕ) : (2 * ((4 * m + 1) * N ^ 2)) ^ m ≤ (N + 2) ^ ((8 * m + 4) * m) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ m
  have h1 : 8 * m + 2 ≤ (N + 2) ^ (8 * m + 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 N) _)
  have h2 : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right N 2) _
  calc 2 * ((4 * m + 1) * N ^ 2) = (8 * m + 2) * N ^ 2 := by ring
    _ ≤ (N + 2) ^ (8 * m + 2) * (N + 2) ^ 2 := Nat.mul_le_mul h1 h2
    _ = (N + 2) ^ (8 * m + 4) := by rw [← pow_add]

end MatrixLinearNs440

open MatrixLinearNs440 in
theorem card_eq_lem_68 (h1 : coefficientNorm) (h3 : ArtinGaloisNs1838) (h5 : MatrixLinearNs992) : CardStruct106 := by
  intro g
  refine ⟨(8 * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) + 4) * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g), ?_⟩
  intro 𝔥 𝔫 τ N h_iff_hyp_74 h_step_hyp_36930 hle coreArithmeticDef_2274 h_step_hyp_35818 hN
  obtain ⟨hcc, -, hQ, diff_det_eq_of_matrix_lem_6, -⟩ := (h1 g).1 τ h_iff_hyp_74.1
  obtain ⟨P, hP⟩ := polynomial_rings_ne_zero_lem_2 _ hQ
  have h_eq_hyp_4996 : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at diff_det_eq_of_matrix_lem_6
    exact IsUnit.of_mul_eq_one_right _ diff_det_eq_of_matrix_lem_6
  obtain ⟨st, b, I, hst⟩ := matrix_eq_lem_16 P P⁻¹ (Matrix.mul_nonsing_inv P h_eq_hyp_4996) (Matrix.nonsing_inv_mul P h_eq_hyp_4996)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, ArtinGaloisNs1668 𝔩 τ → ∀ x ∈ matrixLinearDef_666 𝔩, st x ∈ matrixLinearDef_666 𝔩 := by
    intro 𝔩 h_step_hyp_14904 x hx
    have mvpoly_poly_submodule_exists_lem_6 : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (submodule_abs_mem_lem_8 h_step_hyp_14904.2.1 x hx)
    have e : matrixMatrixDef_250 τ * st x = matrixMatrixDef_250 τ * (artinGaloisDef_132 τ * x * artinGaloisDef_132 τ) := by
      rw [hst, matrixMatrixDef_250, Matrix.mul_neg, ← Matrix.mul_assoc, mvpoly_poly_submodule_exists_lem_6, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (artinGaloisDef_132 τ) x, Matrix.mul_assoc _ (artinGaloisDef_132 τ), ← Matrix.mul_assoc (artinGaloisDef_132 τ) (artinGaloisDef_132 τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ h_step_hyp_14904).1 x hx
  obtain ⟨-, -, -, core_arithmetic_eq_lem_15176, -, hpr⟩ := h5 g 𝔥 τ h_iff_hyp_74
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, h_step_hyp_44668⟩ := h5 g 𝔫 τ h_step_hyp_36930
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (core_arithmetic_eq_lem_15176 N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, -⟩ := hpr N v core_arithmetic_eq_lem_15176
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, -⟩ := h_step_hyp_44668 N₀ v₀ hv₀
  have he : CoreArithmeticInjNs2 (matrixLinearDef_666 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, matrix_linear_eq_lem_9940⟩
  have hp₀ : CoreArithmeticInjNs2 (matrixLinearDef_666 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩
  have val_fld_4070 : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : CoreArithmeticInjNs2 (matrixLinearDef_666 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [artin_galois_eq_of_mvpoly_poly_lem_38]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [artin_galois_eq_of_mvpoly_poly_lem_38, hp₀.id x hx, smul_smul, inv_mul_cancel₀ val_fld_4070]
    · rw [artin_galois_eq_of_mvpoly_poly_lem_38, artin_galois_eq_of_mvpoly_poly_lem_38, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, h_prod_le_hyp_10, hB⟩ := I.den hN.1 he hp (hstab 𝔥 h_iff_hyp_74) (hstab 𝔫 h_step_hyp_36930)
    (submodule_le_lem_170 _ fun A hA => submodule_mem_lem_302 (hle hA)) (matrix_linear_mem_lem_1346 coreArithmeticDef_2274) (matrix_linear_eq_zero_of_submodule_abs_lem_2 h_step_hyp_35818)
  refine ⟨D, h_prod_le_hyp_10.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, val_fld_2436⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [matrix_linear_eq_lem_7458]), fun Y hY => ?_⟩
  have h := val_fld_2436 _ (submodule_mem_lem_302 hY)
  rw [← matrix_linear_eq_lem_7458, ← matrix_linear_eq_lem_7458, ← Rat.cast_natCast, ← matrix_linear_eq_zero_lem_526, ← matrix_eq_lem_1460, ← matrix_eq_lem_766, matrix_linear_mem_lem_1104] at h
  exact_mod_cast h

end MatrixLinearNs2372
