module
public import Proofs.MatrixLinear.CorollariesMatrixZmod8Part3

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma has_sum_sum_eq_of_cont_lem {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {F : ι → ℕ → E} {s : ι → E}
    (h : ∀ i, HasSum (F i) (s i)) : HasSum (fun polynomial_rings_eq_lem : ℕ × ι => F polynomial_rings_eq_lem.2 polynomial_rings_eq_lem.1) (∑ i, s i) := by
  have hF : (fun polynomial_rings_eq_lem : ℕ × ι => F polynomial_rings_eq_lem.2 polynomial_rings_eq_lem.1) = fun polynomial_rings_eq_lem => ∑ i, if polynomial_rings_eq_lem.2 = i then F i polynomial_rings_eq_lem.1 else 0 := by
    funext polynomial_rings_eq_lem
    simp
  rw [hF]
  refine hasSum_sum fun i _ => ?_
  have hinj : Function.Injective (fun m : ℕ => (m, i)) := fun a b hab => (Prod.mk.inj hab).1
  rw [← hinj.hasSum_iff]
  · simpa [Function.comp_def] using h i
  · rintro ⟨m, j⟩ h_le_hyp_3750
    have hji : j ≠ i := fun hji => h_le_hyp_3750 ⟨m, by simp [hji]⟩
    simp [hji]

private lemma core_arithmetic_eq_of_matrix_zmod_lem_4 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixZmodMatrixDef_16 (-Y) X = -matrixZmodMatrixDef_16 X Y := by
  simp only [matrixZmodMatrixDef_16, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

private lemma sum_zmod_exists_of_matrix_lem (hL : IsMatrixPrimeSumExistsPred) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ X, (if matrixZmodMatrixDef_16 X ψ = 0 then ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, Y = k • ψ then 1 else 0) := by
  have h := (hL p).2 ψ hψ (-Y)
  have h_step_hyp_45128 : (∃ k : ZMod p, -Y = k • ψ) ↔ ∃ k : ZMod p, Y = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [hk, _root_.neg_smul]⟩
  simp only [core_arithmetic_eq_of_matrix_zmod_lem_4, h_step_hyp_45128] at h
  exact h

variable (p) in
private noncomputable def IsCoreArithmeticLtPred94 : ℍ :=
  UpperHalfPlane.mk (Complex.I * (((√p)⁻¹ : ℝ) : ℂ)) (by
    have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    simp [this, (Fact.out : p.Prime).pos])

private lemma sqrt_ne_zero' : (√(p : ℝ) : ℂ) ≠ 0 := by
  have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  exact_mod_cast this.ne'

omit [Fact p.Prime] in
private lemma core_arithmetic_eq_lem_10932 : (√(p : ℝ) : ℂ) ^ 2 = p := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

private lemma core_arithmetic_eq_lem_19372 : ((IsCoreArithmeticLtPred94 p : ℂ)) ^ 2 = -((p : ℂ))⁻¹ := by
  simp only [IsCoreArithmeticLtPred94, UpperHalfPlane.coe_mk, mul_pow, Complex.I_sq, Complex.ofReal_inv, inv_pow,
    core_arithmetic_eq_lem_10932]
  ring

private lemma core_arithmetic_eq_lem_7140 :
    Function.Periodic.qParam p (IsCoreArithmeticLtPred94 p) = ((exp (-2 * π / (p * √p)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [IsCoreArithmeticLtPred94, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma core_arithmetic_eq_lem_8284 :
    Function.Periodic.qParam p ((ModularGroup.S • IsCoreArithmeticLtPred94 p : ℍ) : ℂ) = ((exp (-2 * π / √p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, UpperHalfPlane.modular_S_smul]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) = (√(p : ℝ) : ℂ) ^ 2 := core_arithmetic_eq_lem_10932.symm
  simp only [IsCoreArithmeticLtPred94, UpperHalfPlane.coe_mk]
  push_cast
  rw [hp]
  field_simp

private lemma matrix_has_sum_exp_ne_zero_lem (a : ℝ) (m : ℕ) : ((exp a : ℝ) : ℂ) ^ m = ((exp (m * a) : ℝ) : ℂ) := by
  rw [Real.exp_nat_mul, Complex.ofReal_pow]

theorem CoreArithmeticNs1922.matrix_has_sum_eq_of_zmod_lem (hL : IsMatrixPrimeSumExistsPred) {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hG : CoreArithmeticNs1922 G g) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0) :
    Summable (fun mvpolyPolyProdDef_8 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => ‖(IsMatrixZmodMatrixExistsPred ψ mvpolyPolyProdDef_8.2 mvpolyPolyProdDef_8.1 : ℂ) * g mvpolyPolyProdDef_8.1 mvpolyPolyProdDef_8.2‖) ∧
      HasSum (fun mvpolyPolyProdDef_8 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => (IsMatrixZmodMatrixExistsPred ψ mvpolyPolyProdDef_8.2 mvpolyPolyProdDef_8.1 : ℂ) * g mvpolyPolyProdDef_8.1 mvpolyPolyProdDef_8.2) 0 := by
  classical
  obtain ⟨matrix_linear_eq_lem_5150, -, hS⟩ := hG
  have h_step_hyp_34514 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / √p) : ℝ) : ℂ) * g m X)
      (G X (ModularGroup.S • IsCoreArithmeticLtPred94 p)) := by
    intro X
    have h := (matrix_linear_eq_lem_5150 X).2 (ModularGroup.S • IsCoreArithmeticLtPred94 p)
    simp only [pow_zero, one_mul, core_arithmetic_eq_lem_8284, matrix_has_sum_exp_ne_zero_lem] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / (p * √p)) : ℝ) : ℂ) * g m X)
      (G X (IsCoreArithmeticLtPred94 p)) := by
    intro X
    have h := (matrix_linear_eq_lem_5150 X).2 (IsCoreArithmeticLtPred94 p)
    simp only [pow_zero, one_mul, core_arithmetic_eq_lem_7140, matrix_has_sum_exp_ne_zero_lem] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  set s : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun X =>
    (if matrixZmodMatrixDef_16 X ψ = 0 then G X (ModularGroup.S • IsCoreArithmeticLtPred94 p) else 0) +
      (if ∃ k : ZMod p, X = k • ψ then G X (IsCoreArithmeticLtPred94 p) else 0) with h_step_hyp_21154
  have hf : ∀ X, HasSum (fun m : ℕ => (IsMatrixZmodMatrixExistsPred ψ X m : ℂ) * g m X) (s X) := by
    intro X
    have h := ((h_step_hyp_34514 X).mul_left (if matrixZmodMatrixDef_16 X ψ = 0 then 1 else 0)).add
      ((polynomial_rings_le_of_mvpoly_poly_lem_152 X).mul_left (if ∃ k : ZMod p, X = k • ψ then 1 else 0))
    convert h using 1
    · funext m
      simp only [IsMatrixZmodMatrixExistsPred]
      split_ifs <;> push_cast <;> ring
    · simp only [h_step_hyp_21154]
      split_ifs <;> simp
  have hsum : ∑ X, s X = 0 := by
    have hX : ∀ X, (if matrixZmodMatrixDef_16 X ψ = 0 then G X (ModularGroup.S • IsCoreArithmeticLtPred94 p) else 0) =
        ((IsCoreArithmeticLtPred94 p : ℂ)) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
          ∑ Y, (if matrixZmodMatrixDef_16 X ψ = 0 then ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) else 0) * G Y (IsCoreArithmeticLtPred94 p)) := by
      intro X
      rw [hS]
      split_ifs <;> simp
    simp only [h_step_hyp_21154, Finset.sum_add_distrib, hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_zmod_exists_of_matrix_lem hL hψ, mul_assoc, ← Finset.mul_sum, boole_mul,
      core_arithmetic_eq_lem_19372]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · exact (has_sum_sum_eq_of_cont_lem fun X => (summable_norm_iff.mpr (hf X).summable).hasSum).summable
  · have h := has_sum_sum_eq_of_cont_lem hf
    rw [hsum] at h
    exact h

end Corollaries
