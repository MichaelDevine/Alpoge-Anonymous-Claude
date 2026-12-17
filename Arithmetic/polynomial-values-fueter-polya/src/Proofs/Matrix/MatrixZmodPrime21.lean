module
public import Proofs.MvPolynomial.MvpolyPolyMatrix132

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma sum_lem_77 {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {F : ι → ℕ → E} {s : ι → E}
    (h : ∀ i, HasSum (F i) (s i)) : HasSum (fun aux_sym_3 : ℕ × ι => F aux_sym_3.2 aux_sym_3.1) (∑ i, s i) := by
  have hF : (fun aux_sym_3 : ℕ × ι => F aux_sym_3.2 aux_sym_3.1) = fun aux_sym_3 => ∑ i, if aux_sym_3.2 = i then F i aux_sym_3.1 else 0 := by
    funext aux_sym_3
    simp
  rw [hF]
  refine hasSum_sum fun i _ => ?_
  have hinj : Function.Injective (fun m : ℕ => (m, i)) := fun a b hab => (Prod.mk.inj hab).1
  rw [← hinj.hasSum_iff]
  · simpa [Function.comp_def] using h i
  · rintro ⟨m, j⟩ h_step_13601
    have hji : j ≠ i := fun hji => h_step_13601 ⟨m, by simp [hji]⟩
    simp [hji]

private lemma eq_of_matrix_zmod_lem_29 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixTraceZmodDef_2 (-Y) X = -matrixTraceZmodDef_2 X Y := by
  simp only [matrixTraceZmodDef_2, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

private lemma zmod_complex_eq_zero_of_matrix_lem (hL : matrixZmodPrimeDef_12) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ X, (if matrixTraceZmodDef_2 X ψ = 0 then ZMod.stdAddChar (-matrixTraceZmodDef_2 X Y) else 0) =
      (p : ℂ) ^ 3 * (if ∃ k : ZMod p, Y = k • ψ then 1 else 0) := by
  have h := (hL p).2 ψ hψ (-Y)
  have h_step_39849 : (∃ k : ZMod p, -Y = k • ψ) ↔ ∃ k : ZMod p, Y = k • ψ := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [_root_.neg_smul, ← hk, neg_neg]⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by rw [hk, _root_.neg_smul]⟩
  simp only [eq_of_matrix_zmod_lem_29, h_step_39849] at h
  exact h

variable (p) in
private noncomputable def primeComplexDef_20 : ℍ :=
  UpperHalfPlane.mk (Complex.I * (((√p)⁻¹ : ℝ) : ℂ)) (by
    have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
    simp [this, (Fact.out : p.Prime).pos])

private lemma sqrt_ne_zero' : (√(p : ℝ) : ℂ) ≠ 0 := by
  have : 0 < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  exact_mod_cast this.ne'

omit [Fact p.Prime] in
private lemma complex_eq_lem_327 : (√(p : ℝ) : ℂ) ^ 2 = p := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

private lemma complex_eq_lem_567 : ((primeComplexDef_20 p : ℂ)) ^ 2 = -((p : ℂ))⁻¹ := by
  simp only [primeComplexDef_20, UpperHalfPlane.coe_mk, mul_pow, Complex.I_sq, Complex.ofReal_inv, inv_pow,
    complex_eq_lem_327]
  ring

private lemma complex_exp_eq_lem_13 :
    Function.Periodic.qParam p (primeComplexDef_20 p) = ((exp (-2 * π / (p * √p)) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [primeComplexDef_20, UpperHalfPlane.coe_mk]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private lemma complex_exp_eq_lem_15 :
    Function.Periodic.qParam p ((ModularGroup.S • primeComplexDef_20 p : ℍ) : ℂ) = ((exp (-2 * π / √p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, UpperHalfPlane.modular_S_smul]
  congr 1
  have hs := sqrt_ne_zero' (p := p)
  have hp : (p : ℂ) = (√(p : ℝ) : ℂ) ^ 2 := complex_eq_lem_327.symm
  simp only [primeComplexDef_20, UpperHalfPlane.coe_mk]
  push_cast
  rw [hp]
  field_simp

private lemma complex_exp_eq_lem_26 (a : ℝ) (m : ℕ) : ((exp a : ℝ) : ℂ) ^ m = ((exp (m * a) : ℝ) : ℂ) := by
  rw [Real.exp_nat_mul, Complex.ofReal_pow]

theorem AuxNs3277.matrix_zmod_lem (hL : matrixZmodPrimeDef_12) {G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hG : AuxNs3277 G g) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ ≠ 0) :
    Summable (fun aux_sym_1718 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => ‖(matrixZmodExpDef ψ aux_sym_1718.2 aux_sym_1718.1 : ℂ) * g aux_sym_1718.1 aux_sym_1718.2‖) ∧
      HasSum (fun aux_sym_1718 : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => (matrixZmodExpDef ψ aux_sym_1718.2 aux_sym_1718.1 : ℂ) * g aux_sym_1718.1 aux_sym_1718.2) 0 := by
  classical
  obtain ⟨aux_sym_4200, -, hS⟩ := hG
  have h_step_30432 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / √p) : ℝ) : ℂ) * g m X)
      (G X (ModularGroup.S • primeComplexDef_20 p)) := by
    intro X
    have h := (aux_sym_4200 X).2 (ModularGroup.S • primeComplexDef_20 p)
    simp only [pow_zero, one_mul, complex_exp_eq_lem_15, complex_exp_eq_lem_26] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  have aux_sym_8976 : ∀ X, HasSum (fun m : ℕ => ((exp (-2 * π * m / (p * √p)) : ℝ) : ℂ) * g m X)
      (G X (primeComplexDef_20 p)) := by
    intro X
    have h := (aux_sym_4200 X).2 (primeComplexDef_20 p)
    simp only [pow_zero, one_mul, complex_exp_eq_lem_13, complex_exp_eq_lem_26] at h
    convert h using 2 with m
    rw [mul_comm]
    congr 3
    ring
  set s : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun X =>
    (if matrixTraceZmodDef_2 X ψ = 0 then G X (ModularGroup.S • primeComplexDef_20 p) else 0) +
      (if ∃ k : ZMod p, X = k • ψ then G X (primeComplexDef_20 p) else 0) with h_step_18713
  have hf : ∀ X, HasSum (fun m : ℕ => (matrixZmodExpDef ψ X m : ℂ) * g m X) (s X) := by
    intro X
    have h := ((h_step_30432 X).mul_left (if matrixTraceZmodDef_2 X ψ = 0 then 1 else 0)).add
      ((aux_sym_8976 X).mul_left (if ∃ k : ZMod p, X = k • ψ then 1 else 0))
    convert h using 1
    · funext m
      simp only [matrixZmodExpDef]
      split_ifs <;> push_cast <;> ring
    · simp only [h_step_18713]
      split_ifs <;> simp
  have hsum : ∑ X, s X = 0 := by
    have hX : ∀ X, (if matrixTraceZmodDef_2 X ψ = 0 then G X (ModularGroup.S • primeComplexDef_20 p) else 0) =
        ((primeComplexDef_20 p : ℂ)) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
          ∑ Y, (if matrixTraceZmodDef_2 X ψ = 0 then ZMod.stdAddChar (-matrixTraceZmodDef_2 X Y) else 0) * G Y (primeComplexDef_20 p)) := by
      intro X
      rw [hS]
      split_ifs <;> simp
    simp only [h_step_18713, Finset.sum_add_distrib, hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, zmod_complex_eq_zero_of_matrix_lem hL hψ, mul_assoc, ← Finset.mul_sum, boole_mul,
      complex_eq_lem_567]
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · exact (sum_lem_77 fun X => (summable_norm_iff.mpr (hf X).summable).hasSum).summable
  · have h := sum_lem_77 hf
    rw [hsum] at h
    exact h

end AuxNs3019
