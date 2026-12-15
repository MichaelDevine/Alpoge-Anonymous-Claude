module
public import Proofs.MatrixLinear.AbelianHeightsMvpolyPoly190

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

private theorem core_arithmetic_eq_lem_1612 (M k : ℕ) :
    IsPolynomialRingsLtPred52 M k = IsPolynomialRingsLtPred52 M 1 ^ k := by
  unfold IsPolynomialRingsLtPred52
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem core_arithmetic_prop_lem_2820 {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (IsPolynomialRingsLtPred52 M 1) (M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM.ne')
  unfold IsPolynomialRingsLtPred52
  convert h using 2
  push_cast
  ring

private theorem core_arithmetic_mem_lem_342 (M : ℕ) :
    IsPolynomialRingsLtPred52 M 1 ∈ mvpolyPolyDef_190 M :=
  Subfield.subset_closure rfl

private theorem core_arithmetic_mem_lem_854 {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) :
    ψ (IsPolynomialRingsLtPred52 M 1) ∈ mvpolyPolyDef_190 M := by
  have hω := core_arithmetic_prop_lem_2820 hM
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have deriv_coeff_nat_deg_le_lem_6 : ψ (IsPolynomialRingsLtPred52 M 1) ^ (M ^ 2) = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
  rw [← hi]
  exact Subfield.pow_mem _ (core_arithmetic_mem_lem_342 M) i

private theorem core_arithmetic_mem_lem_372 {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ mvpolyPolyDef_190 M) : ψ x ∈ mvpolyPolyDef_190 M := by
  have hle : mvpolyPolyDef_190 M ≤ (mvpolyPolyDef_190 M).comap ψ := by
    refine Subfield.closure_le.mpr ?_
    rintro y rfl
    exact core_arithmetic_mem_lem_854 hM ψ
  exact hle hx

private theorem sum_eq_lem_2020 {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : CoreArithmeticNs3768 g M) :
    IsSumLtPred22 M k c = IsPolynomialRingsLtPred52 M 1 ^
      (M * ∑ j, (c.1 j : ℕ) * (k * (c.2 j : ℕ) / M)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold IsSumLtPred22 IsPolynomialRingsLtPred52
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.mul_sum]
  field_simp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem core_arithmetic_mem_lem_1312 {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : CoreArithmeticNs3768 g M) :
    IsSumLtPred22 M k c ∈ mvpolyPolyDef_190 M := by
  rw [sum_eq_lem_2020 hM]
  exact Subfield.pow_mem _ (core_arithmetic_mem_lem_342 M) _

theorem core_arithmetic_eq_lem_22248 : IsMatrixLinearLtPred74 := fun _ _ hM =>
  ⟨fun ψ _ hx => core_arithmetic_mem_lem_372 hM ψ hx, fun k c => core_arithmetic_mem_lem_1312 hM k c⟩

end Arithmetic2.AbelianHeights
