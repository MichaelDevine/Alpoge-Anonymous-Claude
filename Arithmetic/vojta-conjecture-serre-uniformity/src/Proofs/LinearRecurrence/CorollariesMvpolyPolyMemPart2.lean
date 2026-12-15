module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart88
public import Proofs.LinearRecurrence.CorollariesMatrixEq2820

@[expose] public section
namespace Corollaries

open UpperHalfPlane

theorem mvpoly_poly_mem_of_prod_lem {ι : Type*} {N A l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (s : Finset ι) {F : ι → ℍ → ℂ} {c : ι → ℕ → ℂ}
    (hF : ∀ i ∈ s, PolynomialRingsNs2194 N (l * A) (F i) (c i))
    (τ : ℍ) :
    ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
        MvPolynomial.C (F i (ofComplex (((τ : ℂ) + N * (j : ℕ)) / l)))) =
      (MvPolynomial.optionEquivLeft ℂ ι).symm
        (mvpolyPolyMatrixDef_68 l (MvPolynomial.C (Function.Periodic.qParam N τ)) fun r =>
          ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (matrixSumDef_24 N A l r (c i) τ)).charpoly := by
  set e := MvPolynomial.optionEquivLeft ℂ ι
  set x : ℂ := Function.Periodic.qParam (l * N) τ with h_step_hyp_6264
  have hx : x ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hxl : x ^ l = Function.Periodic.qParam N τ := by
    simp only [h_step_hyp_6264, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hC : (MvPolynomial.C (x ^ l) : MvPolynomial ι ℂ) = algebraMap ℂ (MvPolynomial ι ℂ) (x ^ l) :=
    rfl
  rw [AlgEquiv.eq_symm_apply, ← hxl, hC,
    ← poly_sum_eq_of_prod_lem hl hx, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [map_sub, map_sum, map_mul, e, MvPolynomial.optionEquivLeft_X_none,
    MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_C]
  simp only [← Polynomial.C_mul, ← map_sum]
  congr 2
  simp only [Finset.smul_sum, MvPolynomial.smul_eq_C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hF i hi).core_arithmetic_prop_of_sum_lem_14 hN hl τ (j : ℕ), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MvPolynomial.C_mul, MvPolynomial.C_pow]
  ring

end Corollaries
