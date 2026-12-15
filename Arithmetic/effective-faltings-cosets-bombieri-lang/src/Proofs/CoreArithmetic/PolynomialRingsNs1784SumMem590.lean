module
public import Proofs.ArtinGalois.PolynomialRingsNs1784ArtinGaloisEq
public import Proofs.MatrixLinear.PolynomialRingsNs1784MatrixDetNe

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
open AbcStatement

private theorem sum_mem_lem_590 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (d : ι → Derivation ℚ K K) (y : K) : (∑ a ∈ s, c a • d a) y = ∑ a ∈ s, c a * d a y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
      smul_eq_mul]

theorem matrix_det_ne_zero_lem_94 (P : Pair) (b : Fin (P.M + 1)) :
    ∃ σ : Fin P.n → Fin (P.M + 1), (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ i) / P.x b)).det ≠ 0 := by
  refine matrix_det_ne_zero_of_sum_lem (fun l j => P.deriv_sum_eq_of_coeff_lem j (P.x l / P.x b)) fun c hc => ?_
  have hE : ∑ j, c j • P.deriv_sum_eq_of_coeff_lem j = 0 := by
    refine artin_galois_eq_zero_lem_586 P b _ fun l => ?_
    rw [sum_mem_lem_590 (K := P.K)]
    simpa only [mul_comm (c _)] using hc l
  funext j
  exact Fintype.linearIndependent_iff.mp P.deriv_sum_eq_of_coeff_lem.linearIndependent c hE j

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784
