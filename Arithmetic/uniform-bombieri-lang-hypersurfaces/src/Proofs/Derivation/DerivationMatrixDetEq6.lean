module
public import Proofs.IntermediateField.IntermediateFieldDerivationEqZero
public import Proofs.Matrix.MatrixDetSubmoduleNeZero11

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5351
open aux_sym_4157

private theorem sum_eq_lem_245 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (d : ι → Derivation ℚ K K) (y : K) : (∑ a ∈ s, c a • d a) y = ∑ a ∈ s, c a * d a y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
      smul_eq_mul]

theorem matrix_det_ne_zero_lem_44 (P : Pair) (b : Fin (P.M + 1)) :
    ∃ σ : Fin P.n → Fin (P.M + 1), (Matrix.of fun i j => P.aux_sym_1508 j (P.x (σ i) / P.x b)).det ≠ 0 := by
  refine matrix_det_ne_zero_of_sum_lem (fun l j => P.aux_sym_1508 j (P.x l / P.x b)) fun c hc => ?_
  have hE : ∑ j, c j • P.aux_sym_1508 j = 0 := by
    refine eq_zero_of_derivation_lem_63 P b _ fun l => ?_
    rw [sum_eq_lem_245 (K := P.K)]
    simpa only [mul_comm (c _)] using hc l
  funext j
  exact Fintype.linearIndependent_iff.mp P.aux_sym_1508.linearIndependent c hE j

end aux_sym_5167.AuxNs890.AuxNs5351
