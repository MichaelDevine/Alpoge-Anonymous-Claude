module
public import Proofs.MvPolynomial.MvpolyMatrixComplexEq10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs110

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem aux_le_lem_6215 (g : ℕ) : 2 ^ g ≤ auxDef_6591 g := by
  unfold auxDef_6591
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private theorem aux_le_lem_8784 (g : ℕ) : 2 ^ g ≤ auxDef_7509 g := by
  unfold auxDef_7509
  refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem aux_lem_25390 (hM : 0 < M) {C : ℕ} (h_step_17180 : AuxNs5418 g M C) (hC : 1 ≤ C)
    (a : aux_sym_10374 g M) :
    AuxNs4882 (auxDef_2130 g M 1 (2 ^ g) 0 C 1) M 1 fun τ => matrixComplexDef_138 M τ a := by
  refine of_matrix_complex_lem_41 hM h_step_17180 hC le_rfl le_rfl one_pos _ (aux_sym_3115 M a) (fun κ => auxDef_6925 κ a)
    (aux_sym_4061 M a) (fun x => by rw [aux_eq_lem_710, pow_one]) (fun Γ => ?_)
    fun κ => (aux_lem_7867 hM (κ.1 a)).aux_lem_27949 hM _
  rw [aux_eq_lem_7631 hM, Nat.cast_one, one_smul]

theorem aux_lem_1951 (hM : 0 < M) {C : ℕ} (h_step_17180 : AuxNs5418 g M C) (hC : 1 ≤ C)
    (f : Frame g M) :
    AuxNs4882 (auxDef_2130 g M (auxDef_1891 g) (auxDef_6591 g) (auxDef_4773 g) C (M ^ (2 * auxDef_13695 g))) M (auxDef_4242 g)
      fun τ => auxDef_8630 M τ f := by
  refine of_matrix_complex_lem_41 (k := auxDef_4242 g) hM h_step_17180 hC (by unfold auxDef_4242; omega) (aux_le_lem_6215 g)
    (pow_pos hM _) _ (auxDef_10476 M f) (fun κ => ((M : ℂ) ^ (2 * auxDef_13695 g)) • auxDef_2266 κ f)
    (aux_mem_lem_1733 M f) (aux_eq_lem_10688 M f) (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, aux_eq_lem_10092 hM, Nat.cast_pow]
  · rw [auxDef_2266, smul_comm]
    exact (complex_lem_125 hM (κ.1 ∘ f)).aux_lem_27949 hM _

theorem aux_lem_10043 (hM : 0 < M) {C : ℕ} (h_step_17180 : AuxNs5418 g M C) (hC : 1 ≤ C)
    (E : Fin g → aux_sym_10374 g M) :
    AuxNs4882 (auxDef_2130 g M (g + 2) (auxDef_7509 g) (auxDef_9154 g) C (M ^ g)) M (g + 2)
      fun τ => matrixDetComplexDef_47 M τ E := by
  refine of_matrix_complex_lem_41 hM h_step_17180 hC (by omega) (aux_le_lem_8784 g) (pow_pos hM _) _ (matrixDetDef_33 M E)
    (fun κ => ((M : ℂ) ^ g) • sumDef_123 κ E) (aux_mem_lem_2077 M E) (aux_eq_lem_9482 M E)
    (fun Γ => ?_) fun κ => ?_
  · rw [map_smul, aux_eq_lem_13892 hM, Nat.cast_pow]
  · rw [sumDef_123, smul_comm]
    exact (complex_lem_151 hM (κ.1 ∘ E)).aux_lem_27949 hM _

end aux_sym_5167.aux_sym_6953.AuxNs110
