import Proofs.IntermediateField.IntermediateFieldSubmoduleLinearMapEqZero2

section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace aux_sym_4781.AuxNs418

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

theorem aux_lem_10546 {x : F} (hx : auxDef_12956 k x) : AuxNs171 (aux_sym_10661 k x) := by
  obtain ⟨ω, hω, -⟩ := linear_map_sum_eq_lem_6 hx
  exact hω.aux_decl_273

theorem aux_eq_lem_6994 {x : F} (hx : auxDef_12956 k x) :
    (aux_sym_10661 k x).degree = 2 * (aux_sym_2928 k F : ℤ) - 2 ∧ aux_sym_284 (aux_sym_10661 k x) = aux_sym_2928 k F :=
  (aux_lem_10546 hx).aux_sym_377

theorem finrank_eq_lem_81 {x : F} (hx : auxDef_12956 k x) {n : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ aux_sym_2928 k F) :
    (Module.finrank k (submoduleDef_147 k x n) : ℤ) = (2 * n - 1) * ((aux_sym_2928 k F : ℤ) - 1) := by
  obtain ⟨aux_sym_8921, -⟩ := aux_eq_lem_6994 hx
  have h_step_12771 := aux_lem_10546 hx ((n : ℤ) • aux_sym_10661 k x)
  have hsub : aux_sym_10661 k x - (n : ℤ) • aux_sym_10661 k x = (1 - (n : ℤ)) • aux_sym_10661 k x := by
    rw [sub_smul, one_smul]
  have hneg : (aux_sym_10661 k x - (n : ℤ) • aux_sym_10661 k x).degree < 0 := by
    rw [hsub, map_zsmul, aux_sym_8921, smul_eq_mul]
    have h1 : (1 : ℤ) - n < 0 := by omega
    have h2 : (0 : ℤ) < 2 * (aux_sym_2928 k F : ℤ) - 2 := by omega
    nlinarith
  have aux_sym_6647 : aux_sym_284 (aux_sym_10661 k x - (n : ℤ) • aux_sym_10661 k x) = 0 := by
    rw [aux_sym_284, aux_eq_lem_15831 hneg, finrank_bot]
  rw [aux_sym_6647, map_zsmul, aux_sym_8921, smul_eq_mul] at h_step_12771
  change (aux_sym_284 ((n : ℤ) • aux_sym_10661 k x) : ℤ) = _
  push_cast at h_step_12771
  linear_combination h_step_12771

end aux_sym_4781.AuxNs418

end

end
