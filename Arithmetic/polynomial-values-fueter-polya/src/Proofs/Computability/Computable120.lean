import Proofs.Computability.PrimeComputable2
import Proofs.General.AuxLemmas968
import Proofs.Computability.Computable53

namespace AuxNs3019.aux_sym_2892
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

noncomputable def auxDef_8637 : ℕ → ℕ := aux_sym_1727 aux_sym_5167.AuxNs5844.vojtaConstInternal

theorem computable_lem_343 : Computable auxDef_8637 :=
  aux_sym_1529 _ AuxNs5844.computable_lem_407.1

theorem aux_lem_12342 : aux_sym_8606 aux_sym_5167.AuxNs5844.vojtaConstInternal := by
  have base := (aux_decl_698 E.aux_sym_9577 aux_sym_10515 aux_lem_1948 aux_lem_2367).1
  have step : ∀ i, aux_sym_8606 (aux_sym_1727^[i] (finsetSumDef_54 E.aux_sym_9577 aux_sym_10515)) := fun i => by
    induction i with
    | zero => exact base
    | succ i ih => rw [Function.iterate_succ_apply']; exact (aux_lem_6251 _ ih).2.2.1
  exact step 7

theorem aux_lem_18364 : auxDef_1089 auxDef_8637 := by
  have h_step_20939 : AuxNs156 1 AuxNs5844.vojtaConstInternal auxDef_8637 :=
    ⟨aux_lem_12342, fun b => by rw [Function.iterate_one]; exact le_of_eq rfl⟩
  have frames : numberFieldSumDef_15 AuxNs5844.vojtaConstInternal fun g d => AuxNs5844.vojtaConstInternal (g + d) := by
    have h := AuxNs5844.aux_lem_20317
    unfold auxDef_4561 at h
    exact h
  exact (aux_lem_28149 h_step_20939).1 frames

end AuxNs3019.aux_sym_2892
