module
public import Proofs.WittVector.WittDerivationKaehler

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

theorem aux_lem_22060 : sumDef_35 := by
  classical
  intro k Λ D _ _ _ _ S _ _ v aux_sym_6589
  have aux_sym_8036 : ∀ j, LinearMap.ker (Fintype.linearCombination k (v j)) ≠ ⊤ := by
    intro j htop
    obtain ⟨l, hl⟩ := Function.ne_iff.mp (aux_sym_6589 j)
    have hmem : Pi.single l (1 : k) ∈ LinearMap.ker (Fintype.linearCombination k (v j)) :=
      htop ▸ Submodule.mem_top
    exact hl (by simpa [Fintype.linearCombination_apply_single] using hmem)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ aux_sym_8036
  exact ⟨c, fun j => by simpa [Fintype.linearCombination_apply] using hc j⟩

end aux_sym_5167.aux_sym_6953.AuxNs60
