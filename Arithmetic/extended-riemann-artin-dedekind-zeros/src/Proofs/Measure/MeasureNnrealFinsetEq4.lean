module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Measure.MeasureZmodNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem aux_eq_lem_1052 {Γ : σ → Type} [∀ α, Fintype (Γ α)] (d : σ' ≃ σ) (F : ∀ α, AuxStruct302 w (Γ α))
    (Z : aux_sym_1797 → ∀ α, Γ α) (aux_sym_5944 : AuxNs2909 Z) :
    (AuxStruct302.aux_decl_151 F).Y Z = (AuxStruct302.aux_decl_151 fun a => F (d a)).Y fun o a => Z o (d a) := by
  obtain ⟨hU, hI⟩ := (aux_iff_lem_1763 (E := fun α o => Z o α)).mp aux_sym_5944
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hI (x := fun α => (F α).Y fun o => Z o α)
    fun α => ⟨aux_lem_25551 w.A.prod ((F α).mean _ (hU α)), (F α).fix _ (hU α)⟩
  show aux_sym_4518 Finset.univ (fun α => (F α).Y fun o => Z o α) =
    aux_sym_4518 Finset.univ fun a => (F (d a)).Y fun o => Z o (d a)
  have h := finset_eq_lem_154 hK (fun α => (F α).Y fun o => Z o α) hmem d Finset.univ
    fun i _ j _ hij => d.injective hij
  rw [Finset.image_univ_of_surjective d.surjective] at h
  exact h.symm

end aux_sym_10207.AuxNs200.AuxNs5531
