import Proofs.IntermediateField.IntermediateFieldMvpolyPoly20
import Proofs.Valuation.ValuationMvpolySubmoduleLe
set_option autoImplicit false
namespace AuxNs2186.AuxNs6587
open Set

theorem aux_sym_2116 {K ι : Type} [Field K] [Fintype ι] {b : ι → K} {O : ValuationSubring K} {γ : O.ValueGroup} : aux_sym_9017.ht b O ≤ γ ↔ 1 ≤ γ ∧ ∀ i, O.valuation (b i) ≤ γ :=
  max_le_iff.trans (and_congr_right' (Finset.sup_le_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩))

theorem aux_sym_9531 : AuxNs2186.auxDef_4192 := by
  intro k K _ _ _ _ ι _ ξ
  obtain ⟨n, l, y, a1, a2, a3⟩ := submodule_alg_hom_le_lem (k := k) ξ
  refine ⟨n, l, y, a1, a2, fun O hO => ?_, fun i => int _ _ fun O h => (O.valuation_le_one_iff _).1 (a3 O (fun a => h _ (Subalgebra.algebraMap_mem _ a)) 1 le_rfl
    (fun j => (O.valuation_le_one_iff _).2 (h _ (Algebra.subset_adjoin ⟨j, rfl⟩))) i)⟩
  have aux_sym_8407 := (aux_sym_2116 (b := ξ) (O := O)).1 le_rfl
  have aux_sym_6691 := (aux_sym_2116 (b := y) (O := O)).1 le_rfl
  exact le_antisymm (aux_sym_2116.2 ⟨aux_sym_6691.1, a3 O hO _ aux_sym_6691.1 aux_sym_6691.2⟩) (aux_sym_2116.2 ⟨aux_sym_8407.1, fun j => le_of_submodule_alg_hom_lem_3 O hO aux_sym_8407.2 (a2 j)⟩)

end AuxNs2186.AuxNs6587
