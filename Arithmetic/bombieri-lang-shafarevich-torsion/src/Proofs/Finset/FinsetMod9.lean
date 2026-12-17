import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3
import Proofs.IntermediateField.IntermediateFieldValuationDerivation28
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq6
set_option autoImplicit false
namespace aux_sym_9017.AuxNs1748
theorem den (aux_sym_7649 : aux_sym_9017.auxDef_12162) : aux_sym_9017.auxDef_4243 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fr σ ι _ _ _ z D x m c g fg aux_sym_4243 aux_sym_1573
  have t := of_alg_hom_lem_188 j aux_sym_4243.tb fr.2
  obtain ⟨D₀, d0, -⟩ := (aux_sym_7649 k K fg σ z t).1
  refine aux_sym_216 j t fg aux_sym_4243.tb aux_sym_4243.fg fr.1 g fun O o a b aux_sym_4428 => ?_
  obtain ⟨u, hu, e⟩ := aux_sym_1573 O ⟨o, a⟩
  have h1 : ht (j ∘ x) O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b (x i)))
  have h2 : O.valuation (AuxNs5267.aux_sym_2504.J.aux_sym_7980 D u) ≤ 1 := aux_sym_3558 O _ fun p q => aux_sym_4428 (D p) (fun y => ⟨_, (aux_sym_9017.AuxNs572.aux_sym_158 j t d0.dual aux_sym_4243.dual p y).symm⟩) _ (hu q)
  exact (O.valuation_le_one_iff _).1 (e.trans (mul_le_one' (pow_le_one' h1 c) (pow_le_one' h2 m)))
end aux_sym_9017.AuxNs1748
