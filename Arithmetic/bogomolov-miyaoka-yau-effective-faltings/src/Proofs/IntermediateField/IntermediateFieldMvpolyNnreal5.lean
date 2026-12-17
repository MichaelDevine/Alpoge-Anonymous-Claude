import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem aux_sym_811 : auxDef_10510 := by
  intro hB L Ω K _ _ _ _ _ t x _ hx S
  have hM := hB.2.mean Ω K x hx
  obtain ⟨N, -, hS, -⟩ := hM.level AuxNs345.aux_decl_417 (insert x S)
  have hC : AuxNs699 Ω N.1 := (hM.aux_sym_7738 N).1
  refine ⟨N.1.restrictScalars Ω, hC, hS x (Finset.mem_insert_self x S), fun s hs => ?_⟩
  exact hS s (Finset.mem_insert_of_mem hs)

end aux_sym_5167.AuxNs6225.AuxNs4727
