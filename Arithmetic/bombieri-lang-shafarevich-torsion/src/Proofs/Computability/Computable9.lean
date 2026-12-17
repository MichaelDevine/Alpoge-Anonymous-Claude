import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.Valuation.ValuationDerivationMvpolyMem

set_option autoImplicit false
namespace AuxNs2186.AuxNs2683
theorem aux_sym_4293 (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) (aux_sym_8551 : aux_sym_9017.auxDef_13503) : AuxNs2186.AuxNs539 := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, ((aux_sym_3549 id _).2 Computable.id ((aux_sym_3549 _ id).2 ((aux_sym_3549 id _).2 Computable.id Computable.succ).2.1 Computable.id).2.2.1).2.1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 hs ι _ x l u b J aux_sym_2231 y _ j aux_sym_3336 t mt t' mt'
  have p := aux_sym_9017.AuxNs3425.aux_sym_308.1 aux_sym_2231.2.2.1
  have f := fun m => (aux_sym_8551 k K fg σ z D aux_sym_4243 m).1
  by_cases aux_sym_3389 : x b = 0
  · exact aux_sym_216 f hs aux_sym_2231.2.2.2 (mul_ne_zero aux_sym_2231.2.1 one_ne_zero) (p none) (fun i => by simp [y, aux_sym_3389]) aux_sym_3336 mt mt'
  · refine aux_sym_216 f hs aux_sym_2231.2.2.2 (mul_ne_zero aux_sym_2231.2.1 aux_sym_3389) (p (some b)) (fun i => ?_) aux_sym_3336 mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ aux_sym_3389]
    exact p (some (J i))
end AuxNs2186.AuxNs2683
