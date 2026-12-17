import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolySubmoduleIdealMem4
set_option autoImplicit false
open MvPolynomial
namespace aux_sym_7646
theorem aux_lem_31998 : mvpolyRingHomEvalDef_6 → AuxNs1717 := fun gb N E J _ _ _ G d hd => by
  obtain ⟨e, he⟩ := AuxNs4163.aux_sym_9646 (I := gen G) (S := aux_decl_279 (gen G)) (fun _ h => h) ((gb N E J G).2.1 d hd).1
  obtain ⟨l, hl⟩ := AuxNs4163.aux_sym_198 (S := aux_decl_279 (gen G)) fun f h i => by
    obtain ⟨u, hu⟩ := h i i
    exact ⟨u + 1, by rwa [pow_succ, mul_assoc]⟩
  exact ⟨l, e, fun k hk f hf h => he k hk f (hl f fun _ => ⟨0, by simpa using h⟩) hf⟩
end aux_sym_7646
