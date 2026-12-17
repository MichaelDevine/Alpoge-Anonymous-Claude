import Proofs.MvPolynomial.MvpolyMatrixDet128
import Proofs.MvPolynomial.MvpolyFinrankSubmodule8

set_option autoImplicit false
namespace aux_sym_7646

theorem aux_lem_14915 : mvpolyRingHomEvalDef_6 → aux_sym_311 := fun gb N A E J _ _ _ _ _ _ G d hd => by
  obtain ⟨-, a, -, b⟩ := gb N A J G
  obtain ⟨u, n, u0, h⟩ := MvpolyFinrankNs6.aux_decl_21 (gen G) (a d hd).1
  refine ⟨u, u0, fun L _ φ hφ k => ?_⟩
  rw [(b L φ).1, (b E (algebraMap A E)).1]
  exact (h L φ hφ k).trans (h E (algebraMap A E) ((map_ne_zero_iff _ (IsFractionRing.injective A E)).2 u0) k).symm

end aux_sym_7646
