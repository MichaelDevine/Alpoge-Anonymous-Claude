import Statements.DedekindConjecture
import Proofs.DedekindZetaQuotients

set_option autoImplicit false

namespace DedekindConjectureProofC

theorem aux_sym_8590 : DedekindConjecture.Quotient := by
  first
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := aux_sym_10207.DedekindZetaRelations.dedekind_zeta_quotient k K
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := aux_sym_10207.DedekindZetaRelations.dedekind_zeta_quotient K k
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact aux_sym_10207.DedekindZetaRelations.dedekind_zeta_quotient

end DedekindConjectureProofC
