import Statements.DedekindConjecture
import Proofs.CoreArithmetic.CoreArithmeticNs2906CoreArithmeticEq

set_option autoImplicit false

namespace CoreArithmeticNs1214

theorem conjecture_proved_entry : DedekindConjecture.Quotient := by
  first
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_18674 k K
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
     obtain ⟨g, hg, h⟩ := ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_18674 K k
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact ArtinDedekindLSeries.CoreArithmeticNs2906.core_arithmetic_eq_lem_18674

end CoreArithmeticNs1214
