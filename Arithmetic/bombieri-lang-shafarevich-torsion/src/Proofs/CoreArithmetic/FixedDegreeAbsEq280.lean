import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

namespace Arithmetic2.FixedDegree
open PolynomialRingsValuesNs4

theorem abs_eq_lem_280 : IsPolynomialRingsEqPred1106 := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end Arithmetic2.FixedDegree
