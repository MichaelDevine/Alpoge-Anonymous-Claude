import Proofs.MvPolynomial.MvpolyDetCard

namespace aux_sym_5167.AuxNs1036
open AuxNs3991

theorem aux_lem_5340 : auxDef_9449 := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end aux_sym_5167.AuxNs1036
