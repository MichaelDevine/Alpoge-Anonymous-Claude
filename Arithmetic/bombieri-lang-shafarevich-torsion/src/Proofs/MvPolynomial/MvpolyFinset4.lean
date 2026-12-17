import Proofs.NumberField.NumberFieldMvpolyMatrix58

noncomputable section

open MvPolynomial

namespace aux_sym_4033.AuxNs305

def AuxNs5196 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
  [Algebra.FiniteType ℤ A], ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
    mvpolyDef_82 F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀

end aux_sym_4033.AuxNs305
