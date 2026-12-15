module
public import Proofs.WittSubspace.WittSubspaceNs1034PolynomialRingsNs2130

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
open MvPolynomial Arithmetic2.V.WittSubspaceNs60

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_214 {γ α R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (g : MvPolynomial (γ ⊕ α) ℤ) : specialize (f ∘ c) g = map f (specialize c g) := by
  induction g using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp_all [specialize]
  | mul_X p i hp =>
    simp only [specialize] at hp ⊢
    rcases i with i | i <;> simp_all

theorem abs_lt_lem_146 : IsMvpolyPolyEqPred62 := by
  refine ⟨?_, fun γ α R S _ _ f c g => polynomial_rings_eq_of_mvpoly_poly_lem_214 f c g⟩
  intro α β σ μ R S _ _ f den num e u a E mon q
  rcases q with l | (_ | _) | ⟨b, i⟩ <;>
    simp [mvpolyPolyAbsDef_8, map_rename, map_monomial]

end Arithmetic2.Variants.WittSubspaceNs612.WittSubspaceNs1034
