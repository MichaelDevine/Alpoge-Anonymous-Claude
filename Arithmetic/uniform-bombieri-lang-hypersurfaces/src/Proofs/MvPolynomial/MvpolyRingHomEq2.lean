module
public import Proofs.WittVector.WittNumberFieldMvpoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open MvPolynomial aux_sym_5167.V.aux_sym_309

private theorem eq_of_mvpoly_ring_hom_lem_10 {γ α R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R)
    (g : MvPolynomial (γ ⊕ α) ℤ) : specialize (f ∘ c) g = map f (specialize c g) := by
  induction g using MvPolynomial.induction_on with
  | C n => simp [specialize]
  | add p q hp hq => simp_all [specialize]
  | mul_X p i hp =>
    simp only [specialize] at hp ⊢
    rcases i with i | i <;> simp_all

theorem aux_lem_8433 : mvpolyRingHomDef_7 := by
  refine ⟨?_, fun γ α R S _ _ f c g => eq_of_mvpoly_ring_hom_lem_10 f c g⟩
  intro α β σ μ R S _ _ f den num e u a E mon q
  rcases q with l | (_ | _) | ⟨b, i⟩ <;>
    simp [mvpolyDef_41, map_rename, map_monomial]

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
