import Proofs.PolynomialRings.ArtinGaloisNs928Genus

set_option autoImplicit false
namespace ArtinGaloisNs928
open IntermediateField UniformBounds Set

def Integral (k : Type) {Ω ι β : Type} [Field k] [Field Ω] [Algebra k Ω] (b : β → Ω) (J : Set ι) (y : ι → Ω) : Prop :=
  ∀ O : ValuationSubring Ω, IsDiscreteValuationRing O → (∀ c : k, algebraMap k Ω c ∈ O) → (∀ i, b i ∈ O) → MatrixLinearNs2764 J O.valuation y
def IntegralPoints : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG →
  ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω), (∃ j ∈ J, x j ≠ 0) → IsPolynomialRingsExistsPred52 Ω J x →
    (∀ G : Finset R, ∃ p : R → Ω, ArtinGaloisNs1088 Ω G p ∧ Integral k b J (p ∘ x)) → ∃ K : IntermediateField k R, K.FG ∧ adjoin Ω (K : Set R) = ⊤ ∧
      Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, ArtinGaloisNs1088 Ω G p → Integral k b J (p ∘ x) → p a ∈ range (algebraMap k Ω)

end ArtinGaloisNs928
