import Proofs.ArtinGalois.ArtinGaloisNs790JacobianConvexMeasureCone

namespace ArtinGaloisNs790

def IsPrimeNormExistsPred8 : Prop :=
  ∀ (k : AlgClosureLoc10) [NumberField k] (p : ℕ) [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (z : AlgebraicNumbers),
    (∀ g : CoreArithmeticNs92 k, IsNormAbsPrimeLePred e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end ArtinGaloisNs790
