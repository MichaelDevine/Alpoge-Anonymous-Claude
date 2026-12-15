import Proofs.AbelianHeights.ArtinGaloisNs298Mono
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256

set_option autoImplicit false

namespace ArtinGaloisNs298.G
open OptimalSubvarieties

theorem polynomial_rings_eq_lem_6584 (al : IsMvpolyPolyFinrankLePred10 9) (sz : ∀ g M r 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲) R, ConvexMeasureSitesNs 9 g M → CombinatoricsGraphNs938 g r M R →
    D.CoreArithmeticNs2664 (absDef_574 g r) (CoreArithmeticNs1418.E 9 R)) : IsPolynomialRingsExistsPred454 := fun g M l =>
  ⟨l.absProdDef_2, l.mono (by norm_num) le_rfl, fun r 𝔲 D => ⟨(al g M l r 𝔲 D).1, fun R h => sz g M r 𝔲 D R l h⟩⟩

end ArtinGaloisNs298.G
