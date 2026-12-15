module
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

namespace Corollaries.GeneratedCotangent.EffectiveForm

def coreArithmeticDef_1554 (m m' : ℕ) : ℕ := max m ((m' + 1) ^ (m' + 1))

def coreArithmeticDef_2284 (w : ℕ → ℕ) (m : ℕ) : ℕ := coreArithmeticDef_1554 m (w m)

end Corollaries.GeneratedCotangent.EffectiveForm
