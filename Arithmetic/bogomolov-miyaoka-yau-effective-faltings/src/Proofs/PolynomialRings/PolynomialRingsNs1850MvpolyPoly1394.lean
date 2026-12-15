module
public import Proofs.AbelianHeights.CorollariesArtinGaloisHelpers

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open MvPolynomial

def mvpolyPolyDef_1394 {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {h_step_hyp_20042 : Type}
    {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ) (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} {T : Finset ι} (v : T → ι → F) (wittSubspaceDef_1026 : Fin (r + 1) → ι) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) : F :=
  (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (wittSubspaceDef_1026 l)).det

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
