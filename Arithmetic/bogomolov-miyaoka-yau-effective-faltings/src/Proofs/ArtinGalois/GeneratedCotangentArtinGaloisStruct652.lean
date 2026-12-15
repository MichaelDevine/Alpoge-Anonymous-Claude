module
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRings990

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

instance h_step_hyp_43370 {σ R : Type} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

abbrev ArtinGaloisStruct652 (F : Type) [Field F] (d : ℕ) : Type :=
  FractionRing (MvPowerSeries (Fin d) (AlgebraicClosure F))

abbrev artinGaloisDef_1238 {ι T F : Type} [Field F] {r d : ℕ}
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w : ι → MvPowerSeries T F) (wittSubspaceDef_1026 : Fin (r + 1) → ι) :
    IntermediateField (AlgebraicClosure F) (ArtinGaloisStruct652 F d) :=
  IntermediateField.adjoin (AlgebraicClosure F)
    (Set.range fun l =>
      algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (ArtinGaloisStruct652 F d) (Φ (w (wittSubspaceDef_1026 l))))

end Corollaries.GeneratedCotangent
