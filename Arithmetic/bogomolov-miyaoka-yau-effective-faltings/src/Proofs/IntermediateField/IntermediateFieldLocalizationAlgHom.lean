module
public import Proofs.NumberField.NumberFieldDerivationMvpoly43

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

instance h_step_38302 {σ R : Type} [CommRing R] [IsDomain R] :
    IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

abbrev localizationDef_14 (F : Type) [Field F] (d : ℕ) : Type :=
  FractionRing (MvPowerSeries (Fin d) (AlgebraicClosure F))

abbrev intermediateFieldAlgHomDef_20 {ι T F : Type} [Field F] {r d : ℕ}
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w : ι → MvPowerSeries T F) (aux_sym_10735 : Fin (r + 1) → ι) :
    IntermediateField (AlgebraicClosure F) (localizationDef_14 F d) :=
  IntermediateField.adjoin (AlgebraicClosure F)
    (Set.range fun l =>
      algebraMap (MvPowerSeries (Fin d) (AlgebraicClosure F)) (localizationDef_14 F d) (Φ (w (aux_sym_10735 l))))

end AuxNs3019.AuxNs4389
