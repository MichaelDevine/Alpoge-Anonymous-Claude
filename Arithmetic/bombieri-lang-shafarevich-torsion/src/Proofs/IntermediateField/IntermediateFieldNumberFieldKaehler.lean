module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4709

open NumberField IsDedekindDomain IsLocalRing

def intermediateFieldNumberFieldKaehlerDef_3 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  numberFieldMvpolyCoeffDef_3 w T O → (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  ∀ S : Subalgebra (𝓞 L) (IntermediateField.adjoin L (Set.range T)), (∀ x, x ∈ S ↔ (x : K) ∈ O) →
    IsNoetherianRing S ∧ Algebra.EssFiniteType (𝓞 L) S ∧ Algebra.FormallySmooth (𝓞 L) S ∧
      ∀ t : Fin g → S, (∀ i, (((t i : IntermediateField.adjoin L (Set.range T))) : K) = T i) →
        Submodule.span S (Set.range fun i => KaehlerDifferential.D (𝓞 L) S (t i)) = ⊤

def algHomDef_120 : Prop := ∀ (V O F K : Type) [CommRing V] [IsDomain V] [ValuationRing V]
  [IsNoetherianRing V] [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Field K] [Algebra V O]
  [Algebra V F] [Algebra O K] [Algebra F K] [Algebra V K] [IsScalarTower V F K] [IsScalarTower V O K]
  [IsFractionRing V F] [IsFractionRing O K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
  [IsLocalHom (algebraMap V O)], (maximalIdeal V).map (algebraMap V O) = maximalIdeal O →
    Algebra.IsSeparable (ResidueField V) (ResidueField O) →
      Algebra.EssFiniteType V O ∧ Algebra.FormallyEtale V O

def polyLocalRingAlgHomDef : Prop := ∀ (V O : Type) [CommRing V] [IsLocalRing V] [CommRing O] [IsLocalRing O]
  [Algebra V O] [IsLocalHom (algebraMap V O)],
  (∀ x : O, ∃ q : Polynomial V, Polynomial.aeval x q ∈ maximalIdeal O ∧
    IsUnit (Polynomial.aeval x (Polynomial.derivative q))) →
  Algebra.IsSeparable (ResidueField V) (ResidueField O)

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs4709
