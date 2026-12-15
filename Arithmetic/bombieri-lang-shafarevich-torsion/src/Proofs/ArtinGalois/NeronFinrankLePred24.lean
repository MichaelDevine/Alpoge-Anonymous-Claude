module
public import Proofs.SchemesCurves.NeronRegularOn

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron
open NumberField IsDedekindDomain Module

def IsFinrankLePred24 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  IsSchemesCurvesPropPred70 C fun K _ _ _ m H => m.mvpolyPolyIdealDef_80 ≤ ((finrank ℚ K * H : ℝ) : EReal)

def ArtinGaloisNs2320 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety K)
  (S : Finset (HeightOneSpectrum (𝓞 K))) (m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim), A.dim = g ∧
    A.IsMatrixExistsPred160 ∧ (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) ∧ m.Regular2 ∧
    ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L), ∃ (A' : AbelianVariety L)
      (ψ : A.SchemesCurvesStruct8 →+* A'.SchemesCurvesStruct8), IsCompositum a (algebraMap K _) (algebraMap L _) ψ

end Arithmetic2.AbelianHeights.Neron
