module
public import Proofs.CoreArithmetic.CoreArithmeticNs2468CoeffMemPred2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
open NumberField Neron Dual

def IsCoeffExistsPred22 : Prop := ConvexMeasureNs1966 → IsArtinGaloisPropPred34 fun L K F _ _ _ _ _ _ _ ψ =>
  ∀ (g : ℕ) (m : AbelianHeightsNs168 L K g) (O : ValuationSubring K), CombinatoricsGraphNs90 (ψ m.coeff) (fun j => ψ (m.coord j)) →
    (∀ c : L, algebraMap L K c ∈ O) →
    ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
      (b : L →+* L') (O' : ValuationSubring K') (c : L') (n : ℕ) (A : Fin n → K') (f : Fin n → Fin g → K'),
      IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ Algebra.IsAlgebraic K K' ∧
      O'.comap (algebraMap K K') = O ∧ (∀ l : L', algebraMap L' K' l ∈ O') ∧ c ≠ 0 ∧
      (∀ j, A j ∈ O' ∧ ∀ i, f j i ∈ O') ∧
      algebraMap L' K' c • m.primeSpectrumCoeffDef L' K' =
        ∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)

def ArtinGaloisNs1738 : Prop := ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L']
  [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] (b : L →+* L') (O : ValuationSubring K),
  IsCompositum b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → (∀ c : L, algebraMap L K c ∈ O) →
    ∀ z : K', ((algebraMap K K').comp O.subtype).IsIntegralElem z →
      z ∈ Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K'))

def CoreArithmeticNs680 : Prop := ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'] (O : ValuationSubring K)
  (O' : ValuationSubring K'), Algebra.IsAlgebraic K K' → O'.comap (algebraMap K K') = O →
    ∀ y ∈ O', ∃ r s : K', ((algebraMap K K').comp O.subtype).IsIntegralElem r ∧
      ((algebraMap K K').comp O.subtype).IsIntegralElem s ∧ s ≠ 0 ∧ s⁻¹ ∈ O' ∧ y * s = r

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticNs2468
