module
public import Proofs.PolynomialRings.AbelianHeightsNs164MvpolyPolyPred146

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.ArtinGaloisNs2570
open NumberField IsDedekindDomain Module

def IsArtinGaloisMemPred68 : Prop := ∀ (L K L₂ K₂ : Type) [Field L] [CharZero L] [Field K] [Algebra L K]
  [Field L₂] [Algebra L L₂] [FiniteDimensional L L₂] [Field K₂] [Algebra L₂ K₂] (q : K →+* K₂),
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) →
  (algebraMap L₂ K₂).comp (algebraMap L L₂) = q.comp (algebraMap L K) →
  IntermediateField.adjoin L₂ (Set.range q) = ⊤ →
  ∀ x : K₂, IsAlgebraic L₂ x → x ∈ Set.range (algebraMap L₂ K₂)

def IsArtinGaloisMemPred56 : Prop := ∀ (L K L₃ K₃ L' K' : Type) [Field L] [CharZero L] [Field K]
  [Algebra L K] [Field L₃] [Algebra L L₃] [FiniteDimensional L L₃] [Field K₃] [Field L'] [Field K']
  (p : L₃ →+* K₃) (q : K →+* K₃) (j : L →+* L') (c : L' →+* K') (φ : K →+* K') (β : L₃ →+* L'),
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) →
  p.comp (algebraMap L L₃) = q.comp (algebraMap L K) →
  Subfield.closure (Set.range p ∪ Set.range q) = ⊤ →
  IsCompositum j (algebraMap L K) c φ → β.comp (algebraMap L L₃) = j →
  (letI := β.toAlgebra; FiniteDimensional L₃ L') →
  ∃ κ : K₃ →+* K', κ.comp q = φ ∧ κ.comp p = c.comp β ∧ IsCompositum β p c κ

def PrimeSpectrumStruct10 : Prop := ∀ (L L₂ : Type) [Field L] [NumberField L] [Field L₂] [NumberField L₂]
  [Algebra L L₂] (w : HeightOneSpectrum (𝓞 L)) (w₂ : HeightOneSpectrum (𝓞 L₂)), IsAbovePlace w w₂ →
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' : Type) [Field L']
    [NumberField L'] (b : L₁ →+* L') (w' : HeightOneSpectrum (𝓞 L')),
    @IsAbovePlace L L' _ _ _ _ (b.comp a).toAlgebra w w' →
    ∃ β : L₂ →+* L', β.comp (algebraMap L L₂) = b.comp a ∧
      @IsAbovePlace L₂ L' _ _ _ _ β.toAlgebra w₂ w'

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.ArtinGaloisNs2570
