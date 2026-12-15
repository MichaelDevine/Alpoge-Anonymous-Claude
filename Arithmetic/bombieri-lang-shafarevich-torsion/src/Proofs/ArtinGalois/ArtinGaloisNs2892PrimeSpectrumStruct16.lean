module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

def PrimeSpectrumValStruct16 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (x : Fin g → K), IsTranscendenceBasis L x →
  IsSmoothPlace L O → (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) → ∃ T : Fin g → K, IsChart w O T

def PrimeSpectrumValStruct14 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K), IsSmoothPlace L O →
  (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
  ∀ y : K, y ≠ 0 → ∃ c : L, c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O

def IsPrimeSpectrumIdealSuppLePred : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AbelianHeightsNs168 L K g) (ℓ : HeightOneSpectrum (𝓞 L) → ℝ), (Function.support ℓ).Finite →
  (∀ w, (ℓ w : EReal) ≤ m.PrimeSpectrumInjPrimeSpectrumStruct w) → ((∑ᶠ w, ℓ w : ℝ) : EReal) ≤ m.primeSpectrumSumDef

def primeSpectrumIdealDef_4 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (I : FractionalIdeal (𝓞 L')⁰ L') : ℝ :=
  (FractionalIdeal.count L' w' I : ℝ) * placeOrder w (Ideal.absNorm w.asIdeal : L) /
    placeOrder w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) * Real.log (Ideal.absNorm w.asIdeal)

def PrimeSpectrumIdealNormIdealStruct20 : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  (I : FractionalIdeal (𝓞 L')⁰ L'), I ≠ 0 →
  ∃ IsCoreArithmeticExistsPred526 : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 L'), (∀ w, IsAbovePlace w (IsCoreArithmeticExistsPred526 w)) ∧
    (Function.support fun w => primeSpectrumIdealDef_4 w (IsCoreArithmeticExistsPred526 w) I).Finite ∧
    (finrank ℚ L : ℝ) / finrank ℚ L' * Real.log (FractionalIdeal.absNorm I) ≤ ∑ᶠ w, primeSpectrumIdealDef_4 w (IsCoreArithmeticExistsPred526 w) I

def ArtinGaloisStruct648 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (g : ℕ) (x : Fin g → K),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) → IsTranscendenceBasis L x →
  ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L₁ K₁) (_ : Algebra K K₁),
    IsCompositum (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) ∧
    IsTranscendenceBasis L₁ (algebraMap K K₁ ∘ x)

def PrimeSpectrumStruct32 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ K₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁] [Algebra L₁ K₁] [Algebra K K₁]
  (L₃ K₃ : Type) [Field L₃] [NumberField L₃] [Algebra L L₃] [Field K₃] [Algebra L K₃] [Algebra L₃ K₃]
  [Algebra K K₃] [IsScalarTower L L₃ K₃] [IsScalarTower L K K₃]
  (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₃ : HeightOneSpectrum (𝓞 L₃)),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) →
  IsCompositum (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) →
  Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K₃)
    (IsScalarTower.toAlgHom L L₃ K₃)) →
  IntermediateField.adjoin L₃ (Set.range (algebraMap K K₃)) = ⊤ →
  IsAbovePlace w w₁ → IsAbovePlace w w₃ →
  ∃ (L₄ val_fld_1698 : Type) (_ : Field L₄) (_ : NumberField L₄) (_ : Field val_fld_1698)
    (_ : Algebra L L₄) (_ : Algebra L₁ L₄) (_ : Algebra L₃ L₄)
    (_ : Algebra L₄ val_fld_1698) (_ : Algebra K val_fld_1698) (_ : Algebra K₁ val_fld_1698) (_ : Algebra K₃ val_fld_1698) (_ : Algebra L₁ val_fld_1698)
    (_ : Algebra L₃ val_fld_1698)
    (_ : IsScalarTower L L₁ L₄) (_ : IsScalarTower L L₃ L₄)
    (_ : IsScalarTower L₁ L₄ val_fld_1698) (_ : IsScalarTower L₁ K₁ val_fld_1698) (_ : IsScalarTower K K₁ val_fld_1698)
    (_ : IsScalarTower L₃ L₄ val_fld_1698) (_ : IsScalarTower L₃ K₃ val_fld_1698) (_ : IsScalarTower K K₃ val_fld_1698)
    (w₄ : HeightOneSpectrum (𝓞 L₄)),
    IsAbovePlace w₁ w₄ ∧ IsAbovePlace w₃ w₄ ∧
    IsCompositum (algebraMap L L₄) (algebraMap L K) (algebraMap L₄ val_fld_1698) (algebraMap K val_fld_1698) ∧
    IsCompositum (algebraMap L₁ L₄) (algebraMap L₁ K₁) (algebraMap L₄ val_fld_1698) (algebraMap K₁ val_fld_1698)

def PrimeSpectrumIdealValStruct8 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (ω : ⋀[K]^g Ω[K⁄L]) (I : FractionalIdeal (𝓞 L)⁰ L), I ≠ 0 → (I : Set L) = smoothMultipliers L (𝓞 L) ω →
  ∀ w : HeightOneSpectrum (𝓞 L), ∃ O : Subalgebra (𝓞 L) K, IsSmoothPlace L O ∧
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) ∧
    ∀ c : L, c ≠ 0 → RegularOn L O (algebraMap L K c • ω) → FractionalIdeal.count L w I ≤ placeOrder w c

def SumStruct150 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ)
  (O : ValuationSubring K) (T : Fin g → K),
  (∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) →
  (∀ y : K, y ≠ 0 → ∃ c : L, algebraMap L K c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O) →
  ∀ (c : K) (ω : ⋀[K]^g Ω[K⁄L]), InLogLattice O c ω →
    ∃ a ∈ O, ω = c • a • exteriorPower.ιMulti K g (fun i => KaehlerDifferential.D L K (T i))

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
