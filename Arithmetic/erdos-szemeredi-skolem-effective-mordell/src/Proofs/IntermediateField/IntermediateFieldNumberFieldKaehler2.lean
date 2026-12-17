module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6285
open NumberField IsDedekindDomain Module
open scoped nonZeroDivisors

def numberFieldAlgHomSubalgebraDef_4 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (x : Fin g → K), IsTranscendenceBasis L x →
  IsSmoothPlaceInternal L O → (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) → ∃ T : Fin g → K, AuxStruct170 w O T

def numberFieldAlgHomSubalgebraDef_3 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K), IsSmoothPlaceInternal L O →
  (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
  ∀ y : K, y ≠ 0 → ∃ c : L, c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O

def numberFieldSumDef_5 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : AuxNs1953 L K g) (ℓ : HeightOneSpectrum (𝓞 L) → ℝ), (Function.support ℓ).Finite →
  (∀ w, (ℓ w : EReal) ≤ m.intermediateFieldNumberFieldIdealDef w) → ((∑ᶠ w, ℓ w : ℝ) : EReal) ≤ m.ennrealSumDef_2

def numberFieldIdealAlgHomDef_5 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (I : FractionalIdeal (𝓞 L')⁰ L') : ℝ :=
  (FractionalIdeal.count L' w' I : ℝ) * aux_sym_3788 w (Ideal.absNorm w.asIdeal : L) /
    aux_sym_3788 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) * Real.log (Ideal.absNorm w.asIdeal)

def numberFieldFinrankLogDef_66 : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  (I : FractionalIdeal (𝓞 L')⁰ L'), I ≠ 0 →
  ∃ aux_sym_10991 : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 L'), (∀ w, IsAbovePlaceInternal w (aux_sym_10991 w)) ∧
    (Function.support fun w => numberFieldIdealAlgHomDef_5 w (aux_sym_10991 w) I).Finite ∧
    (finrank ℚ L : ℝ) / finrank ℚ L' * Real.log (FractionalIdeal.absNorm I) ≤ ∑ᶠ w, numberFieldIdealAlgHomDef_5 w (aux_sym_10991 w) I

def numberFieldAlgHomDef_25 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (g : ℕ) (x : Fin g → K),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) → IsTranscendenceBasis L x →
  ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L₁ K₁) (_ : Algebra K K₁),
    IsCompositumInternal (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) ∧
    IsTranscendenceBasis L₁ (algebraMap K K₁ ∘ x)

def intermediateFieldNumberFieldAlgHomDef_9 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (L₁ K₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] [Field K₁] [Algebra L₁ K₁] [Algebra K K₁]
  (L₃ K₃ : Type) [Field L₃] [NumberField L₃] [Algebra L L₃] [Field K₃] [Algebra L K₃] [Algebra L₃ K₃]
  [Algebra K K₃] [IsScalarTower L L₃ K₃] [IsScalarTower L K K₃]
  (w : HeightOneSpectrum (𝓞 L)) (w₁ : HeightOneSpectrum (𝓞 L₁)) (w₃ : HeightOneSpectrum (𝓞 L₃)),
  (∀ y : K, IsAlgebraic L y → y ∈ Set.range (algebraMap L K)) →
  IsCompositumInternal (algebraMap L L₁) (algebraMap L K) (algebraMap L₁ K₁) (algebraMap K K₁) →
  Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K₃)
    (IsScalarTower.toAlgHom L L₃ K₃)) →
  IntermediateField.adjoin L₃ (Set.range (algebraMap K K₃)) = ⊤ →
  IsAbovePlaceInternal w w₁ → IsAbovePlaceInternal w w₃ →
  ∃ (L₄ aux_sym_2985 : Type) (_ : Field L₄) (_ : NumberField L₄) (_ : Field aux_sym_2985)
    (_ : Algebra L L₄) (_ : Algebra L₁ L₄) (_ : Algebra L₃ L₄)
    (_ : Algebra L₄ aux_sym_2985) (_ : Algebra K aux_sym_2985) (_ : Algebra K₁ aux_sym_2985) (_ : Algebra K₃ aux_sym_2985) (_ : Algebra L₁ aux_sym_2985)
    (_ : Algebra L₃ aux_sym_2985)
    (_ : IsScalarTower L L₁ L₄) (_ : IsScalarTower L L₃ L₄)
    (_ : IsScalarTower L₁ L₄ aux_sym_2985) (_ : IsScalarTower L₁ K₁ aux_sym_2985) (_ : IsScalarTower K K₁ aux_sym_2985)
    (_ : IsScalarTower L₃ L₄ aux_sym_2985) (_ : IsScalarTower L₃ K₃ aux_sym_2985) (_ : IsScalarTower K K₃ aux_sym_2985)
    (w₄ : HeightOneSpectrum (𝓞 L₄)),
    IsAbovePlaceInternal w₁ w₄ ∧ IsAbovePlaceInternal w₃ w₄ ∧
    IsCompositumInternal (algebraMap L L₄) (algebraMap L K) (algebraMap L₄ aux_sym_2985) (algebraMap K aux_sym_2985) ∧
    IsCompositumInternal (algebraMap L₁ L₄) (algebraMap L₁ K₁) (algebraMap L₄ aux_sym_2985) (algebraMap K₁ aux_sym_2985)

def numberFieldAlgHomSubalgebraDef_6 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (ω : ⋀[K]^g Ω[K⁄L]) (I : FractionalIdeal (𝓞 L)⁰ L), I ≠ 0 → (I : Set L) = smoothMultipliers_2 L (𝓞 L) ω →
  ∀ w : HeightOneSpectrum (𝓞 L), ∃ O : Subalgebra (𝓞 L) K, IsSmoothPlaceInternal L O ∧
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) ∧
    ∀ c : L, c ≠ 0 → RegularOnInternal L O (algebraMap L K c • ω) → FractionalIdeal.count L w I ≤ aux_sym_3788 w c

def kaehlerAlgHomSumDef_2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ)
  (O : ValuationSubring K) (T : Fin g → K),
  (∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) →
  (∀ y : K, y ≠ 0 → ∃ c : L, algebraMap L K c ≠ 0 ∧ y / algebraMap L K c ∈ O ∧ algebraMap L K c / y ∈ O) →
  ∀ (c : K) (ω : ⋀[K]^g Ω[K⁄L]), InLogLatticeInternal O c ω →
    ∃ a ∈ O, ω = c • a • exteriorPower.ιMulti K g (fun i => KaehlerDifferential.D L K (T i))

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6285
