module
public import Proofs.AbelianHeights.CorollariesArtinGaloisHelpers
public import Proofs.WittSubspace.EffectiveFormTangent2
public import Proofs.WittSubspace.EffectiveFormCardLePred42
public import Proofs.PolynomialRings.FieldSized2

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

def specialise {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

def PolynomialRingsNs1504 (g : ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {r : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : ArtinGaloisHelpersNs4 ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Arithmetic2.V.EffectiveForm.Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧
  (∀ i, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧ specialise θ q = ρ i) ∧
  ∀ a b l, ∃ q, Arithmetic2.V.EffectiveForm.Bounded2 g q ∧ specialise θ q = ω.c a b l

def IsMvpolyPolyLePred24 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : ArtinGaloisHelpersNs4 ρ, PolynomialRingsNs1504 g θ ρ ω →
    ∀ (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ), Arithmetic2.V.EffectiveForm.Bounded2 g q → 0 < e →
    e ≤ g → (specialise θ q).IsHomogeneous e →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → aeval z (specialise θ q) ≠ 0 →
      logHeight z ≤ A g * abelianHeightsDef_184 z (aeval z (specialise θ q)) e +
        B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsMvpolyPolyLogHeightEqZeroPred (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : ArtinGaloisHelpersNs4 ρ, ω.Closed2 → PolynomialRingsNs1504 g θ ρ ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 →
      (∀ i, aeval z (ρ i) = 0) → ¬ ω.WittSubspaceNs904 (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsArtinGaloisEqPred1544 : Prop :=
  ∀ G G' : ℕ → ℕ, Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G' → Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 →
    Arithmetic2.V.EffectiveForm.Field.ArtinGaloisMainNs4 → Arithmetic2.V.EffectiveForm.Field.PolynomialRingsNs2248 → Arithmetic2.V.EffectiveForm.Field.PolynomialRingsStruct82 →
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.Field.IsMvpolyPolyExistsPred206 →
    Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.Field.IsPolynomialRingsExistsPred480 →
    Arithmetic2.V.EffectiveForm.IsMvpolyPolyInfPlaceNeZeroPred4 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) →
    IsMvpolyPolyLePred24 G' (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G')

def IsArtinGaloisEqPred536 : Prop :=
  ∀ G G' : ℕ → ℕ, Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G' → Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 →
    Arithmetic2.V.EffectiveForm.Field.PolynomialRingsNs2248 → Arithmetic2.V.EffectiveForm.IsMvpolyPolyInfPlaceNeZeroPred4 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) →
    IsMvpolyPolyLogHeightEqZeroPred (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G')

end Corollaries.GeneratedCotangent
