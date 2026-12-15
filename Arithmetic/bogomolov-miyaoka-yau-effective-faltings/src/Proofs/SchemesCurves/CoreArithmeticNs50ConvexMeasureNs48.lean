import Proofs.SchemesCurves.ParshinAmple
import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs50

open Module CoreArithmeticNs3662 DynamicalSetting SmoothCurve Scheme IsLocalRing

set_option linter.unusedVariables false

def ConvexMeasureNs48 {B E : Type} [CommRing B] [Field E] (c : Set B) (δ : B → B) (Q : ValuationSubring E) : Prop :=
  ∀ (P : B →+* Q) (R : E) (ρ : B → Q), (∃ b, P (δ b) ≠ 0) → (∀ b, (ρ b : E) = R * P (δ b)) →
    (∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ a b, D (a * b) = P a • D b + P b • D a) →
      (∀ a ∈ c, D a = 0) → ∀ b b', ρ b • D b' = ρ b' • D b) → R ∈ Q

def CoreArithmeticNs2216 : Prop := ∀ (A B E : Type) [CommRing A] [CommRing B] [Field E] [Algebra A B] (δ : Derivation A B B)
  (Q : ValuationSubring E), IsDualising δ → IsNodal δ → ConvexMeasureNs48 (.range (algebraMap A B)) δ Q

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def SchemesCurvesNs516 (A B : Set K) : Prop := ∀ W : ValuationSubring K, A ⊆ W → B ⊆ W → ∀ a ∈ A, ∃ s ∈ B, s ∉ W.nonunits ∧ s * a ∈ B

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (δ : ∀ i, B i → B i)

structure IsStable : Prop where
  patch : ∀ i, ConvexMeasureStruct14 O d (B i) (θ i)
  cover : ∀ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 O W → ∃ i, (B i : Set K) ⊆ W
  deriv_sum_eq_of_coeff_lem : ∀ i b, (δ i b : K) = d b / θ i
  bound : ∀ i (Q : ValuationSubring ArtinGaloisStruct462), ConvexMeasureNs48 (.range (algebraMap O (B i))) (δ i) Q
  gen : ∀ i (W : ValuationSubring K), SmoothCurve.Over F W → (B i : Set K) ⊆ W → ∃ b ∈ B i, d b / θ i ∉ W.nonunits
  IsAbsExistsPred210 : ∀ i j, SchemesCurvesNs516 (B i : Set K) (B j) ∧
    ∀ W : ValuationSubring K, (B i : Set K) ⊆ W → (B j : Set K) ⊆ W → θ i / θ j ∈ W
  core_arithmetic_eq_lem_17060 : ∀ W : ValuationSubring K, Scheme.WittSubspaceWeightNs2 O W → ∃ (w : ℕ) (s : K) (A : Subring K),
    (∀ i, s / θ i ^ w ∈ B i ∧ SchemesCurvesNs516 (B i) (A : Set K)) ∧
    (A : Set K) ⊆ W ∧ ∀ (V : ValuationSubring K) i, (B i : Set K) ⊆ V → ((A : Set K) ⊆ V ↔ s / θ i ^ w ∉ V.nonunits)

end

def IsSchemesCurvesPropPred114 (p : ∀ {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F ArtinGaloisStruct462] [Algebra K₀ K]
    [Algebra ArtinGaloisStruct462 K] (_ : Frame ArtinGaloisStruct462 K) (_ : Derivation F K₀ K₀) (O : ValuationSubring F) (Q : ValuationSubring ArtinGaloisStruct462),
    (O →+* Q) → Prop) : Prop := IsSchemesCurvesPropPred84 fun {F _ _} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F)
  (Q : ValuationSubring ArtinGaloisStruct462) (ι : O →+* Q), O ≠ ⊤ → (∀ a, algebraMap F ArtinGaloisStruct462 a ∈ Q ↔ a ∈ O) →
    (∀ a, (ι a : ArtinGaloisStruct462) = algebraMap F ArtinGaloisStruct462 a) → p X d O Q ι

def ConvexMeasureNs1108 : Prop := IsSchemesCurvesPropPred114 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, ConvexMeasureStruct14 O d B θ →
  ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) → ∃ (P : Place ArtinGaloisStruct462 K) (π : B →+* Q),
    ∀ b : B, P.suppSumProdDef 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧ residue Q (π b) = e b

def ring {K₀ : Type} (K : Type) [Field K₀] [Field K] [Algebra K₀ K] [Algebra ArtinGaloisStruct462 K] (B : Set K₀)
    (Q : ValuationSubring ArtinGaloisStruct462) : Subring K := .closure (algebraMap K₀ K '' B ∪ algebraMap ArtinGaloisStruct462 K '' Q)

def CoreArithmeticNs3364 : Prop := IsSchemesCurvesPropPred114 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, ConvexMeasureStruct14 O d B θ →
  ((∃ W : ValuationSubring K₀, Scheme.WittSubspaceWeightNs2 O W ∧ (B : Set K₀) ⊆ W) → ∀ h : K, h ≠ 0 →
    (∀ P : Place ArtinGaloisStruct462 K, (∀ b ∈ B, P.suppSumProdDef 0 (algebraMap K₀ K b)) → P.suppSumProdDef 0 h) → ∃ (κ : ArtinGaloisStruct462)
      (_ : κ • h ∈ ring K (B : Set K₀) Q), (∃ e : ring K (B : Set K₀) Q →+* ResidueField Q,
        (∀ (a : Q) ha, e ⟨algebraMap ArtinGaloisStruct462 K a, ha⟩ = residue Q a) ∧ e ⟨κ • h, ‹_›⟩ ≠ 0) ∧
      ∃ W : ValuationSubring K, (∀ a, algebraMap ArtinGaloisStruct462 K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧
        κ • h ∉ W.nonunits ∧ ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap ArtinGaloisStruct462 K a ∉ W.nonunits) ∧
  ∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ (a : O) b, D (a • b) = ι a • D b) →
    ∀ (r : ℕ) (a : Fin r → Q) (b : Fin r → B), ∑ l, (a l : ArtinGaloisStruct462) • algebraMap K₀ K (b l) = 0 → ∑ l, a l • D (b l) = 0

def Core : Prop := IsSchemesCurvesPropPred114 fun {_ K₀ K} _ _ _ _ _ _ _ X d O Q ι => ∀ (n : ℕ) (B : Fin n → Subalgebra O K₀) θ δ,
  IsStable O d B θ δ →
  ∀ (N : ℕ) (G : Fin N → K₀) (g : ∀ i, Fin N → B i), LinearRecurrenceNs4 O d B θ 2 G → (∀ i j, (g i j : K₀) = G j / θ i ^ 2) →
  ∀ (r : ℕ) (i : Fin r → Fin n) (e : ∀ l, B (i l) →+* ResidueField Q),
    (∀ l, (∀ a, e l (algebraMap O _ a) = residue Q (ι a)) ∧ ∀ b, e l (δ _ b) = 0) →
    (∀ l l', (∀ b : B (i l), ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a ∧ e l' s * e l b = e l' a) → l = l') →
      LinearIndependent (ResidueField Q) fun l j => e l (g (i l) j)

def IsMatrixLinearEqPred518 : Prop := CoreArithmeticNs2216
def IsSchemesCurvesEqPred380 : Prop := SchemesCurvesStruct36 → LinearRecurrenceNs64 → ConvexMeasureNs1108
def IsSchemesCurvesEqPred110 : Prop := SchemesCurvesStruct36 → LinearRecurrenceNs64 → CoreArithmeticNs3364
def IsArtinGaloisEqPred580 : Prop := SchemesCurvesStruct36 → LinearRecurrenceNs64 → ConvexMeasureNs1108 → CoreArithmeticNs3364 → Core

end Arithmetic2.Parshin.CoreArithmeticNs50
