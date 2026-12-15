import Proofs.SchemesCurves.SchemeSchemesCurvesNs894
import Proofs.SchemesCurves.ParshinCombinatoricsGraphChain
import Proofs.WittSubspace.ParshinWittSubspaceNs18
import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def matrix_linear_eq_lem_128 : Ideal (∀ i, B i) := Ideal.pi fun i => Ideal.span {c : B i | ∃ b ∈ B i, (c : K) = d b / θ i}

def IsSchemesCurvesExistsPred156 [IsDiscreteValuationRing O] (s : ℝ) : Prop := (∀ i, ConvexMeasureStruct14 O d (B i) (θ i)) ∧
  (∀ W, WittSubspaceWeightNs2 O W → (B (ch W) : Set K) ⊆ W) ∧ ∃ (P : Type) (_ : Finite P)
    (ev : P → (∀ i, B i) →+* AlgebraicClosure (ResidueField O)) (m : P → ℕ), SchemesCurvesNs894 O (matrix_linear_eq_lem_128 O d B θ) ev m s ∧
      ∀ h : ∀ i, B i, (∀ p, ev p h = 0) → PolynomialRingsNs2168 O d B θ ch fun i => h i

end

def SchemeStruct4 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants_2 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, IsNodalChart t U θ → ∃ B θ', ConvexMeasureStruct14 O d B θ' ∧ (B : Set C.field) = e '' submoduleDef_2 U ∧
        (∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ submoduleDef_2 U, IsUnitAt y (e.symm (d (e b) / θ'))) ∧
        ∀ b ∈ submoduleDef_2 U, D (Base t) _ b = e.symm (d (e b) / θ') • θ

def SchemesCurvesStruct176 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (s : ℝ) (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → IsSumSchemeExistsPred C O s →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), IsSchemesCurvesExistsPred156 O d B θ ch s

def IsLinIndepSubmoduleSumIffPred2 : Prop := ArtinGaloisStruct466 fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch
  (s : ℝ) (N : ℕ → ℕ), IsSchemesCurvesExistsPred156 O d B θ ch s → (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧
    ∀ φ, MatrixLinearNs2330 d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ (ν : ℕ) (m : ℕ → ℕ) (G : ∀ w, Fin (N w) → K), ν ≤ N 2 ∧
    (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ (∀ w ≥ 2, LinearRecurrenceNs4 O d B θ w (G w)) ∧
    (∀ j : Fin (N 2), ν ≤ j → PolynomialRingsNs2168 O d B θ ch fun i => G 2 j / θ i ^ 2) ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
      (∀ i i' l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, (G n₀ i * d (G n₀ i') - G n₀ i' * d (G n₀ i)) * G n₁ l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, j.1 < ν → y j ∈ maximalIdeal O ^ m j.1) ∧
      ∀ (i : Fin (N 2)) l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, G 2 i * G (2 * n₀ + n₁ - 1) l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, ν ≤ i.1 → j.1 < ν → y j ∈ maximalIdeal O

def IsFinPlaceSumIffPred : Prop := IsSchemesCurvesPropPred84 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : Plane F K n') (l : FinitePlace F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch (s : ℝ), O ≠ ⊤ → d ≠ 0 →
  2 ≤ genus ArtinGaloisStruct462 K → (∀ a, a ∈ O ↔ l a ≤ 1) → (∀ y, C.WittSubspaceNs42 F y ↔ y ∈ Set.range (algebraMap K₀ K)) →
  IsSchemesCurvesExistsPred156 O d B θ ch s → ∃ (ν : ℕ) (m : ℕ → ℕ), ν ≤ dim (genus ArtinGaloisStruct462 K) 2 ∧ (∀ i, 0 < m i) ∧
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ IsWittSubspaceExistsPred110 C X (genus ArtinGaloisStruct462 K) l ν m

def IsFinPlaceIdealValIffPred2 : Prop := WittSubspaceLawsNs2.IsWittSubspacePropPred34 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : Plane F K n) (X : Frame ArtinGaloisStruct462 K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ genus ArtinGaloisStruct462 K → (∀ y, P.WittSubspaceNs42 F y ↔ y ∈ Set.range j) → P.WittSubspaceNs42 F X.x →
    IsSumSchemeExistsPred C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (genus ArtinGaloisStruct462 K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        IsWittSubspaceExistsPred110 P X (genus ArtinGaloisStruct462 K) l ν m

end Arithmetic2.Parshin.Scheme
