import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.PolynomialRings.PolynomialRingsNs2042MatrixLinearNs24
import Proofs.PolynomialRings.PolynomialRingsNs2042FewOptimal
import Proofs.MatrixLinear.UniformBoundsMvpolyPolyStruct118

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.S
open MvPolynomial IntermediateField Set GT Module
open UniformBounds (ArtinGaloisStruct382 MatrixLinearStruct36 IsMatrixLinearEqPred334 ArtinGaloisNs WittSubspaceNs64)
open UniformBounds.GeneralPosition (CutOutInWeight)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open Fintype (card)
def IsMvpolyPolyFinrankLePred6 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) (g : ι → MvPolynomial ι k) δ, adjoin k (range x) = ⊤ → (∀ i, (g i).totalDegree ≤ δ) →
  (AlgebraicIndependent k fun i => aeval x (g i)) → finrank (adjoin k (range fun i => aeval x (g i))) K ≤ (δ + 1) ^ card ι
def CardStruct2 : Prop := ArtinGaloisStruct382 fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → let X := {x : ι → k | ∀ A ∈ T, eval x A = 0}
  {x ∈ X | ∃ q, eval x q ≠ 0 ∧ ∀ x' ∈ X, eval x' q ≠ 0 → x' = x}.encard ≤ ((δ + 1) ^ card ι : ℕ)
def IsMvpolyPolyNcardExistsPred2 : Prop := ArtinGaloisStruct382 fun k _ => ∀ (ι : Type) [Fintype ι] δ (T : Set (MvPolynomial ι k)), (∀ A ∈ T, A.totalDegree ≤ δ) → ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ ((2 * δ + 4) ^ card ι : ℕ) ∧
  ⋃₀ 𝒵 = {x | ∀ A ∈ T, eval x A = 0} ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred univ Z
def IsArtinGaloisIffPred72 (p : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (N : ℕ), ℕ → (Fin N → L) → Prop) : Prop := ArtinGaloisStruct382 fun k _ => ∀ (L : Type) [Field L] [Algebra k L] N δ (X : Set (Fin N → k)) (ξ : Fin N → L),
  CutOutInWeight δ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → p k L N δ ξ
def tot_deg_le_lem_72 (k : Type) {L σ : Type} [Field k] [Field L] [Algebra k L] (w : Option σ → L) : ℕ := (minpoly (adjoin k (range (w ∘ some))) (w none)).natDegree
def IsMvpolyPolyIdealExistsPred138 : Prop := IsArtinGaloisIffPred72 fun k _ _ _ _ N δ ξ => ∀ c ≥ δ, ∀ (σ : Type) [Fintype σ] (a : Option σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k), let w := fun o => aeval ξ (a o) / aeval ξ b
  (∀ o, (a o).totalDegree ≤ c) → b.totalDegree ≤ c → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent k w →
    ∃ R, polyIdealPrimeDef k w = Ideal.span {R} ∧ R.degreeOf none = tot_deg_le_lem_72 k w ∧ R.totalDegree ≤ (N + 1) * (c + 2) ^ N
def IsMvpolyPolyTotDegExistsPred46 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → IsArtinGaloisIffPred72 fun k L _ _ _ N δ ξ => ∀ (W : Type) [Field W] [Algebra k W], GeneralType k W → Nonempty (W →ₐ[k] L) → ∃ d ≤ N, ∃ w : Option (Fin d) → W,
  IsTranscendenceBasis k (w ∘ some) ∧ adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Option (Fin d) → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
    (∀ o, (a o).totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16)) ∧ b.totalDegree ≤ (δ + 2) ^ 2 ^ (N + 16) ∧ aeval ξ b ≠ 0 ∧ ∀ o, j (w o) = aeval ξ (a o) / aeval ξ b
def IsMvpolyPolyCoeffNeZeroPred {k L ρ σ : Type} [Field k] [Field L] [Algebra k L] [Fintype ρ] (β : ρ → L) (c : Option σ → ρ → k) (o : σ) : L := (∑ l, c (some o) l • β l) / ∑ l, c none l • β l
def IsPolynomialRingsEqPred236 : Prop := IsMatrixLinearEqPred334 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → ArtinGaloisNs k K → WittSubspaceNs64 F j → ∀ (π ρ σ : Type) [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → K) (i : Option (Option σ) → ρ → π) (p : π → k) (η : π → F),
  let w := IsMvpolyPolyCoeffNeZeroPred β fun o l => p (i o l); let w' : Option σ → L := IsMvpolyPolyCoeffNeZeroPred (j ∘ β) fun o l => η (i o l); adjoin k (range η) = ⊤ → polyIdealPrimeDef k η ≤ polyIdealPrimeDef k p → ∑ l, p (i none l) • β l ≠ 0 → AlgebraicIndependent k (w ∘ some) → ¬ AlgebraicIndependent F w' → tot_deg_le_lem_72 F w' ≤ tot_deg_le_lem_72 k w →
    GeneralType k (adjoin k (range w)) → GeneralType F (adjoin F (range w'))
def IsMvpolyPolyEqPred56 : Prop := ArtinGaloisStruct382 fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => IsMvpolyPolyCoeffNeZeroPred β fun o l => p (i o l); ArtinGaloisNs k L → DynamicalSetting.Irred univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) →
    ((fun p => adjoin k (range (w p))) '' {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ tot_deg_le_lem_72 k (w p) ∧
      GeneralType k (adjoin k (range (w p)))}).Subsingleton
def IsMatrixLinearEqPred1230 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → IsArtinGaloisIffPred72 fun k L _ _ _ N δ _ => {W : IntermediateField k L | GeneralType k W}.encard ≤ (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24) : ℕ)
def TM : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → UniformBounds.PolynomialRingsNs4 → IsMatrixLinearEqPred1230 → PolynomialRingsNs2042.CoreArithmeticNs3692
def IsPrimeLePred116 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → PolynomialRingsNs2042.CoreArithmeticNs3692 → PolynomialRingsNs2042.FinrankSubmoduleMatrixStruct2
end UniformPoints2.S
