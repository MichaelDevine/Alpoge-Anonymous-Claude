import Proofs.PolynomialRings.GTRegular2

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open MvPolynomial IntermediateField DynamicalSetting GT

def PolynomialRingsNs2322 (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R], Prop) : Prop :=
  ∀ (k Ω R : Type) [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R], p k Ω R
def CoreArithmeticNs184 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ a : R, IsAlgebraic Ω a → a ∈ (⊥ : IntermediateField Ω R)
def MatrixLinearDefsNs2 {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) : Prop :=
  ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R

def IsArtinGaloisExistsPred374 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => CoreArithmeticNs184 Ω R → GeneralType Ω R →
  ∃ n₀, ∀ n ≥ n₀, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), MatrixLinearDefsNs2 ι →
    ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def IsArtinGaloisEqPred1032 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => GeneralType k Ω → GeneralType Ω R → GeneralType k R
def IsSurjExistsPred : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => (⊤ : IntermediateField k R).FG → Algebra.trdeg k Ω = 1 →
  ∀ (O : ValuationSubring R) (S : Type) [Field S] [Algebra k S] (φ : O →+* S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) → (∃ t : Ω, algebraMap Ω R t ∉ O) →
    Algebra.trdeg k S = Algebra.trdeg Ω R → GeneralType k S → GeneralType Ω R

section
variable {N : ℕ}
def CutOutInWeight (δ : ℕ) (X : Set (Fin N → ArtinGaloisStruct462)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) ArtinGaloisStruct462), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def Dominates (δ : ℕ) (X : Set (Fin N → ArtinGaloisStruct462)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra ArtinGaloisStruct462 L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) ArtinGaloisStruct462) (b : MvPolynomial (Fin N) ArtinGaloisStruct462)
    (W : IntermediateField ArtinGaloisStruct462 L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin ArtinGaloisStruct462 (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType ArtinGaloisStruct462 W
def points_2 (K : IntermediateField ℚ ArtinGaloisStruct462) (X : Set (Fin N → ArtinGaloisStruct462)) : Set (Fin N → ArtinGaloisStruct462) := {x ∈ X | ∀ i, x i ∈ K}
end
def Uniformly (p : ∀ {N : ℕ}, ℕ → ℕ → IntermediateField ℚ ArtinGaloisStruct462 → Set (Fin N → ArtinGaloisStruct462) → Prop) : Prop :=
  ∀ N δ d : ℕ, ∃ B, ∀ K : IntermediateField ℚ ArtinGaloisStruct462, Module.rank ℚ K ≤ d → ∀ X : Set (Fin N → ArtinGaloisStruct462), CutOutInWeight δ X → p δ B K X

def Uniform2 : Prop := Uniformly fun δ B K X => Dominates δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points_2 K X, eval x P = 0
def CombinatoricsGraphNs30 : Prop := ∀ μ : ℕ → ℕ, Uniformly fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points_2 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, Irred X Z ∧ ∃ e ≤ B, CutOutInWeight e Z ∧ ¬ Dominates (μ e) Z
def Count2 : Prop := Uniformly fun {N} _ B K X => (∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType ArtinGaloisStruct462 (adjoin ArtinGaloisStruct462 (Set.range ξ))) → (points_2 K X).encard ≤ B
def ArtinGaloisHelpersNs6 : Prop := ∀ δ d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (q : Polynomial K), Module.finrank ℚ K ≤ d →
  Squarefree q → q.natDegree ∈ Set.Icc 5 δ → {p : K × K | p.2 ^ 2 = q.eval p.1}.encard ≤ B

def MeasurableExpAbsStruct : Prop := IsArtinGaloisExistsPred374 ∧ IsArtinGaloisEqPred1032 ∧ IsSurjExistsPred
def Quantitative : Prop := MeasurableExpAbsStruct ∧ Uniform2 ∧ CombinatoricsGraphNs30 ∧ Count2 ∧ ArtinGaloisHelpersNs6

end UniformBounds
