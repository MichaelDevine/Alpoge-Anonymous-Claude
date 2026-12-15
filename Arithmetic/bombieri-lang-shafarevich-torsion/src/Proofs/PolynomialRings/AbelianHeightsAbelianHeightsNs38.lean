module
public import Proofs.WittSubspace.AbelianHeightsMatrixCoeff8

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

def WittSubspaceNs72.AbelianHeightsNs38 {ι : Type} [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ (∀ i, (V.eqn i).totalDegree ≤ s ∧ ∀ a, |(V.eqn i).coeff a| ≤ s) ∧
    V.Δ.totalDegree ≤ s ∧ ∀ a, |V.Δ.coeff a| ≤ s

def IsMvpolyPolyPropPred88 {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ Fintype.card κ ≤ s ∧ ∀ j, (ρ j).totalDegree ≤ s ∧ ∀ a, |(ρ j).coeff a| ≤ s

def MvpolyPolyPrimeStruct58 (T C p₀ : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (s : ℕ), V.IsCardExistsPred124 →
    V.AbelianHeightsNs38 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s < p →
    ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C s) ∧
        map (Int.castRingHom K) V.Δ ^ T s * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def IsComputableExistsPred158 : Prop :=
  ∃ T C p₀ : ℕ → ℕ, Computable T ∧ Computable C ∧ Computable p₀ ∧
    MvpolyPolyPrimeStruct58 T C p₀

def MvpolyPolyIdealStruct182 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    IsMvpolyPolyPropPred88 ρ s →
    ∃ (V : Fin (m s) → WittSubspaceNs72 ι), (∀ t, (V t).IsCardExistsPred124 ∧ (V t).AbelianHeightsNs38 (s' s)) ∧
      (∀ t j, (V t).Δ * ρ j ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval x ((V t).eqn i) = 0) ∧ aeval x (V t).Δ ≠ 0

def IsComputableExistsPred10 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ MvpolyPolyIdealStruct182 m s'

def PrimeStruct78 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : WittSubspaceNs72 ι) (s k : ℕ), V.IsCardExistsPred124 →
    V.AbelianHeightsNs38 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2), A ∈ IsSubmoduleAbsLePred p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (MatrixLinearNs370.AlgClosureLoc6 p) S] (x : ArtinGaloisNs1088 p ι S), V.IsWittSubspacePropPred52 x →
        ev (MatrixLinearNs370.AlgClosureLoc6 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ IsSubmoduleAbsLePred p _ _ 1 (k₁ s k)) ∧
        V.primeDef_178 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.primePrimeDef p i).coeff j

def IsComputableExistsPred212 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    PrimeStruct78 T k₁ p₀

def IsPolynomialRingsEqPred298 : Prop := IsComputableExistsPred158 → IsComputableExistsPred212

end Arithmetic2.AbelianHeights
