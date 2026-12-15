import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284
import Proofs.MatrixLinear.MatrixLinearNs320MatrixLinearNs2472

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial Module Height AmpleCotangent.MatrixLinearNs326

open Classical in
def sumDef_378 {F τ : Type} [Field F] {Λ : Set τ} (s : WittSubspaceNs30 F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (b : τ) (a : Fin s.N) : MvPolynomial (Fin q) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j) (s.σ (a, b))

def AbelianHeightsStruct100 : Prop :=
  ∀ (F τ : Type) [Field F] (Λ : Set τ) (s : WittSubspaceNs30 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N), (sumDef_378 s z y b a).IsHomogeneous s.m

def IsMvpolyPolyMatrixEqPred12 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : WittSubspaceNs30 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (G : Matrix (Fin q) (Fin q) F) (c : Fin q → F)
    (b : τ), s.MvpolyPolyStruct386 ρ z → (∀ j, ConvexMeasureConeNs6 ρ z (y j)) →
    (∀ a, sumDef_378 s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (sumDef_378 s z y b a)) ∧
      ∀ p, primeDef_102 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (primeDef_102 z y p)

def PolynomialRingsNs604 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : WittSubspaceNs30 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), s.MvpolyPolyStruct386 ρ z → (∀ j, ConvexMeasureConeNs6 ρ z (y j)) →
    ∀ b b' a, C (z b') ^ (s.W + s.k) * sumDef_378 s z y b a = C (z b) ^ (s.W + s.k) * sumDef_378 s z y b' a

def PolynomialRingsNs2046 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : WittSubspaceNs30 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ), s.MvpolyPolyStruct386 ρ z →
    (∀ j, ConvexMeasureConeNs6 ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b ≠ 0 →
    ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (sumDef_378 s z y b a) = 0) → t = 0

open Classical in
def PolynomialRingsNs1162 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (n : ℕ) (τ : Type) [Fintype τ] (Λ : Set τ) (s : WittSubspaceNs30 F Λ)
    (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b b' : τ) (a : Fin s.N), Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n →
    (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → (∀ j l, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) →
    mvpolyPolySuppDef_64 v (sumDef_378 s z y b' a) ≤
        (2 * n + 1) ^ (2 * n) * q ^ s.m * (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W ∧
      (IsNonarchimedean v → suppCoeffMvpolyDef v (sumDef_378 s z y b' a) ≤
        (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W)

open Classical in
def AbelianHeightsNs436 : Prop :=
  ∀ (F τ : Type) [Field F] [NumberField F] [Fintype τ] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F),
    logHeight z ≤ logHeightDef_8 Λ z y

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
