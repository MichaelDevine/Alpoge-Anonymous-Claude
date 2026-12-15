import Proofs.AbelianHeights.MatrixLinearNs320Sum378

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial Module Height AmpleCotangent.MatrixLinearNs326

def MvpolyPolyStruct152 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (v : AbsoluteValue F ℝ) (n : ℕ) (Λ : Set τ)
    (ρ : ι → MvPolynomial τ F) (s : WittSubspaceNs30 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b₀ : τ) (a N₀ : ℕ)
    (IsCoreArithmeticExistsPred526 : PolynomialRingsNs1082 q (N₀ + a * s.m) → (Fin a → Fin s.N) × (Fin N₀ → τ × τ)), 0 < q → Fintype.card τ ≤ n →
    s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.MvpolyPolyStruct386 ρ z → (∀ j, ConvexMeasureConeNs6 ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b₀ ≠ 0 →
    let Δ := (IsMatrixCoeffMatrixLePred fun k => mvpolyPolyMvpolyDef_72 (sumDef_378 s z y b₀) (primeDef_102 z y) (IsCoreArithmeticExistsPred526 k).1 (IsCoreArithmeticExistsPred526 k).2).det
    let R := Fintype.card (PolynomialRingsNs1082 q (N₀ + a * s.m))
    let N := N₀ + a * s.m
    let S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
    let M := ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (abelianHeightsDef_496 Λ z (Fin.cons z y) p.1 p.2)
    let Z := ⨆ l, v (z l)
    v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) *
          v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R) ∧
      (IsNonarchimedean v → v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R))

def IsMvpolyPolyLinIndepExistsPred4 : Prop :=
  ∀ (F ι τ : Type) [Field F] [NumberField F] [Fintype τ] (n : ℕ) (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : WittSubspaceNs30 F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), 0 < q → Fintype.card τ ≤ n → s.m ≤ n →
    s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.MvpolyPolyStruct386 ρ z → (∀ j, ConvexMeasureConeNs6 ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    ∃ N₀ : ℕ, ∀ a : ℕ, 0 < a →
      ((q + 1 : ℝ) + q * ((a * s.k : ℝ) - 2 * N₀) / (N₀ + a * s.m)) * logHeight z ≤ logHeightDef_8 Λ z y +
        q * a / (N₀ + a * s.m) * (coeffHeight s.σ + finrank ℚ F * Real.log ((2 * n + 1) ^ (2 * n) * q ^ s.m)) +
        q * N₀ / (N₀ + a * s.m) * (finrank ℚ F * Real.log (2 * q))

def IsAbelianHeightsEqPred880 : Prop :=
  PolynomialRingsNs2112 → AbelianHeightsStruct100 → PolynomialRingsNs2046 → MatrixLinearNs2472 → MvpolyPolyIdealStruct118 → MvpolyPolySubmoduleStruct6 → MvpolyPolyStruct152 →
    CombinatoricsGraphNs824 → IsMvpolyPolyLinIndepExistsPred4

def MatrixLinearNs762 : Prop := AbelianHeightsNs436 → IsMvpolyPolyLinIndepExistsPred4 → WittSubspaceNs58 → PolynomialRingsNs2136 → AbelianHeightsStateNs.MatrixLinearNs320

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
