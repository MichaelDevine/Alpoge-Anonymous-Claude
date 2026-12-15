module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362

open AbcStatement Real Module Matrix Complex
open scoped Classical

def AbelianHeightsNs574 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 * ((z - ω) ^ 4)⁻¹) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def IsSumIffPred20 : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') →
      ∑' ω : Λ'.lattice, ((z - ω) ^ 4)⁻¹ =
        ∑ k ∈ Finset.range p, ∑' ω : Λ.lattice, ((z - k * t - ω) ^ 4)⁻¹

def IsSumIffPred24 : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') → z ∉ Λ'.lattice →
      6 * Λ'.weierstrassP z ^ 2 - Λ'.g₂ / 2 =
        ∑ k ∈ Finset.range p, (6 * Λ.weierstrassP (z - k * t) ^ 2 - Λ.g₂ / 2)

def IsArtinGaloisEqPred252 : Prop := AbelianHeightsNs574 → IsSumIffPred20 → IsSumIffPred24

def MatrixLinearNs2542 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) (h_step_hyp_23374 ν₁ α β : ℤ), p.Prime → h_step_hyp_23374 * β - ν₁ * α = 1 →
    ∃ Λ' : PeriodPair, Λ'.ω₁ = (h_step_hyp_23374 * Λ.ω₁ + ν₁ * Λ.ω₂) / p ∧ Λ'.ω₂ = α * Λ.ω₁ + β * Λ.ω₂ ∧
      (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * Λ'.ω₁ ∈ Λ.lattice) ∧
      (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * Λ'.ω₁ ∈ Λ.lattice → k = k') ∧
      |(Λ'.ω₂ / Λ'.ω₁).im| * ‖(h_step_hyp_23374 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 = p * |(Λ.ω₂ / Λ.ω₁).im|

def CoreArithmeticNs3108 : Prop :=
  ∀ (Λ : PeriodPair) (l : ℝ) (M : ℕ) (h_step_hyp_23374 ν₁ : ℤ), ArtinGaloisNs2306 Λ → 2 ≤ l → ‖Λ.ω₂ / Λ.ω₁‖ ≤ l →
    h_step_hyp_23374.natAbs ≤ M → ν₁.natAbs ≤ M → (h_step_hyp_23374 ≠ 0 ∨ ν₁ ≠ 0) →
      1 ≤ ‖(h_step_hyp_23374 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ∧
      ‖(h_step_hyp_23374 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 ≤ 5 * l * M ^ 2 * |(Λ.ω₂ / Λ.ω₁).im|

def CoreArithmeticNs2692 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ℤ), (fun i => (ν i : ZMod p)) ≠ 0 →
    ∃ h_step_hyp_23374 ν₁ α β : ℤ, h_step_hyp_23374 * β - ν₁ * α = 1 ∧
      max h_step_hyp_23374.natAbs ν₁.natAbs ≤ max (ν 0).natAbs (ν 1).natAbs ∧ ![(h_step_hyp_23374 : ZMod p), ν₁] ≠ 0 ∧
      IsMatrixAbsZmodExistsPred2 ![(h_step_hyp_23374 : ZMod p), ν₁] = IsMatrixAbsZmodExistsPred2 (fun i => (ν i : ZMod p))

def CoreArithmeticNs1524 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) [Fact p.Prime] (h_step_hyp_23374 ν₁ α β : ℤ) (f : ℂ → ℂ),
    (∀ z, ∀ ω ∈ Λ.lattice, f (z + ω) = f z) →
      ∑ k ∈ Finset.range p, f ((α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((h_step_hyp_23374 * Λ.ω₁ + ν₁ * Λ.ω₂) / p)) =
        ∑ t : ZMod p, f (matrixZmodZmodDef_12 Λ ![(α : ZMod 2), β] (t • ![(h_step_hyp_23374 : ZMod p), ν₁]))

def ArtinGaloisNs656 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2), ν ≠ 0 → IsMatrixZmodPropPred4 L j Λ (IsMatrixAbsZmodExistsPred2 ν) →
      ∃ γ : L, ((γ : Algebraic2) : ℂ) =
        ∑ t : ZMod p, (6 * Λ.weierstrassP (matrixZmodZmodDef_12 Λ h (t • ν)) ^ 2 - Λ.g₂ / 2)

def IsFinrankLogPrimeNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2) (γ : L), 3 ≤ p → ArtinGaloisNs2306 Λ →
    IsMatrixZmodPropPred4 L j Λ (IsMatrixAbsZmodExistsPred2 ν) →
    ((γ : Algebraic2) : ℂ) =
      ∑ t : ZMod p, (6 * Λ.weierstrassP (matrixZmodZmodDef_12 Λ h (t • ν)) ^ 2 - Λ.g₂ / 2) → γ ≠ 0 →
      -(finrank ℚ L * Real.log (7 * p) + tensorLiouvilleDef_6 (finrank ℚ L) (ht j) p / 5) ≤
        Real.log ‖((γ : Algebraic2) : ℂ)‖

def AbelianHeightsNs532 : Prop := IsMvpolyPolyFinrankExistsPred42 → IsFinrankLogPrimeNeZeroPred

def ArtinGaloisStruct662 : Prop := ∀ (L : IntermediateField ℚ Algebraic2) [NumberField L] (j : L), 0 ≤ ht j

def CoreArithmeticNs3358 : Prop :=
  ∀ (p d : ℕ) (h : ℝ), p.Prime → 0 ≤ h → tensorLiouvilleDef_6 d h p ^ 30 < p → 3 ≤ p ∧ 2 ≤ tensorLiouvilleDef_6 d h p

def IsLogExpLePred6 : Prop :=
  ∀ (p d M : ℕ) (h G W W' I N Y : ℝ), 0 ≤ h → tensorLiouvilleDef_6 d h p ^ 30 < p → M ^ 4 ≤ p → 0 < G → 0 < W →
    0 ≤ I → 1 ≤ N → Y * N = p * I → N ≤ 5 * tensorLiouvilleDef_6 d h p * (M : ℝ) ^ 2 * I →
    -(d * Real.log (7 * p) + tensorLiouvilleDef_6 d h p / 5) ≤ Real.log G → W⁻¹ ≤ Real.exp (tensorLiouvilleDef_6 d h p / 100) →
    W ≤ p * W' → (1 ≤ Y → G ≤ 10 ^ 4 / W' ^ 4 * Real.exp (-π * Y)) → False

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs1362
