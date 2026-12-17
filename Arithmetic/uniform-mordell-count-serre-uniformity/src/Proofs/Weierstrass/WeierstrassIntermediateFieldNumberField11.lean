module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs2389

open aux_sym_4157 Real Module Matrix Complex
open scoped Classical

def AuxNs6815 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 * ((z - ω) ^ 4)⁻¹) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def complexFinsetSumDef_7 : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') →
      ∑' ω : Λ'.lattice, ((z - ω) ^ 4)⁻¹ =
        ∑ k ∈ Finset.range p, ∑' ω : Λ.lattice, ((z - k * t - ω) ^ 4)⁻¹

def weierstrassComplexFinsetDef : Prop :=
  ∀ (Λ Λ' : PeriodPair) (p : ℕ) (t z : ℂ), (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * t ∈ Λ.lattice) →
    (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * t ∈ Λ.lattice → k = k') → z ∉ Λ'.lattice →
      6 * Λ'.weierstrassP z ^ 2 - Λ'.g₂ / 2 =
        ∑ k ∈ Finset.range p, (6 * Λ.weierstrassP (z - k * t) ^ 2 - Λ.g₂ / 2)

def auxDef_1817 : Prop := AuxNs6815 → complexFinsetSumDef_7 → weierstrassComplexFinsetDef

def AuxNs5985 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) (h_step_20693 ν₁ α β : ℤ), p.Prime → h_step_20693 * β - ν₁ * α = 1 →
    ∃ Λ' : PeriodPair, Λ'.ω₁ = (h_step_20693 * Λ.ω₁ + ν₁ * Λ.ω₂) / p ∧ Λ'.ω₂ = α * Λ.ω₁ + β * Λ.ω₂ ∧
      (∀ w, w ∈ Λ'.lattice ↔ ∃ k < p, w - k * Λ'.ω₁ ∈ Λ.lattice) ∧
      (∀ k < p, ∀ k' < p, ((k : ℂ) - k') * Λ'.ω₁ ∈ Λ.lattice → k = k') ∧
      |(Λ'.ω₂ / Λ'.ω₁).im| * ‖(h_step_20693 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 = p * |(Λ.ω₂ / Λ.ω₁).im|

def AuxNs5335 : Prop :=
  ∀ (Λ : PeriodPair) (l : ℝ) (M : ℕ) (h_step_20693 ν₁ : ℤ), AuxStruct253 Λ → 2 ≤ l → ‖Λ.ω₂ / Λ.ω₁‖ ≤ l →
    h_step_20693.natAbs ≤ M → ν₁.natAbs ≤ M → (h_step_20693 ≠ 0 ∨ ν₁ ≠ 0) →
      1 ≤ ‖(h_step_20693 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ∧
      ‖(h_step_20693 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2 ≤ 5 * l * M ^ 2 * |(Λ.ω₂ / Λ.ω₁).im|

def AuxNs4609 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ℤ), (fun i => (ν i : ZMod p)) ≠ 0 →
    ∃ h_step_20693 ν₁ α β : ℤ, h_step_20693 * β - ν₁ * α = 1 ∧
      max h_step_20693.natAbs ν₁.natAbs ≤ max (ν 0).natAbs (ν 1).natAbs ∧ ![(h_step_20693 : ZMod p), ν₁] ≠ 0 ∧
      matrixZmodDef_41 ![(h_step_20693 : ZMod p), ν₁] = matrixZmodDef_41 (fun i => (ν i : ZMod p))

def AuxNs2629 : Prop :=
  ∀ (Λ : PeriodPair) (p : ℕ) [Fact p.Prime] (h_step_20693 ν₁ α β : ℤ) (f : ℂ → ℂ),
    (∀ z, ∀ ω ∈ Λ.lattice, f (z + ω) = f z) →
      ∑ k ∈ Finset.range p, f ((α * Λ.ω₁ + β * Λ.ω₂) / 2 - k * ((h_step_20693 * Λ.ω₁ + ν₁ * Λ.ω₂) / p)) =
        ∑ t : ZMod p, f (aux_sym_8280 Λ ![(α : ZMod 2), β] (t • ![(h_step_20693 : ZMod p), ν₁]))

def AuxNs1606 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2), ν ≠ 0 → weierstrassGaloisIntermediateFieldDef_12 L j Λ (matrixZmodDef_41 ν) →
      ∃ γ : L, ((γ : aux_sym_335) : ℂ) =
        ∑ t : ZMod p, (6 * Λ.weierstrassP (aux_sym_8280 Λ h (t • ν)) ^ 2 - Λ.g₂ / 2)

def weierstrassIntermediateFieldNumberFieldDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ aux_sym_335) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ZMod p) (h : Fin 2 → ZMod 2) (γ : L), 3 ≤ p → AuxStruct253 Λ →
    weierstrassGaloisIntermediateFieldDef_12 L j Λ (matrixZmodDef_41 ν) →
    ((γ : aux_sym_335) : ℂ) =
      ∑ t : ZMod p, (6 * Λ.weierstrassP (aux_sym_8280 Λ h (t • ν)) ^ 2 - Λ.g₂ / 2) → γ ≠ 0 →
      -(finrank ℚ L * Real.log (7 * p) + aux_sym_226 (finrank ℚ L) (ht j) p / 5) ≤
        Real.log ‖((γ : aux_sym_335) : ℂ)‖

def AuxNs6357 : Prop := weierstrassIntermediateFieldNumberFieldDef_3 → weierstrassIntermediateFieldNumberFieldDef_5

def numberFieldDef_232 : Prop := ∀ (L : IntermediateField ℚ aux_sym_335) [NumberField L] (j : L), 0 ≤ ht j

def AuxNs5720 : Prop :=
  ∀ (p d : ℕ) (h : ℝ), p.Prime → 0 ≤ h → aux_sym_226 d h p ^ 30 < p → 3 ≤ p ∧ 2 ≤ aux_sym_226 d h p

def expLogDef_11 : Prop :=
  ∀ (p d M : ℕ) (h G W W' I N Y : ℝ), 0 ≤ h → aux_sym_226 d h p ^ 30 < p → M ^ 4 ≤ p → 0 < G → 0 < W →
    0 ≤ I → 1 ≤ N → Y * N = p * I → N ≤ 5 * aux_sym_226 d h p * (M : ℝ) ^ 2 * I →
    -(d * Real.log (7 * p) + aux_sym_226 d h p / 5) ≤ Real.log G → W⁻¹ ≤ Real.exp (aux_sym_226 d h p / 100) →
    W ≤ p * W' → (1 ≤ Y → G ≤ 10 ^ 4 / W' ^ 4 * Real.exp (-π * Y)) → False

end AuxNs3019.AuxNs6114.AuxNs2389
