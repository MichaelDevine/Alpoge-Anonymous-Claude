module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

variable {p : ℕ} [Fact p.Prime]

def subgroupZmodFinsetDef_2 (H : Subgroup SL(2, ZMod p)) : Prop :=
  (-1 : SL(2, ZMod p)) ∈ H ∧ Nat.card H ≤ 120 ∧
    ∀ g ∈ H, ∃ n ∈ Finset.Icc 1 5, g ^ n = 1 ∨ g ^ n = -1

noncomputable def matrixSubgroupZmodDef_5 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ Finset.univ.filter (· ∈ H), aux_sym_9481 ρ g φ

def weierstrassSubgroupZmodDef {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (G : Subgroup (GL (Fin 2) (ZMod p))),
    weierstrassZmodDef_3 W p e ∧ (∀ σ, ∃ g ∈ G, ∀ v, aux_sym_5431 W σ (e v) = e (g.1 *ᵥ v)) ∧
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
    ∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))

def subgroupZmodPrimeDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ψ : AddChar (ZMod p) K)
    (H : Subgroup SL(2, ZMod p))
    (s : Finset SL(2, ZMod p)) (V Z : Finset (Fin 3 → ZMod p)) (ν : ZMod p)
    (c : SL(2, ZMod p) → (Fin 3 → ZMod p) → K), ψ ≠ 1 → auxDef_12270 ≤ p → subgroupZmodFinsetDef_2 H →
    (∀ g ∈ s, g ∈ H) → s.Nonempty → (∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) →
    V.Nonempty → V.card ≤ 36 → ν ≠ 0 → (∀ v ∈ V, v ⬝ᵥ v = ν) → Z.card ≤ 5000 →
    (∀ g ∈ s, ∀ v ∈ V, c g v ≠ 0) → ∃ x ∉ Z,
      ∑ g ∈ s, ∑ v ∈ V, c g v * ψ ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v)) / g 1 0) ≠ 0

def auxDef_7167 : Prop := AuxNs666 → subgroupZmodPrimeDef_4

def numberFieldMatrixRingHomDef_6 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (j : F)
    (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)), auxDef_12270 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → subgroupZmodFinsetDef_2 H →
    φ j * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → 1 < w.valuation F j →
    w.valuation F (p : F) = 1 → matrixSubgroupZmodDef_5 ρ H (aux_sym_5297 κ τ) ≠ 0

def auxDef_4332 : Prop :=
  subgroupZmodPrimeDef_4 → matrixZmodPrimeDef_13 → auxDef_1951 → numberFieldMatrixRingHomDef_6

def weierstrassNumberFieldFinrankDef_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)), W.Δ ≠ 0 → 20 ≤ p → 120 * finrank ℚ F + 1 < p →
    weierstrassSubgroupZmodDef W p → w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * aux_sym_7900 w (aux_sym_4971 W) ≤ 12 * aux_sym_7900 w (p : F)

def auxDef_2080 : Prop :=
  weierstrassMultisetDef_2 → weierstrassDef_73 → weierstrassNumberFieldZmodDef → weierstrassNumberFieldMatrixDef_14 → AuxNs3409 → AuxNs6167 →
    auxDef_10491 → weierstrassNumberFieldFinrankDef_8

def matrixSubgroupZmodDef_2 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (H : Subgroup SL(2, ZMod p)) (τ : ℍ), auxDef_12270 ≤ p →
    n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 → complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → ρ (-1) * ρ (-1) = 1 →
    aux_sym_9481 ρ (-1) (aux_sym_5297 κ τ) = aux_sym_5297 κ τ → subgroupZmodFinsetDef_2 H →
    τ ∈ ModularGroup.fd → log p ^ 20 ≤ τ.im → matrixSubgroupZmodDef_5 ρ H (aux_sym_5297 κ τ) ≠ 0

def auxDef_4499 : Prop := zmodPrimeNormDef_2 → matrixSubgroupZmodDef_2

def auxDef_13750 : Prop :=
  AuxNs3409 → AuxNs6167 → matrixZmodPrimeDef_13 → auxDef_1951 → submoduleRingHomComplexDef → auxDef_10491 →
    weierstrassNumberFieldMatrixDef_14 → numberFieldMatrixRingHomDef_6 → weierstrassNumberFieldFinrankDef_8 → matrixSubgroupZmodDef_2 →
      weierstrassNumberFieldFinrankDef_22

end AuxNs3019
