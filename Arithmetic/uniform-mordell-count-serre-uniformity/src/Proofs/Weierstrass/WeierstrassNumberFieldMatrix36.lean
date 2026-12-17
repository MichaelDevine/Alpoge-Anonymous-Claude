module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix27

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def weierstrassAlgHomSubgroupDef {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (P : Subgroup SL(2, ZMod p) → Prop) : Prop :=
  ∀ e : (Fin 2 → ZMod p) →+ auxDef_4766 W, weierstrassZmodDef_3 W p e → ∃ H, P H ∧
    ∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, aux_sym_5431 W σ (e a) = e (a ᵥ* g.1)) → g ∈ H

def weierstrassNumberFieldMatrixDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (P : Subgroup SL(2, ZMod p) → Prop), W.Δ ≠ 0 → 2 ^ 2 ^ 20 ≤ p → auxDef_9115 p n s k →
    complexExpSumDef_7 n κ → matrixZmodComplexDef_7 ρ → weierstrassAlgHomSubgroupDef W p P →
    (∀ H (M : GL (Fin 2) (ZMod p)), P H → ∃ H', P H' ∧
      ∀ g : SL(2, ZMod p), g ∈ H' ↔ ∃ h ∈ H, g.1 = M.1 * h.1 * M⁻¹.1) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ) (w : HeightOneSpectrum (𝓞 F)),
      φ (aux_sym_4971 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 →
        1 < w.valuation F (aux_sym_4971 W) → w.valuation F (p : F) = 1 →
          matrixSubgroupZmodDef_5 ρ H (aux_sym_5297 κ τ) ≠ 0) →
    (∀ H, P H → ∀ (φ : F →+* ℂ) (τ : ℍ),
      φ (aux_sym_4971 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 → τ ∈ ModularGroup.fd →
        log p ^ 20 ≤ τ.im → matrixSubgroupZmodDef_5 ρ H (aux_sym_5297 κ τ) ≠ 0) →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) < 1 →
      -(p ^ 2 - 1) * aux_sym_7900 w (aux_sym_4971 W) ≤ 12 * aux_sym_7900 w (p : F)) →
      ht (aux_sym_4971 W) ≤ log p ^ 21 ∨ weierstrassNumberFieldRingHomDef_6 W p k

def auxDef_4873 : Prop :=
  matrixZmodPrimeDef_13 → auxDef_1951 → submoduleRingHomComplexDef → auxDef_10491 → weierstrassNumberFieldMatrixDef_14 → weierstrassNumberFieldMatrixDef_4

def auxDef_12681 : Prop :=
  AuxNs3409 → AuxNs6167 → matrixZmodPrimeDef_13 → weierstrassNumberFieldMatrixDef_4 → numberFieldMatrixRingHomDef_6 → weierstrassNumberFieldFinrankDef_8 → matrixSubgroupZmodDef_2 →
    weierstrassNumberFieldFinrankDef_22

end AuxNs3019
