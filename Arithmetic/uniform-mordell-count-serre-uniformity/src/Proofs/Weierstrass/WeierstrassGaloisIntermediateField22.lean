module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 aux_sym_4157 IsDedekindDomain NumberField Real Matrix
open scoped MatrixGroups Classical

def weierstrassGaloisIntermediateFieldDef_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    3 ≤ p → ∃ L : IntermediateField F (AlgebraicClosure F), FiniteDimensional F L ∧ IsGalois F L ∧
      ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        σ ∈ L.fixingSubgroup ↔ ∀ T : AuxNs3019.auxDef_4766 W, p • T = 0 → aux_sym_5431 W σ T = T

def AuxNs657 : Prop := weierstrassNumberFieldZmodDef → weierstrassGaloisIntermediateFieldDef_11

def matrixZmodPrimeDef_21 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), AuxNs6298 J →
    (g * J = J * g ∨ g * J = -(J * g)) → g ^ p = 1 → g = 1

def matrixDetZmodDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 3 = 1 → ∀ J g : Matrix (Fin 2) (Fin 2) (ZMod p), AuxNs6298 J →
    g.det = 1 → (g * J = J * g ∨ g * J = -(J * g)) → g ^ 3 = 1 → g = 1

def weierstrassNumberFieldPrimeDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → weierstrassDef_14 W p → ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 →
      aux_sym_7900 w (aux_sym_4971 W) < 0 → (p : ℤ) ∣ aux_sym_7900 w (aux_sym_4971 W)

def AuxNs3269 : Prop :=
  weierstrassNumberFieldPrimeDef_20 → weierstrassNumberFieldZmodDef → weierstrassGaloisIntermediateFieldDef_11 → matrixZmodPrimeDef_21 → weierstrassNumberFieldPrimeDef

def numberFieldPrimeLogDef_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F) (p : ℕ), p.Prime →
    (∀ w : HeightOneSpectrum (𝓞 F), w.valuation F (p : F) = 1 → aux_sym_7900 w x < 0 → (p : ℤ) ∣ aux_sym_7900 w x) →
      finrankIdealLogDef_4 x ≤ 1 / p * ht x + log p

def weierstrassNumberFieldAlgHomDef_2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    (∀ (T : AuxNs3019.auxDef_4766 W) (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), p • T = 0 →
      aux_sym_5431 W σ T = T) → ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (6 * p : L) = 1 →
        0 ≤ aux_sym_7900 w (aux_sym_4971 W) → (12 : ℤ) ∣ aux_sym_7900 w W.Δ

def weierstrassNumberFieldPrimeDef_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    20 ≤ p → weierstrassDef_14 W p → p % 3 = 1 → ∀ w : HeightOneSpectrum (𝓞 F),
      w.valuation F (6 * p : F) = 1 → 0 ≤ aux_sym_7900 w (aux_sym_4971 W) → 3 ∣ aux_sym_7900 w W.Δ

def auxDef_5398 : Prop :=
  weierstrassNumberFieldAlgHomDef_2 → weierstrassGaloisIntermediateFieldDef_11 → matrixDetZmodDef_3 → weierstrassNumberFieldMatrixDef_14 → AuxNs3409 →
    AuxNs6167 → auxDef_10491 → weierstrassNumberFieldPrimeDef_9

end aux_sym_5167.AuxNs105.aux_sym_66
