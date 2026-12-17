module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix11

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Real Module
open scoped Classical

def weierstrassGaloisIntermediateFieldDef_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (K : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 20 ≤ p → FiniteDimensional F K →
    (∀ σ ∈ K.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 →
      aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) → p ≤ 12 * finrank F K * finrank ℚ F

def auxDef_14161 : Prop :=
  weierstrassMultisetDef_2 → weierstrassDef_73 → weierstrassNumberFieldZmodDef → weierstrassNumberFieldMatrixDef_14 → AuxNs3409 → AuxNs6167 →
    auxDef_10491 → weierstrassGaloisIntermediateFieldDef_9

def weierstrassNumberFieldFinrankDef_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    auxDef_5059 ≤ p → 720 * finrank ℚ F < p → ¬ weierstrassMatrixZmodDef_4 W p →
      ht (aux_sym_4971 W) ≤ log p ^ 21 ∨ finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤ 47 / 48 * ht (aux_sym_4971 W) + log p ^ 4

def weierstrassNumberFieldPrimeDef_13 : Prop :=
  weierstrassNumberFieldZmodDef → matrixSubgroupZmodDef_6 → matrixDetTraceDef_8 → sumDef_17 → weierstrassGaloisNumberFieldDef_2 → AuxNs599 →
    weierstrassNumberFieldFinrankDef_28 → weierstrassGaloisIntermediateFieldDef_9 → weierstrassNumberFieldFinrankDef_31 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p → finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + 80) →
      weierstrassNumberFieldFinrankDef_19

def auxDef_4679 : Prop :=
  weierstrassNumberFieldFinrankDef_19 → weierstrassNumberFieldPrimeDef_18 → ∀ (c γ : ℕ) (A : ℕ → ℕ), 360 ≤ c → 1 ≤ γ →
    weierstrassNumberFieldFinrankDef_17 c γ → (∀ d, aux_sym_6738 d (1 / 100) (A d)) →
      weierstrassNumberFieldFinrankDef_56 (fun d D => auxDef_4101 c γ d (A d) D) ∧
        weierstrassPrimeDef_52 (auxDef_4101 c γ 1 (A 1) 1)

end AuxNs3019
