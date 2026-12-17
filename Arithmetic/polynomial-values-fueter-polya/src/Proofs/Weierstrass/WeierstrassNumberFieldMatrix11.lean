module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField3

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 NumberField Real Module
open scoped MatrixGroups Classical

def weierstrassMatrixZmodDef_3 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, weierstrassZmodDef_3 W p e ∧ ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v,
    aux_sym_5431 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def auxDef_4101 (c γ d A D : ℕ) : ℕ :=
  auxDef_12270 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
    c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ

def weierstrassNumberFieldFinrankDef_56 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrassRingHomComplexDef_3 W →
    p.Prime → B (finrank ℚ F) (discr F).natAbs < p → ¬ (p : ℤ) ∣ discr F → weierstrassMatrixZmodDef_3 W p

def weierstrassPrimeDef_52 (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 → weierstrassRingHomComplexDef_3 W → p.Prime → B < p → weierstrassMatrixZmodDef_3 W p

def weierstrassNumberFieldPrimeDef_18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    ¬ (p : ℤ) ∣ discr F → weierstrassMatrixZmodDef_4 W p → weierstrassMatrixZmodDef_3 W p

def AuxNs746 : Prop := weierstrassNumberFieldMatrixDef_14 → AuxNs3409 → AuxNs6167 → auxDef_10491 → weierstrassNumberFieldPrimeDef_18

def auxDef_6943 : Prop :=
  weierstrassNumberFieldFinrankDef_69 → weierstrassNumberFieldPrimeDef_18 → ∀ (c γ : ℕ) (A : ℕ → ℕ), weierstrassNumberFieldFinrankDef_17 c γ →
    (∀ d, aux_sym_6738 d (1 / 100) (A d)) → weierstrassNumberFieldFinrankDef_56 (fun d D => auxDef_4101 c γ d (A d) D) ∧
      weierstrassPrimeDef_52 (auxDef_4101 c γ 1 (A 1) 1)

def weierstrassNumberFieldDef_9 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    ¬ IsIntegral ℤ (aux_sym_4971 W) → weierstrassRingHomComplexDef_3 W) ∧ ¬ weierstrassRingHomComplexDef_3 (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ)

end AuxNs3019
