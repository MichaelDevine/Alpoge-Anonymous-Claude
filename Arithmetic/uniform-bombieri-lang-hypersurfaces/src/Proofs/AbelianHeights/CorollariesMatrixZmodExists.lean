module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module
open scoped MatrixGroups Classical

def IsMatrixZmodExistsPred2 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e, IsInjZmodEqZeroPred W p e ∧ ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v,
    schemesCurvesDef_452 W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def linearRecurrenceDef_70 (c γ d A D : ℕ) : ℕ :=
  abelianHeightsDef_732 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
    c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ

def DiscrFinrankPrimeStruct8 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W →
    p.Prime → B (finrank ℚ F) (discr F).natAbs < p → ¬ (p : ℤ) ∣ discr F → IsMatrixZmodExistsPred2 W p

def IsPrimeNeZeroPred32 (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W → p.Prime → B < p → IsMatrixZmodExistsPred2 W p

def DiscrPrimeStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → 20 ≤ p →
    ¬ (p : ℤ) ∣ discr F → IsMatrixZmodExistsPred4 W p → IsMatrixZmodExistsPred2 W p

def AbelianHeightsTorsionNs : Prop := MatrixPrimeZmodStruct16 → CoreArithmeticNs1998 → MatrixLinearNs2628 → IsNormExistsPred78 → DiscrPrimeStruct6

def IsAbelianHeightsEqPred588 : Prop :=
  IsDiscrFinrankPrimeNeZeroPred6 → DiscrPrimeStruct6 → ∀ (c γ : ℕ) (A : ℕ → ℕ), FinrankPrimeStruct2 c γ →
    (∀ d, ArtinGaloisNs1958 d (1 / 100) (A d)) → DiscrFinrankPrimeStruct8 (fun d D => linearRecurrenceDef_70 c γ d (A d) D) ∧
      IsPrimeNeZeroPred32 (linearRecurrenceDef_70 c γ 1 (A 1) 1)

def AbelianHeightsStruct114 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), W.Δ ≠ 0 →
    ¬ IsIntegral ℤ (jInv W) → IsAbelianHeightsExistsPred52 W) ∧ ¬ IsAbelianHeightsExistsPred52 (⟨0, 0, 0, -1, 0⟩ : WeierstrassCurve ℚ)

end Corollaries
