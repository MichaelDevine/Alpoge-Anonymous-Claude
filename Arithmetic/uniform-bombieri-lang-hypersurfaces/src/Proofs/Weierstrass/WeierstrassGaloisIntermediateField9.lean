module

public import Proofs.Weierstrass.WeierstrassNumberFieldPoly7

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

def auxDef_4915 : ℕ := 2 ^ 51

def auxDef_10402 : ℕ := 2 ^ 62

def normSumDef : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ ≤ 25

def normDef_11 (C : ℕ) : Prop :=
  ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def auxDef_6852 : Prop := normSumDef → normDef_11 auxDef_4915

def weierstrassPrimeComplexDef_6 (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p →
      1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖weierstrassFinsetProdDef W p T‖

def auxDef_2760 : Prop :=
  weierstrassComplexDef_31 → weierstrassPrimeComplexDef_7 → normDef_11 auxDef_4915 → weierstrassComplexNormDef_2 →
    weierstrassPrimeComplexDef_6 auxDef_10402

def weierstrassNumberFieldRingHomDef_3 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : auxDef_4766 W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = weierstrassFinsetProdDef (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ (aux_sym_4971 W)‖ * ‖σ ρ‖

def auxDef_1806 : Prop :=
  weierstrassAlgHomDef_7 → ∀ C : ℕ, weierstrassPrimeComplexDef_6 C → weierstrassNumberFieldRingHomDef_3 C

def numberFieldRingHomPrimeDef_3 (B C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, numberFieldDef_10 p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ (B : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      finrankIdealLogDef_4 j ≤ 2 / (p + 1) * ht j + C

def auxDef_1913 : Prop := AuxNs788 → numberFieldRingHomPrimeDef_3 auxDef_10402 auxDef_6670

def numberFieldPrimeDef_4 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), aux_sym_7900 v j < 0 → (p : ℤ) ∣ aux_sym_7900 v j ∨
      -((p : ℤ) ^ 2 - 1) * aux_sym_7900 v j ≤ 12 * aux_sym_7900 v (p : F)) →
      finrankIdealLogDef_4 j ≤ 1 / p * ht j + C

def auxDef_13197 : Prop := AuxNs788 → numberFieldPrimeDef_4 auxDef_6670

def weierstrassNumberFieldPrimeDef_6 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : auxDef_4766 W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, aux_sym_5431 W σ T ∈ AddSubgroup.zmultiples T) →
      finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + C

def weierstrassGaloisIntermediateFieldDef_13 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : auxDef_4766 W, p • T = 0 → aux_sym_5431 W σ T = T) →
      finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 1 / p * ht (aux_sym_4971 W) + C

def auxDef_10823 : Prop :=
  weierstrassNumberFieldMatrixDef_6 → finrankAlgHomDef_8 → weierstrassNumberFieldZmodDef → matrixSubgroupZmodDef_6 →
    ∀ C : ℕ, weierstrassNumberFieldPrimeDef_6 C → weierstrassGaloisIntermediateFieldDef_13 C → weierstrassNumberFieldPrimeDef_4 C

def auxDef_3308 : Prop :=
  weierstrassNumberFieldPrimeDef_4 auxDef_6670 → weierstrassNumberFieldDef_17 → ∀ A : ℕ → ℕ → ℕ,
    (∀ d, weierstrassNumberFieldFinrankDef_53 d (1 / 3600) (A d 3599)) → weierstrassNumberFieldFinrankDef_37 (auxDef_11648 A)

def auxDef_7113 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, weierstrassNumberFieldFinrankDef_37 (auxDef_11648 A) → auxDef_9096 (aux_decl_510 A)

def numberFieldFinrankDef_62 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H : ℕ) (x : F), ht x ≤ H →
    polyCoeffAevalDef (finrank ℚ F) (aux_sym_11029 (finrank ℚ F) H) x

def auxDef_8012 : Prop := AuxNs788 → numberFieldFinrankDef_62

def auxDef_6926 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d c : ℕ),
    {x : F | polyCoeffAevalDef d c x}.encard ≤ aux_sym_6625 d c

def weierstrassNumberFieldDef_14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → AuxNs5239 v W → v.valuation F W.Δ = 1 ∨ v.valuation F W.c₄ = 1 → aux_sym_164 v W ≤ 1

def weierstrassDef_53 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → weierstrassFinrankIdealDef (W.baseChange ℚ) = 0

def auxDef_3636 : Prop := weierstrassNumberFieldDef_14 → weierstrassDef_53

def auxDef_3415 : Prop :=
  weierstrassDef_53 → ∀ B : ℕ → ℕ, weierstrassNumberFieldFinrankDef_37 B → weierstrassPrimeDef (3 ^ B 1)

def auxDef_7961 : Prop :=
  ∀ M : ℕ, weierstrassPrimeDef M → weierstrassPrimeDef_24 (M + 1)

def auxDef_12164 : Prop :=
  logDef_32 → weierstrassNumberFieldPrimeDef_4 auxDef_6670 → ∀ k : ℕ, 1 ≤ k → weierstrassDef_56 (1 / 83) k →
    weierstrassPrimeDef_24 (auxDef_11685 k + 1)

end AuxNs3019.AuxNs4284
