module
public import Proofs.AbelianHeights.CorollariesCoreArithmetic444Part2

@[expose] public section

namespace Corollaries

open AbcStatement Real Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

def abelianHeightsDef_750 : ℕ := 35

def abelianHeightsDef_352 (P : ℕ → ℕ) : ℕ := 104 * P 0 + 4

def abelianHeightsDef_128 (g c : ℕ) : ℕ := g + 10 ^ 21 * (c + 1) + 16

def abelianHeightsDef_138 : ℕ := abelianHeightsDef_128 abelianHeightsDef_750 (abelianHeightsDef_352 abelianHeightsDef_696)

noncomputable def abelianHeightsDef_860 (A n : ℕ) : ℝ := 1 / (6 * ((A : ℝ) + 1) * ((n : ℝ) + 1))

def abelianHeightsDef_56 (A n : ℕ) : ℕ :=
  3 ^ (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
    3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1)))

def abelianHeightsDef_18 (D : ℕ → ℕ) (n : ℕ) : ℕ := 320 * 3 ^ 44 * D n

def abelianHeightsDef_216 (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ) (r n : ℕ) : ℕ :=
  r.factorial * max (L A n * (6 * (A + 1) * (n + 1)) ^ r) (V n * (n + 4) ^ r)

def abelianHeightsDef_764 : ℕ → ℕ → ℕ :=
  abelianHeightsDef_216 abelianHeightsDef_138 abelianHeightsDef_56 (abelianHeightsDef_18 coreArithmeticDef_444)

def abelianHeightsDef_312 : ℕ := 2 ^ 26

def abelianHeightsDef_722 (r n : ℕ) : ℕ := 3 * abelianHeightsDef_764 r n

def IsNormAbsLePred4 (C : ℕ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖(Complex.Gamma s)⁻¹‖ ≤ exp (C * (1 + |s.im|))

def IsNormLePred36 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → CoreArithmeticNs2810 f a →
    IsCardAbsLePred a → ∀ (σ : SL(2, ℤ)) (τ : ℍ), 2 ≤ τ.im →
      ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ‖ ≤ C * (M : ℝ) ^ 3 * exp (-τ.im / M)

def IsNormAbsLePred2 (C : ℕ) : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → CoreArithmeticNs2810 f a →
    IsCardAbsLePred a → IsLseriesDiffLtPred a G → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 →
      ‖G s‖ ≤ exp (C * (1 + |s.im| + log M))

def IsDiffNormAbsNeZeroPred2 (L : ℕ → ℕ → ℕ) : Prop :=
  ∀ (A n : ℕ) (G : ℂ → ℂ) (m : ℝ), 0 ≤ m → Differentiable ℂ G → (∀ s : ℂ, 1 < s.re → G s ≠ 0) →
    (∀ s : ℂ, 4 ≤ s.re → ‖G s - 1‖ ≤ 1 / 2) →
    (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 12 → ‖G s‖ ≤ exp (A * (1 + |s.im| + m))) →
      ∀ s : ℂ, ‖s - 1‖ ≤ abelianHeightsDef_860 A n → ‖G s‖ ≤ L A n * exp (m / ((n : ℝ) + 1))

def IsNormLePred48 (C : ℕ → ℕ) : Prop :=
  ∀ (n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ), 1 ≤ M → CoreArithmeticNs2810 f a →
    IsCardAbsLePred a → IsLseriesDiffLtPred a G → IsMatrixLinearExistsPred600 f →
      ∀ s : ℂ, ‖s - 1‖ ≤ 1 / ((n : ℝ) + 4) → ‖G s‖ ≤ C n * (M : ℝ) ^ (1 / 4 + 1 / ((n : ℝ) + 1))

def IsNormLePred30 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (G : ℂ → ℂ) (θ : ℝ), 1 ≤ M →
    CoreArithmeticNs2810 f a → a 1 = 1 → IsCardAbsLePred a → IsLseriesDiffLtPred a G → MatrixLinearNs106 f G θ →
      ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1))

def IsPrimeExistsPred226 (C : ℕ) : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ l : ℕ, l.Prime ∧ ¬ l ∣ M ∧ (l : ℝ) ≤ C * log (2 * M)

def IsNormExistsPred4 (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (r n : ℕ) (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (G : ℂ → ℂ) (θ : ℝ), IsAbelianHeightsPropPred32 W L f →
    IsLseriesDiffLtPred (W.baseChange ℚ).LFunction G → MatrixLinearNs106 f G θ → ∀ Ω : ℝ,
      (Ω = IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) →
        ‖iteratedDeriv r G 1‖ ≤ C r n * (M : ℝ) ^ (θ + 1 / ((n : ℝ) + 1)) *
          normDef (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω

def IsAbelianHeightsEqPred158 : Prop := IsNormAbsLePred4 abelianHeightsDef_750

def IsAbelianHeightsEqPred838 : Prop :=
  ∀ P : ℕ → ℕ, IsHasSumNormSumEqZeroPred → CombinatoricsGraphNs310 → IsMeasurableDvdPred → IsAbelianHeightsLePred104 P →
    IsNormLePred36 (abelianHeightsDef_352 P)

def IsAbelianHeightsEqPred386 : Prop :=
  ∀ g c : ℕ, IsMatrixLinearExistsPred452 → IsNormLePred36 c → IsNormAbsLePred4 g →
    IsNormAbsLePred2 (abelianHeightsDef_128 g c)

def IsAbelianHeightsEqPred238 : Prop := IsDiffNormAbsNeZeroPred2 abelianHeightsDef_56

def IsAbelianHeightsEqPred834 : Prop :=
  ∀ D : ℕ → ℕ, IsMatrixLinearExistsPred452 → IsCardLePred134 D → IsNormAbsLePred4 abelianHeightsDef_750 →
    IsNormLePred48 (abelianHeightsDef_18 D)

def IsAbelianHeightsEqPred786 : Prop :=
  ∀ (A : ℕ) (L : ℕ → ℕ → ℕ) (V : ℕ → ℕ), IsNormAbsLePred2 A → IsDiffNormAbsNeZeroPred2 L →
    IsNormLePred48 V → IsNormLePred30 (abelianHeightsDef_216 A L V)

def IsAbelianHeightsEqPred844 : Prop := IsPrimeExistsPred226 abelianHeightsDef_312

def IsAbelianHeightsEqPred930 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, AbelianHeightsNs170 → LinearRecurrenceNs114 → IsNormLePred30 C → IsAbsNeZeroPred42 →
    IsNormNeZeroPred2 → IsNormExistsPred4 (fun r n => 3 * C r n)

def IsComputableEqPred60 : Prop :=
  Computable₂ abelianHeightsDef_56 ∧ Computable₂ abelianHeightsDef_764 ∧ Computable₂ abelianHeightsDef_722

end Corollaries
