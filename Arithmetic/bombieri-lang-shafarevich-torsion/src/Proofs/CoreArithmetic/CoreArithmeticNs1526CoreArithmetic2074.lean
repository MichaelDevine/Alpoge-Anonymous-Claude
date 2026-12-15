import Proofs.CoreArithmetic.CoreArithmeticNs1526ExplicitConstantsForm
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmetic1186

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open SchemesCurvesGaloisNs4 CoreArithmeticNs120

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def coreArithmeticDef_2074 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsForm n) :=
  let S := abelianHeightsDef_378 (b + n) (detSumDef_2 T δ b) E
  let k := (abelianHeightsDef_578 (b + n) S).factorial
  let H := abelianHeightsDef_838 (b + n) (detSumDef_2 T δ b) S + 2 * artinGaloisDef_112 b k ^ 2
  absDef_402 T δ b k H (coreArithmeticDef_2746 T H)

def coreArithmeticDef_1092 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (ExplicitConstantsForm n) :=
  coreArithmeticDef_2074 T (artinGaloisDef_182 e C (b + n)) δ b

def IsMatrixSumExistsPred16 : Prop := ∀ e C, WittSubspaceNs424.PolynomialRingsNs780 e C → ∀ (K : AlgClosureLoc10) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (coreArithmeticDef_110 β δ) →
      (∀ x ∈ coreArithmeticDef_1092 T e C δ b, ∃ A : SchemesCurvesNs602 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧ CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
        ∀ A : SchemesCurvesNs602 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A → ∃ x ∈ coreArithmeticDef_1092 T e C δ b, CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A

end CoreArithmeticNs2522.CoreArithmeticNs1526
