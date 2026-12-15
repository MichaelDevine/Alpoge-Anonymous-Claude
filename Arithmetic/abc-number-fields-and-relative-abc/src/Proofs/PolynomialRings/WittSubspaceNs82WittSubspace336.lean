import Proofs.WittSubspace.WittSubspaceNs82PolyMvpolyPoly

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

def wittSubspaceDef_336 (q t : ℕ) : ℕ := 6 * q * (t + 1)
def wittSubspaceDef_312 (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def matrixLinearDef_290 (s m κ d q t : ℕ) : ℕ := IsCardLePred44 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ

def wittSubspaceDef_794 (q r : ℕ) (h o A J : ℝ) (w : CoreArithmeticNs2806 r → ℝ) (x : CoreArithmeticNs2806 r) : ℝ :=
  if x = CoreArithmeticNs2806.coreArithmeticDef_472 ∨ x = CoreArithmeticNs2806.mvpolyPolyDerivDef then (h + o) / J
  else if x = CoreArithmeticNs2806.beta then (q * h - A + o) / (r * J)
  else if x = CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem then (A + o) / J else w x

def wittSubspaceDef_702 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * wittSubspaceDef_242 q m + 9 * d * q) * h

def IsWittSubspaceLePred152 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : CoreArithmeticNs2806 (wittSubspaceDef_336 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤
        (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ
        (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) 0 ∧
    absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ
        (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) 0 +
        1 / (matrixLinearDef_290 s m κ d q t : ℝ) ≤
      wittSubspaceDef_852 s (wittSubspaceDef_312 s q t) m *
        (d * (wittSubspaceDef_242 q m * (h - o) + (1 - 2 / (wittSubspaceDef_336 q t : ℝ)) * A - N - o) / wittSubspaceDef_702 d q m h)

def IsWittSubspaceLePred182 : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : CoreArithmeticNs2806 (wittSubspaceDef_336 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
      8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ
          (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) j ∧
      absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ
          (wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h) w) j +
          1 / (matrixLinearDef_290 s m κ d q t : ℝ) ≤
        absDef_218 d q s (wittSubspaceDef_312 s q t) m κ j * (d * (h - o) / wittSubspaceDef_702 d q m h)

def CoreArithmeticNs2504 : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, absDef_218 d q s (wittSubspaceDef_312 s q t) m κ j ≤ matrixLinearDef_290 s m κ d q t) ∧
    Fintype.card (CoreArithmeticNs2806 (wittSubspaceDef_336 q t)) ≤ matrixLinearDef_290 s m κ d q t ∧ 5 ≤ matrixLinearDef_290 s m κ d q t ∧ d + 1 ≤
        matrixLinearDef_290 s m κ d q t ∧
    m + 1 ≤ matrixLinearDef_290 s m κ d q t ∧ q + (wittSubspaceDef_336 q t) ^ 4 + wittSubspaceDef_242 q m + 1 ≤ matrixLinearDef_290 s m κ d q t ∧
    2 ≤ wittSubspaceDef_336 q t ∧ 5 * s + 2 ≤ wittSubspaceDef_312 s q t ∧
    10 * d * (2 * wittSubspaceDef_242 q m + 9 * d * q) ≤ matrixLinearDef_290 s m κ d q t

end Arithmetic2.WittSubspaceNs82
