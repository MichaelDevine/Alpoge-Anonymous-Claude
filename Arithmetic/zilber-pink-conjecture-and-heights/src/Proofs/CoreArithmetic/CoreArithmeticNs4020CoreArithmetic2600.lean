import Proofs.ConvexMeasure.ConvexMeasureBoxNsMonoEq2
import Proofs.CoreArithmetic.ECoreArithmeticLePart3

namespace Arithmetic2.E.CoreArithmeticNs4020

def coreArithmeticDef_2600 (n : ℕ) : ℕ := (108 * n + 72) * (n + 1) + coreArithmeticDef_1512 2000 n + 10
def coreArithmeticDef_388 (n : ℕ) : ℕ := 530 + 224 * n
def coreArithmeticDef_2832 (n : ℕ) : ℕ := 2 * (coreArithmeticDef_2600 n * coreArithmeticDef_388 n) + 10 * (coreArithmeticDef_2600 n + 30)

open PlacedTensorLiouville in
def IsLogLePred72 : Prop := ∀ {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A), d.IsLogLePred30 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((coreArithmeticDef_1512 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (coreArithmeticDef_2600 n * coreArithmeticDef_388 n) ≤ J → Real.log J ≤ t →
  ConvexMeasureBoxNs.ArtinGaloisNs1272 d (fun p _ _ _ 𝒥 => MatrixLinearNs1650.CoreArithmeticPrimeNs (p := p) 𝒥) n 10 2 (coreArithmeticDef_2600 n) (coreArithmeticDef_2600 n * coreArithmeticDef_388 n) J t

end Arithmetic2.E.CoreArithmeticNs4020
