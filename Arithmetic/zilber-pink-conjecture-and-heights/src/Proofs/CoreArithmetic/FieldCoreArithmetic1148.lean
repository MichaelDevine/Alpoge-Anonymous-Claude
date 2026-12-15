module
public import Proofs.CoreArithmetic.FieldAbsNeZero

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

def coreArithmeticDef_1148 (c : CoreArithmeticNs2430 M) : CoreArithmeticNs2430 R where
  step a := Z.coreArithmeticDef_2102 (c.step a)
  fin := by
    have : (Set.range fun a => Z.coreArithmeticDef_2102 (c.step a)) = Z.coreArithmeticDef_2102 '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.core_arithmetic_le_lem_3686 (c.deg a)).1
  anti _ _ h := Z.core_arithmetic_le_lem_832 (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.core_arithmetic_eq_lem_2242, Z.witt_subspace_eq_lem_2762]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.core_arithmetic_eq_lem_2242, Z.matrix_le_lem_152]⟩

def coreArithmeticDef_1612 (c : CoreArithmeticNs2430 M) (p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P) : R.F := (Z.coreArithmeticDef_1148 c).convex_measure_eq_lem_120 p

def zmodZmodDef_112 (𝔟 : MatrixLinearNs1896 M) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) : R.Sub (Fin q) :=
  ⨆ e, (Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 x) q e)

def nat_deg_exists_lem (𝔟 : MatrixLinearNs1896 M) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) : ℝ := q * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q)

def CoreArithmeticNs28 (c : CoreArithmeticNs2430 M) (x : OnePoint (PrimeZmodPrimeStruct P)) (q : ℕ) : ℝ := ∫ a, Z.nat_deg_exists_lem (c.step a) x q

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
