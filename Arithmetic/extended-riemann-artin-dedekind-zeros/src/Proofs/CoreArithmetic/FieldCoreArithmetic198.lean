module
public import Proofs.CoreArithmetic.FieldToF

@[expose] public section

noncomputable section
open scoped ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

def coreArithmeticDef_198 {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace TensorLiouvilleNs6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

def IsConvexMeasureLePred90 (𝔟 : MatrixLinearNs1896 M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.IsPolynomialRingsExistsPred102 (𝔟.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1)))
    (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (s, 1) e) (B.IsPolynomialRingsExistsPred102 (𝔟.b e)) ⊔ B.T.tensorPower E (B.IsPolynomialRingsExistsPred102 (𝔟.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1))))).toReal

end TensorLiouvilleNs6
end AnalyticZeroFree.Field
