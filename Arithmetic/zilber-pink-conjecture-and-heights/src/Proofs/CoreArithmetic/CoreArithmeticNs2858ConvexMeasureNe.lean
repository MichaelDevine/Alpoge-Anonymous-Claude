import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.MatrixLinear.CoreArithmeticNs2858MatrixLinearNs2226

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs2858
open PureShimura PureShimura.BinaryPolynomial

def IsConvexMeasureNeZeroPred (P : ∀ {n : ℕ} (_ : MatrixMatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι], ℕ → ℕ → Prop) : Prop :=
  ∀ n (L : MatrixMatrixSumStruct n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ R : ℕ), ContainsSpecialLinear R → n ≤ R → (∀ i j k, |L.c i j k| ≤ R) →
    Fintype.card ι ≤ R → c₀ ≤ R → P L ι c₀ R
def TensorLiouvilleNs18 (F : ℕ → ℕ) : Prop := IsConvexMeasureNeZeroPred fun L ι _ _ c₀ R => (matrix_linear_nonempty_lem_12 L).Nonempty → ∃ c ≤ F R,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.MatrixLinearNs1724 → CoreArithmeticNs466 L O ((c.factorial * β) ^ c) U
def IsCardExistsPred114 (F : ℕ → ℕ) : Prop := IsConvexMeasureNeZeroPred fun L ι _ _ c₀ R => IsArtinGaloisEqPred1122 (F R) (ArtinGaloisNs2456 c₀ L ι)

end PureShimuraBounds.CoreArithmeticNs2858
