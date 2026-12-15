import Proofs.CoreArithmetic.Grp
import Proofs.CoreArithmetic.QAbs436
import Proofs.CoreArithmetic.PolynomialRingsNs2312FinrankExistsPred32
import Proofs.AbelianHeights.PolynomialRingsNs2312PolynomialRingsNs582
import Proofs.PolynomialRings.LConvexMeasureCone
import Proofs.CoreArithmetic.CoreArithmeticUnitPart49
import Proofs.PolynomialRings.ArtinGaloisNs1976ProdEqZero
import Proofs.MatrixLinear.ArtinGaloisNs3042MatrixLinearNe
import Proofs.PolynomialRings.ArtinGaloisNs3042PolynomialRingsEqPart2
import Proofs.WittSubspace.PolynomialRingsNsPrimeNormIntegralEq
import Proofs.ArtinGalois.ArtinGaloisNs2890CoreArithmeticNs170
import Proofs.PolynomialRings.CMvpolyPolyEq
import Proofs.ArtinGalois.ArtinGaloisNs2890ArtinGaloisStruct14
import Proofs.AbelianHeights.AbelianHeightsNs372Const
import Proofs.CoreArithmetic.PolynomialRingsNs1172MatrixLinear486Part2
import Proofs.PolynomialRings.ContainsSpecialLinearMatrixDetCoeff
import Proofs.MatrixLinear.ArtinGaloisNs3042AbelianHeightsNs314
import Proofs.AbelianHeights.ArtinGaloisNs2890LogHeightFinrank
import Proofs.MatrixLinear.ContainsSpecialLinearMul
import Proofs.PolynomialRings.ContainsSpecialLinearCoeffEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs1172.B
open MvPolynomial IntermediateField Module ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2890 PolynomialRingsNs2312.ContainsSpecialLinear MatrixLinearNs360.EffectiveForm MatrixLinearNs360.PolynomialRingsNs86 Height
open Fintype (card)
noncomputable section

def MvpolyPolyStruct108 : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, Bounded2 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), IsMvpolyPolyExistsPred234 Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ Bounded2 (matrixLinearDef_702 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), IsMvpolyPolyExistsPred234 Y c → aeval c μ = 0
def MvpolyPolyDerivStruct24 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ Exceptional k t → AlgOfSize k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, Bounded2 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def MvpolyPolyNcardStruct2 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | Bounded2 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def ConvexMeasureNs1988 {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, AlgOfSize g y (w l)
def ArtinGaloisStruct436 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  ConvexMeasureNs1988 g y w → QuotOfSize g w a → AlgOfSize (T 8 g) y a
def MvpolyPolyCoeffStruct26 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), ConvexMeasureNs1988 g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, Bounded2 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

end
end PolynomialRingsNs1172.B
