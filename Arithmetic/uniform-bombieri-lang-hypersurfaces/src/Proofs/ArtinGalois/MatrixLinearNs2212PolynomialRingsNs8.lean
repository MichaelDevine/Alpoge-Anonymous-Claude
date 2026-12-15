import Proofs.CoreArithmetic.Grp
import Proofs.CoreArithmetic.MatrixLinearNs2212ExplicitConstantsForm
import Proofs.CoreArithmetic.MatrixLinearNs2212MonoLe72
import Proofs.ArtinGalois.MatrixLinearNs2212ArtinGaloisNs26
import Proofs.CoreArithmetic.CoreArithmeticUnitPart49
import Proofs.PolynomialRings.ArtinGaloisNs1976ProdEqZero
import Proofs.MatrixLinear.ArtinGaloisNs3042MatrixLinearNe
import Proofs.PolynomialRings.ArtinGaloisNs3042PolynomialRingsEqPart2
import Proofs.WittSubspace.PolynomialRingsNsPrimeNormIntegralEq
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964 MatrixLinearNs360.EffectiveForm
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace MatrixLinearNs2212

def PolynomialRingsNs8 {σ : Type} (g : ℕ) (P : MvPolynomial σ ArtinGaloisStruct462) : Prop := P.totalDegree ≤ g ∧ ∀ m, MatrixLinearNs1586 g (P.coeff m)
def ArtinGaloisNs164 {σ : Type} (g : ℕ) (I : Ideal (MvPolynomial σ ArtinGaloisStruct462)) : Prop := I = Ideal.span {P ∈ I | PolynomialRingsNs8 g P}
def ArtinGaloisNs120 {σ k : Type} [Field k] (g : ℕ) (I : Ideal (MvPolynomial σ k)) : Prop := I = Ideal.span {P ∈ I | P.totalDegree ≤ g}
def PolynomialRingsNs64 {Ω τ : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (y : τ → Ω) (g : ℕ) (a : Ω) : Prop :=
  ∃ P : MvPolynomial (Option τ) ArtinGaloisStruct462, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
section
variable {σ K K' : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [Field K'] [Algebra ArtinGaloisStruct462 K'] (g : ℕ)
def CoreArithmeticNs930 [Fintype σ] (a : σ → K) : Prop := card σ ≤ g ∧ ArtinGaloisNs164 g (polyIdealPrimeDef ArtinGaloisStruct462 a)
def PolynomialRingsNs2 (w : σ → K) (a : K) : Prop := ∃ p q, PolynomialRingsNs8 g p ∧ PolynomialRingsNs8 g q ∧ aeval w q ≠ 0 ∧ aeval w q * a = aeval w p
def CoreArithmeticNs3798 (z : σ → K) (z' : σ → K') : Prop := ∀ P, PolynomialRingsNs8 g P → (aeval z P = 0 ↔ aeval z' P = 0)
def CoreArithmeticNs2824 (S : Set (σ → K)) : Prop := ∀ z z', CoreArithmeticNs3798 g z z' → z ∈ S → z' ∈ S
def CoreArithmeticNs4008 (p : Ideal (MvPolynomial σ ArtinGaloisStruct462)) (z : σ → K) : Prop := p ≤ polyIdealPrimeDef ArtinGaloisStruct462 z ∧ ∀ P, PolynomialRingsNs8 g P → aeval z P = 0 → P ∈ p
end
def artinGaloisDef_1432 {ι : Type} [Fintype ι] (a : ι → ArtinGaloisStruct462) : ℝ≥0∞ := ENNReal.ofReal (affineHeight a)
section
end

end MatrixLinearNs2212
