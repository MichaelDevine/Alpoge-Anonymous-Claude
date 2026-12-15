import Proofs.PolynomialRings.FieldSized2Part2
import Proofs.CoreArithmetic.MatrixLinearNs12PolynomialRingsEq

section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768
open AbcStatement NumberField MvPolynomial Module Matrix Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12 (norm_iff_lem)
open Fintype (card)

def MatrixLinearNs82 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : Prop :=
  ∀ f ∈ z.A, z.val f ≠ 0 → f⁻¹ ∈ z.A

structure ComplexAnalyticNs64 : Type 1 extends PolynomialRingsNs44 where
  γ : Type
  ι : Type
  [val_fld_4604 : Fintype γ]
  [val_fld_5956 : Fintype ι]
  c : γ → K
  w : ι → K
  m : ℕ
  j : Fin m → γ
  z : CoreArithmeticNs62 K ℚ
  isLocal : MatrixLinearNs82 z
  mem : (∀ k, c k ∈ z.A) ∧ (∀ l, w l ∈ z.A) ∧ ∀ i, T i ∈ z.A

attribute [instance] ComplexAnalyticNs64.val_fld_4604 ComplexAnalyticNs64.val_fld_5956

namespace ComplexAnalyticNs64
variable (X : ComplexAnalyticNs64)

def y : Fin X.m ⊕ Fin X.s → X.K := Sum.elim (X.c ∘ X.j) X.T

def PolynomialRingsNs10 (g : ℕ) : Prop := Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w

def row {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → ℚ := fun a => X.z.val (v a f / f)

end ComplexAnalyticNs64

variable (G G' : ℕ → ℕ)

end Arithmetic2.V.MatrixLinearNs768

end

end

section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14
open AbcStatement NumberField MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def IsMvpolyPolyExistsPred24 : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : CoreArithmeticNs62 K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → IsMvpolyPolyPropPred238 T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : CoreArithmeticNs62 K' F), MatrixLinearNs82 z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
          (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

end Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14

end

end
