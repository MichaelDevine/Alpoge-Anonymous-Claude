module
public import Proofs.ArtinGalois.CurvesDefsMatrixLinearNs232
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Corollaries.Curves (MatrixLinearNs232)
open scoped TensorProduct

def ArtinGaloisNs2936 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  MatrixLinearNs232 k K → IsDomain (L ⊗[k] K)

def ArtinGaloisConstantsNs4 : Prop := ∀ (k K L : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra k L],
  MatrixLinearNs232 k K → ∀ [IsDomain (L ⊗[k] K)], MatrixLinearNs232 L (FractionRing (L ⊗[k] K))

def CoreArithmeticFractionsNs : Prop := ∀ (k K L : Type) [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  [IsDomain (L ⊗[k] K)] (D₁ : Derivation k L L) (D₂ : Derivation k K K),
    ∃ D : Derivation k (FractionRing (L ⊗[k] K)) (FractionRing (L ⊗[k] K)),
      (∀ c : L, D (algebraMap (L ⊗[k] K) _ (c ⊗ₜ 1)) = algebraMap (L ⊗[k] K) _ (D₁ c ⊗ₜ 1)) ∧
      ∀ f : K, D (algebraMap (L ⊗[k] K) _ (1 ⊗ₜ f)) = algebraMap (L ⊗[k] K) _ (1 ⊗ₜ D₂ f)

end Arithmetic2.CoreArithmeticNs3454
