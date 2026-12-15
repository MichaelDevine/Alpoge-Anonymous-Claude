module
public import Proofs.CoreArithmetic.CoreArithmeticNs3454FinrankAbsExists

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
open Polynomial Corollaries.Curves

def PolynomialRingsNs934 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (MvpolyPolyStruct360 n), ∀ [℘.IsPrime],
  (¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (MvpolyPolyStruct124 ℘) K) (t y : K), IsModel (mvpolyPolyIdealDef_10 ℘) t y) →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
      IsModel G t y → DegreeLe G n → ¬ IsIdealPropPred18 ℘ f (mvpolyPolyDef_92 n G)

def ArtinGaloisModelNs : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (MvpolyPolyStruct360 n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (MvpolyPolyStruct124 ℘) K] (t y : K), IsModel (mvpolyPolyIdealDef_10 ℘) t y → ¬ MatrixLinearNs232 (MvpolyPolyStruct124 ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      MatrixLinearNs232 F K' → IsModel G t' y' → DegreeLe G n → ¬ IsIdealPropPred18 ℘ f (mvpolyPolyDef_92 n G)

def IsIdealPrimeExistsPred14 : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (MvpolyPolyStruct360 n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (MvpolyPolyStruct124 ℘) K] (t y : K), IsModel (mvpolyPolyIdealDef_10 ℘) t y → MatrixLinearNs232 (MvpolyPolyStruct124 ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      MatrixLinearNs232 F K' → IsModel G t' y' → DegreeLe G n → IsIdealPropPred18 ℘ f (mvpolyPolyDef_92 n G) →
        genus F K' = genus (MvpolyPolyStruct124 ℘) K

def IsCoreArithmeticEqPred1152 : Prop := PolynomialRingsNs934 → ArtinGaloisModelNs → IsIdealPrimeExistsPred14 → IsIdealPrimeExistsPred4

end Arithmetic2.CoreArithmeticNs3454
