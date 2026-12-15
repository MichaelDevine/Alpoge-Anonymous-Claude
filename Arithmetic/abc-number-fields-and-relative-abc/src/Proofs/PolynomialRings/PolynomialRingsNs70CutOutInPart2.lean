import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs1628

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs70
open AbcStatement NumberField MvPolynomial Module

def CutOutInWeight : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), IsMvpolyPolyPropPred238 T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    IsMvpolyPolyPropPred238 (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs70
