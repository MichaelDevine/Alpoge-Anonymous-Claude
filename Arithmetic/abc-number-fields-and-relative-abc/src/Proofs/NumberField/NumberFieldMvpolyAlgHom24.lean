import Proofs.NumberField.NumberFieldMvpolyFinset21

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs279
open aux_sym_4157 NumberField MvPolynomial Module

def AuxNs200 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), mvpolyFinsetAevalDef_14 T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤
      μ.totalDegree ∧
    mvpolyFinsetAevalDef_14 (T.erase j) (Function.update ρ j
        (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

end aux_sym_5167.V.aux_sym_7037.AuxNs279
