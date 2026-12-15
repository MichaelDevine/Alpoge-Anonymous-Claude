import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace SchemesCurvesNs36

open NumberField ArtinGaloisNs790
variable {K : AlgClosureLoc10}

def CoreArithmeticNs40.matrix_linear_exists_lem_22 {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) : Subgroup (CoreArithmeticNs92 K) where
  carrier := {g | ∀ z, ‖E.e (g.1 z)‖ = ‖E.e z‖}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb z := (ha (b.1 z)).trans (hb z)
  inv_mem' {a} ha z := by
    rw [← ha]
    exact congrArg (fun y => ‖E.e y‖) (a.1.apply_symm_apply z)

abbrev CoreArithmeticNs40.ArtinGaloisNs1728 {w : ArtinGaloisNs2550 K} (E : CoreArithmeticNs40 w) (g : CoreArithmeticNs92 K) : Prop := IsNormAbsPrimeLePred E.e 1 g.1

variable [NumberField K]
end SchemesCurvesNs36
