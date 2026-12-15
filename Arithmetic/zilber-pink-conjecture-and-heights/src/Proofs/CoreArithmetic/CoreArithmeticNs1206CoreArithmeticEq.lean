import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearNs1250
import Proofs.LinearRecurrence.CoreArithmeticNs2402MultiplicativeSpectrumPoint
import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
open Matrix

theorem core_arithmetic_eq_lem_15832 : IsIdealMemPred14 := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.submoduleZmodDef_2
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (CoreArithmeticNs2402.det_eq_of_matrix_lem_126 a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((CoreArithmeticNs2402.linear_recurrence_eq_lem_872 a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
