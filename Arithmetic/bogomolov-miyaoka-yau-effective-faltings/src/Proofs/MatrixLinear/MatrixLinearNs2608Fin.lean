import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

open Module MatrixLinearNs86
open scoped Classical NNReal

theorem MatrixLinearNs1714.fin (cl : LinearRecurrenceNs64) {L : Type} [Field L] (S : MatrixLinearNs2202 L) (n : ℤ) (E : ∀ i, SchemesCurvesNs8 L (S.K i)) :
    Module.Finite L (S.CoreArithmeticStepNs2 n E) :=
  have : Module.Finite L (Submodule.pi Set.univ fun i => (S.X i).R n (n • S.matrixLinearDef_696 i + E i)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (cl.val_fld_3990 _ _ _))
  Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => (S.X i).R n (n • S.matrixLinearDef_696 i + E i))
    (Submodule.span_le.2 fun _ hq i _ => hq.1 i)

theorem matrix_linear_eq_lem_3900 : IsMatrixLinearEqPred756 := by
  intro cl sk convexMeasureDef_662 L _ S n E T hE h1 h2 h3
  have dg : ∀ i, (n • (S.X i).K + (n • S.matrixLinearDef_696 i + E i)).deg_ne_lem = n * S.d i + (E i).deg_ne_lem := fun i => by
    rw [← add_assoc, ← smul_add, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, MatrixLinearNs2202.d]
  refine ⟨MatrixLinearNs1714.fin cl S n E, (convexMeasureDef_662 L S ((-1) ^ n) _ (fun β => S.gen β ^ n) T (by rw [← mul_zpow]; simp)
    (fun β hβ => ⟨zpow_ne_zero _ ((sk L S).2.2.1 β).1, ?_⟩) h2 (fun i hi => ?_) fun i hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)⟩
  · rw [β.2.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 ((sk L S).2.2.1 β).1, ((sk L S).2.2.1 β).2]
    simp [hE β hβ, mul_add]
  · rw [dg, (h1 i hi).1, (h1 i hi).2.1]
    have := (h1 i hi).2.2
    omega
  · rw [dg]
    linarith [h3 i hi]
  · rw [dg]
    ring

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
