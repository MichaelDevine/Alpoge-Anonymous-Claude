import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticEqPart6

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs CoreArithmeticNs3364)

variable {T : WittSubspaceNs848} {p : ℕ} [Fact p.Prime] {W : MatrixLinearNs370.primeZmodDef_40 p} {A : Type} [Fintype A]

theorem core_arithmetic_eq_of_zmod_lem_204 (ξ : MatrixZmodStruct10 W T.n) (Z : A → towerBound → ZMod (p ^ T.n))
    (w : G.MatrixLinearNs1586 T.dep → A → WittSubspaceNs46 p) (σ : ℝ) (s : CoreArithmeticNs3364) (Y : T.V → T.ι → WittSubspaceNs46 p) (hY : Y T.o = 0)
    (b : Bool) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 T.ι T.V)) :
    wittSubspaceDef_966 ξ Z w σ s Y x =
      ((up T s b x).map (G.CoreArithmeticModNs.map fun v : ArtinGaloisNs1088 T => Y v.1)).eval (matrixDef_172 ξ Z w σ) := by
  have hf : (fun v : ArtinGaloisNs1088 T => Y v.1) 0 = 0 := hY
  unfold wittSubspaceDef_966 up
  rw [core_arithmetic_eq_lem_12908]
  congr 2
  funext a
  exact (core_arithmetic_eq_lem_20360 s (fun v : ArtinGaloisNs1088 T => Y v.1) hf (fun v => ((v, b) : ArtinGaloisNs1088 T)) a).symm

end Arithmetic2.AllDegreesForm
