module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace CoreArithmeticNs536
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem core_arithmetic_eq_lem_15214 (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k) = S.G (artinGaloisDef_1432 U) (m + 1) k (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) := by
  rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ k), S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 hk]

theorem core_arithmetic_prop_lem_3678 (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) k)) := by
  rw [core_arithmetic_eq_lem_15214 S ok ι i hk]
  exact ((S.convex_measure_le_lem_3974 ok.pf hk).eqv.polynomial_rings_exists_lem matrix_linear_eq_lem_8334).convex_measure_prop_lem_1182 (prime_eq_zero_lem_4 (Finset.mem_singleton_self _))

end CoreArithmeticNs536

theorem core_arithmetic_eq_lem_24030 : CoreArithmeticNs536 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨CoreArithmeticNs536.core_arithmetic_prop_lem_3678 S ok ι i hk, ?_⟩
  rw [coreArithmeticDef_62, ← matrix_linear_eq_lem_1652]
  exact CoreArithmeticNs536.core_arithmetic_prop_lem_3678 S ok ι i le_rfl

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
