import Proofs.WittSubspace.FixedDegreeWittSubspaceNs8
import Proofs.WittSubspace.FixedDegreeDefsCoreArithmetic724

namespace Arithmetic2.FixedDegree
open NumberField Matrix

theorem matrix_linear_prop_lem_1484 (hD : WittSubspaceNs328) (hF : WittSubspaceNs126)
    (hE : MatrixLinearNs1308) (hI : WittSubspaceNs758) (hM : FinPlaceMatrixMonoStruct)
    (hA : WittSubspaceNs998) (hP : WittSubspaceNs832) : IsWittSubspaceEqPred1572 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : CoreArithmeticNs1966 V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < infPlaceFinPlaceMatrixDef V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (infPlaceFinPlaceMatrixDef V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end Arithmetic2.FixedDegree
