import Proofs.CoreArithmetic.CoreArithmeticNs1558CoreArithmetic2590
import Proofs.LinearRecurrence.TowerBoundsLinearRecurrenceEq
import Proofs.ArtinGalois.TowerBoundsMvpolyPolySupp
import Proofs.CoreArithmetic.TowerBoundsSumLeSupp
import Proofs.CoreArithmetic.TowerBoundsCoreArithmeticEqPart2
import Proofs.SchemesCurves.SchemesCurvesFieldNsFieldMvpolyPolyTot
import Proofs.LinearRecurrence.WittSubspaceNs1084LinearRecurrenceEq
import Proofs.PolynomialRings.WittSubspaceNs1084MvpolyPoly892

namespace Arithmetic2.TowerBounds
open Arithmetic2.V Arithmetic2.DivisorialModels Arithmetic2.PolynomialRingsNs1842

theorem linear_recurrence_eq_lem_168 {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h : PolynomialRingsNs264.IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) A e err) :
    IsMvpolyPolyEqPred92 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6) :=
  artin_galois_eq_lem_8504 WittSubspaceNs1084.polynomial_rings_ne_zero_lem_130 WittSubspaceNs1084.ideal_prime_eq_lem_20 WittSubspaceNs1084.linear_recurrence_exists_lem_60
    (linear_recurrence_eq_lem_208 core_arithmetic_eq_lem_136.charpoly) (fun _ _ => core_arithmetic_prop_lem_2724) A e err h

theorem linear_recurrence_eq_lem_48 : IsArtinGaloisEqPred780 := by
  have lang := core_arithmetic_eq_lem_20980
  unfold IsArtinGaloisEqPred1298 DivisorialModels.IsWittSubspaceEqPred1030 at lang
  have h := linear_recurrence_eq_lem_168 lang
  beta_reduce at h
  exact h

theorem linear_recurrence_eq_lem_176 : IsArtinGaloisEqPred1560 := core_arithmetic_le_lem_4630 core_arithmetic_eq_lem_136.card_le_lem_860 _ _ SharpForm.core_arithmetic_eq_lem_14426

end Arithmetic2.TowerBounds
