import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.CombinatoricsGraph.KCombinatoricsGraphMem
import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.CoreArithmetic.KConvexMeasureNs1594

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

def IsLinearRecurrenceIffPred6 (g r a b : ℕ) : Prop := ∀ i ∈ List.range g,
  (r : ℤ) ∣ 4 * (((b / r ^ g / r ^ i % r : ℕ) : ℤ) - ((a / r ^ g / r ^ i % r : ℕ) : ℤ)) ∧
  (r : ℤ) ∣ 4 * (((b % r ^ g / r ^ i % r : ℕ) : ℤ) - ((a % r ^ g / r ^ i % r : ℕ) : ℤ))

theorem linear_recurrence_iff_lem_102 {r : ℕ} (x y : Fin r) : 4 • (((x : ℕ) : ℚ) / r - ((y : ℕ) : ℚ) / r) ∈ AddSubgroup.zmultiples (1 : ℚ) ↔
    (r : ℤ) ∣ 4 * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) := by
  have abelianHeightsDef_526 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.pos.ne'
  rw [AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [zsmul_one, nsmul_eq_mul, ← sub_div, ← mul_div_assoc, eq_div_iff abelianHeightsDef_526, ← Int.cast_inj (α := ℚ), eq_comm]
  push_cast
  rw [mul_comm (k : ℚ)]

theorem linear_recurrence_iff_lem_24 {g r : ℕ} (a b : Fin (r ^ g * r ^ g)) :
    4 • (polynomialRingsDef_1072 ((primeDef_258 g r).symm b) - polynomialRingsDef_1072 ((primeDef_258 g r).symm a)) ∈ MatrixLinearNs2444 (Fin g) ↔ IsLinearRecurrenceIffPred6 g r a b := by
  refine Iff.trans (b := (∀ i : Fin g, _) ∧ ∀ i : Fin g, _) (and_congr
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (linear_recurrence_iff_lem_102 (((primeDef_258 g r).symm b).1 i) (((primeDef_258 g r).symm a).1 i)))
    (forall_congr' fun i => (forall_prop_of_true trivial).trans
      (linear_recurrence_iff_lem_102 (((primeDef_258 g r).symm b).2 i) (((primeDef_258 g r).symm a).2 i)))) ?_
  exact ⟨fun h i hi => ⟨h.1 ⟨i, List.mem_range.1 hi⟩, h.2 ⟨i, List.mem_range.1 hi⟩⟩,
    fun h => ⟨fun i => (h i (List.mem_range.2 i.2)).1, fun i => (h i (List.mem_range.2 i.2)).2⟩⟩

attribute [local irreducible] Computable

theorem linear_recurrence_eq_of_computable_lem_12 : ComputablePred fun x : (ℕ × ℕ) × ℕ × ℕ => IsLinearRecurrenceIffPred6 x.1.1 x.1.2 x.2.1 x.2.2 := by
  unfold IsLinearRecurrenceIffPred6
  refine LinearRecurrenceNatNs8.computable_mem_lem_4 ?_ (by fun_prop)
  exact LinearRecurrenceNatNs8.computable_eq_lem_1214 (LinearRecurrenceNatNs8.computable_dvd_lem (by fun_prop) (by fun_prop)) (LinearRecurrenceNatNs8.computable_dvd_lem (by fun_prop) (by fun_prop))

end CoreArithmeticNs1650.K

end
