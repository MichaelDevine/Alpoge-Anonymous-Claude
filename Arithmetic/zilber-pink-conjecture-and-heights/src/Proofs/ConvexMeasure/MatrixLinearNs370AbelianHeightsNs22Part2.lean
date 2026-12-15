module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart42

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
section ConvexMeasureNs2026
variable {K : Type} [Field K] (M : ConvexMeasureNs826.{0} K)
abbrev AbelianHeightsNs22 := M.Sub Unit
abbrev CoreArithmeticNs2402 := FilteredRingGrading (AbelianHeightsNs22 M)
variable {M}
theorem core_arithmetic_ne_lem_110 (N : Finset (OnePoint K)) : Pairwise fun v w : Fin N.card =>
    matrixDef_26 (N.equivFin.symm v).1 0 0 * matrixDef_26 (N.equivFin.symm w).1 0 1 ≠
      matrixDef_26 (N.equivFin.symm v).1 0 1 * matrixDef_26 (N.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have coeff_ne_zero_of_val_lem : (N.equivFin.symm v).1 ≠ (N.equivFin.symm w).1 := fun h => hvw (by simpa using h)
  generalize (N.equivFin.symm v).1 = s, (N.equivFin.symm w).1 = t at coeff_ne_zero_of_val_lem ⊢
  induction s <;> induction t <;> simp_all [matrixDef_26, eq_comm]
def cardDef_34 (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (R : ℕ) : Data2 M N.card where
  g v := matrixDef_26 (N.equivFin.symm v).1
  det v := by rw [det_ne_zero_lem_108]; exact one_ne_zero
  IsMatrixLePred24 := core_arithmetic_ne_lem_110 N
  z v := convex_measure_eq_lem_3002 R (z (N.equivFin.symm v).1)
  R _ := R
  int _ := convex_measure_eq_lem_1544 R _
variable [Infinite K]
def cardDef_78 (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (R : ℕ) (s : OnePoint K) : CoreArithmeticNs2402 M :=
  (cardDef_34 N z R).matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)
open Classical in
def IsInjInjEqZeroPred (Λ : ConvexMeasureNs412 K) (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (f : ℕ) : Data2 M (N.image (Λ.matrix_linear_exists_of_poly_lem f)).card :=
  cardDef_34 (N.image (Λ.matrix_linear_exists_of_poly_lem f)) (fun v => Λ.Q f • z (Λ.up f v)) (f * Λ.q ^ f)
def primeDef_116 (Λ : ConvexMeasureNs412 K) (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K) (f : ℕ) : CoreArithmeticNs2402 M :=
  (Λ.Q f)⁻¹ • (IsInjInjEqZeroPred Λ N z f).matrixLinearDef_38.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f s))
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
abbrev matrix_linear_exists_of_poly_lem (e : ℕ) : OnePoint K → OnePoint K := (ConvexMeasureNs412.convexMeasureDef_12 K p).matrix_linear_exists_of_poly_lem e
def convexMeasureDef_844 (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K) : CoreArithmeticNs2402 M :=
  haveI : Nonempty (CoreArithmeticNs2402 M) := ⟨0⟩
  limUnder atTop (primeDef_116 (ConvexMeasureNs412.convexMeasureDef_12 K p) N z s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem inj_zmod_prop_lem_2 [Algebra (ZMod p) K] :
    Function.Injective (OnePoint.map (algebraMap (ZMod p) K)) := fun a b h => by
  induction a <;> induction b <;> simp_all [(algebraMap (ZMod p) K).injective.eq_iff]
def linear_recurrence_le_lem [Algebra (ZMod p) K] : OnePoint (ZMod p) ↪ OnePoint K := ⟨OnePoint.map (algebraMap _ _), inj_zmod_prop_lem_2 p⟩

end ConvexMeasureNs2026
end PlacedTensorLiouville.MatrixLinearNs370
