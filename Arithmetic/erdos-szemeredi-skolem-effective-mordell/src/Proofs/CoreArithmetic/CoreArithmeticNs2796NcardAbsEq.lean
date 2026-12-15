import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.PolynomialRings.PolynomialRingsNs2200ConvexMeasureMem
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

open ArtinGaloisNs790 SchemesCurvesNs36 CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M L : AlgClosureLoc10} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}

theorem ncard_abs_eq_zero_lem_18 {N g : ℕ} (MatrixLinearNs996 : N ≠ 0) : {y : PolynomialRingsStruct384 (Fin g) ⧸ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g) | N • y = 0}.Finite ∧
    {y : PolynomialRingsStruct384 (Fin g) ⧸ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : PolynomialRingsStruct384 (Fin g) ⧸ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g) | N • y = 0} ⊆
      Set.range fun b : MatrixLinearNs1568 (Fin g) N => (polynomialRingsDef_1072 b : PolynomialRingsStruct384 (Fin g) ⧸ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 MatrixLinearNs996 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
