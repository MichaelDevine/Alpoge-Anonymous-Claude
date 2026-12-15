module
public import Proofs.PolynomialRings.CoreArithmeticNs758PolynomialRings

public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 Matrix

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]

private theorem matrix_det_eq_lem_214 (π : ConvexMeasureNs1584 F B) (E : Fin g → F.val_fld_2828) :
    algebraMap R K (F.minor E) = F.volume * (of fun i j => F.val_fld_3646 (E i) j).det := by
  rw [IsScalarTower.algebraMap_apply R B K, ← π.polynomial_rings_eq_lem_3164, π.prop_fld_930.matrix_det_eq_fld,
    π.matrix_det_val_iff_lem_2, π.prop_fld_2108]

theorem matrix_eq_lem_1790 : PolynomialRingsStruct76 := by
  intro R K _ _ _ g F B _ _ _ _ π
  refine ⟨fun E => ?_, fun E j f => ?_⟩
  · have h : F.scale.mapMatrix (of fun i j => F.val_fld_3646 (E i) j) =
        (2 ^ F.val_fld_4926 : K) • of fun i j => F.val_fld_3646 (E i) j := by
      ext i j
      simp [F.prop_fld_432]
    rw [matrix_det_eq_lem_214 π, map_mul, RingHom.map_det, F.prop_fld_422, h, det_smul,
      Fintype.card_fin, pow_add, pow_mul]
    ring
  · simp_rw [π.prop_fld_930.matrix_det_deriv_eq_lem_20, π.deriv_eq, π.matrix_det_val_iff_lem_2, π.prop_fld_2108]
    have h : F.scale.mapMatrix ((of fun i j => F.val_fld_3646 (E i) j).updateRow j
        fun l => F.deriv l f) = of fun i l => (if i = j then 1 else 2 ^ F.val_fld_4926) *
          ((of fun i j => F.val_fld_3646 (E i) j).updateRow j fun l => F.deriv l (F.scale f)) i l := by
      ext i l
      by_cases hi : i = j <;> simp [updateRow_apply, hi, F.prop_fld_432, F.deriv_eq_fld_2]
    rw [map_mul, RingHom.map_det, F.prop_fld_422, h, det_mul_column]
    cases g with
    | zero => exact j.elim0
    | succ g =>
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.succAbove_ne, pow_add, pow_mul]
      ring

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
