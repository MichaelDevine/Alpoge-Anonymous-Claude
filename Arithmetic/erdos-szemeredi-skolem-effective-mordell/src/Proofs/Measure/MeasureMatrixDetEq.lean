module
public import Proofs.MvPolynomial.MvpolyMatrixDet12

public section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 Matrix

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]

private theorem det_alg_hom_lem (π : AuxNs4935 F B) (E : Fin g → F.fld_1262) :
    algebraMap R K (F.minor E) = F.volume * (of fun i j => F.fld_1612 (E i) j).det := by
  rw [IsScalarTower.algebraMap_apply R B K, ← π.aux_sym_4906, π.fld_1200.alg_hom_fld_9,
    π.aux_sym_3572, π.fld_2633]

theorem aux_lem_19521 : auxDef_1866 := by
  intro R K _ _ _ g F B _ _ _ _ π
  refine ⟨fun E => ?_, fun E j f => ?_⟩
  · have h : F.scale.mapMatrix (of fun i j => F.fld_1612 (E i) j) =
        (2 ^ F.fld_2171 : K) • of fun i j => F.fld_1612 (E i) j := by
      ext i j
      simp [F.fld_593]
    rw [det_alg_hom_lem π, map_mul, RingHom.map_det, F.measure_fld, h, det_smul,
      Fintype.card_fin, pow_add, pow_mul]
    ring
  · simp_rw [π.fld_1200.measure_matrix_lem_2, π.deriv_eq, π.aux_sym_3572, π.fld_2633]
    have h : F.scale.mapMatrix ((of fun i j => F.fld_1612 (E i) j).updateRow j
        fun l => F.deriv l f) = of fun i l => (if i = j then 1 else 2 ^ F.fld_2171) *
          ((of fun i j => F.fld_1612 (E i) j).updateRow j fun l => F.deriv l (F.scale f)) i l := by
      ext i l
      by_cases hi : i = j <;> simp [updateRow_apply, hi, F.fld_593, F.deriv_fld]
    rw [map_mul, RingHom.map_det, F.measure_fld, h, det_mul_column]
    cases g with
    | zero => exact j.elim0
    | succ g =>
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.succAbove_ne, pow_add, pow_mul]
      ring

end aux_sym_5167.aux_sym_6953.AuxNs1443
