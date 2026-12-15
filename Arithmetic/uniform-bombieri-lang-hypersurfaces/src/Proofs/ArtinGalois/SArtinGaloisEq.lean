import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.PolynomialRings.SPolynomialRingsLin
set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs1172.S
open Set IntermediateField
theorem artin_galois_eq_lem_5696 (val_iff_lem_160 : UniformBounds.IsValExistsPred78) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (matrix_linear_mem_lem_1406 : UniformBounds.MvpolyPolyStruct196) (sub : UniformBounds.IsMatrixLinearEqPred912) (mvpoly_poly_le_of_submodule_lem : UniformBounds.IsSurjExistsPred12) : UniformPoints2.S.IsPolynomialRingsEqPred236 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fg fr π ρ σ _ _ _ β i p η w w' top le n polynomial_rings_eq_lem_3548 sum_le_lem_288 _ gt
  have : IsScalarTower k (adjoin F (range w')) L := .of_algebraMap_eq fun _ => rfl
  exact exp_abs_eq_lem val_iff_lem_160 val_abs_ne_zero_lem_4 matrix_linear_mem_lem_1406 sub mvpoly_poly_le_of_submodule_lem fg fr top (fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))) (UniformBounds.PolynomialRingsNs176.gen w')
    (fun O u m h o => IsSubmoduleIffPred u m β (fun l => h (i (some o) l)) (fun l => h (i none l)) n) polynomial_rings_eq_lem_3548 (fun q => sum_le_lem_288 (q.map' (f := (adjoin F (range w')).val) Subtype.val_injective)) gt
end UniformPoints2.ArtinGaloisNs1172.S
