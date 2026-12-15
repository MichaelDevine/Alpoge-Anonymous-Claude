import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.ArtinGalois.YMatrixLinearMvpoly
import Proofs.ArtinGalois.ArtinGaloisNs2750ArtinGaloisLe
set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs510.Y
open UniformPoints2.W
theorem polynomial_rings_eq_lem_72 (polynomial_rings_iff_lem_290 : UniformPoints2.Y.IsPolynomialRingsExistsPred364) (polynomial_rings_eq_lem_6904 : UniformPoints2.Y.IsNcardAbsExistsPred24) (sub : UniformBounds.IsMatrixLinearEqPred912) : UniformPoints2.Y.IsPolynomialRingsEqPred130 := fun va wp => by
  obtain ⟨C, c, hC⟩ := polynomial_rings_iff_lem_290 va wp
  obtain ⟨D, d, hD⟩ := polynomial_rings_eq_lem_6904
  have key : UniformPoints2.PointBounds.Uniformly fun B K X => ∃ a b, a * b + a + b ≤ B ∧ ConvexMeasureNs1758 a b (UniformBounds.GeneralPosition.points_2 K X) X := fun k _ _ _ σ N l t i K r X x => by
    have m := Nat.mul_le_mul_right σ l
    have s : AbelianHeightsNs314 21 2 σ (σ * σ + σ) := .add (.mul .coreArithmeticDef_56 .coreArithmeticDef_56) .coreArithmeticDef_56
    have a := AbelianHeightsNs314.matrix_linear_exists_lem_20 (c _) s
    have b := AbelianHeightsNs314.matrix_linear_exists_lem_20 (d _) (AbelianHeightsNs314.add a s.mono)
    exact ⟨_, _, (AbelianHeightsNs314.add (j := 1000200) (.add (.mul a.mono b.mono) a.mono) b.mono).trans (matrix_linear_prop_of_mvpoly_poly_lem_14 (by omega) (by omega)), push (fun _ _ _ _ _ _ j g => UniformBounds.ArtinGaloisNs2750.finrank_det_le_of_submodule_matrix_lem sub j g) K r x
      (fun Y y => hC _ k _ (by omega) t i Y (mvpoly_poly_tot_deg_exists_lem_46 y (by omega))) fun Z z f => (hD _ k _ (by omega) Z (mvpoly_poly_tot_deg_exists_lem_46 z (by omega))).2 N (by omega) f⟩
  refine ⟨fun k _ _ _ σ N l t i K r X x g => ?_, fun k _ _ _ σ N l t i K r X x => ?_, fun k _ _ _ σ N l t i K r X x g => ?_⟩ <;> obtain ⟨a, b, e, h⟩ := key k σ N l t i K r X x
  · exact (core_arithmetic_exists_lem_36 h g).imp fun _ p => ⟨p.1.trans (le_trans (by omega) e), p.2⟩
  · exact h.imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (le_trans (by omega) e)), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, mvpoly_poly_tot_deg_exists_lem_46 (p.2.2 Z z).2.1 (le_trans (by omega) e), (p.2.2 Z z).2.2⟩⟩
  · exact (count_2 h g).trans (Nat.cast_le.2 (le_trans (by omega) e))
end UniformPoints2.CoreArithmeticNs510.Y
