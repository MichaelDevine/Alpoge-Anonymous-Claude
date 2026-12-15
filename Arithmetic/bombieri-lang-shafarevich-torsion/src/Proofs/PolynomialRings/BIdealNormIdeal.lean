import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.ArtinGalois.MatrixLinearNs2380Ext
import Proofs.AbelianHeights.MatrixLinearNs1178MatrixLinearLe
set_option autoImplicit false
namespace ProjectiveVarieties.B
open MvPolynomial
theorem ideal_norm_ideal_card_ne_zero_lem : PolynomialRingsStruct298 → IsDiscrFinrankAbsExistsPred26 → IsPrimeSpectrumIdealNormIdealExistsPred54 → BirationalCase.Szpiro := by
  intro o polynomial_rings_eq_lem_2166 convexMeasureDef_662 N n d r
  obtain ⟨a, D, convexMeasureDef_662⟩ := convexMeasureDef_662 N n d r
  obtain ⟨c, polynomial_rings_eq_lem_2166⟩ := polynomial_rings_eq_lem_2166 N n D a r
  refine ⟨c + c * (3 * (c * (a + 1))), fun K _ _ e S I tac_step_4 => ?_⟩
  obtain ⟨g, t, G, t0, l, s, gt, off⟩ := convexMeasureDef_662 K e S I tac_step_4
  obtain ⟨L, R, _, _, _, _, _, x, u, χ, f, polynomial_rings_eq_lem_4404, top, n0, z, dg, sz⟩ := polynomial_rings_eq_lem_2166 K e _ G (Nat.mul_pos t0 (Finset.prod_pos fun w _ => MatrixLinearNs1178.nat_deg_exists_lem_2 w)) gt off
  have artin_galois_prop_of_ideal_lem_22 : BirationalCase.IsFunctionField (IsAbsExistsPred10 (gen (complexAnalyticDef_134 (algebraMap K L) G))) x := ⟨polynomial_rings_eq_lem_4404.1.2, polynomial_rings_eq_lem_4404.2⟩
  rw [((o.gen N K _ G).2.2.2 L _).1, (o.field N K L _).2.1, s, (o.move N K I g).2.2.2.2.2.1] at artin_galois_prop_of_ideal_lem_22
  exact ⟨L, R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, u, χ, f.trans (Nat.le_add_right _ _), MatrixLinearNs2380.matrix_linear_eq_lem_120 o.move artin_galois_prop_of_ideal_lem_22, top, n0, z, dg.trans (Nat.le_add_right _ _),
    fun α => (MatrixLinearNs1178.matrix_linear_le_lem_4 o.val_fld_6696 (sz α)).trans (MatrixLinearNs1178.abelian_heights_le_lem_14 S t0 Module.finrank_pos f l)⟩
end ProjectiveVarieties.B
