import Proofs.CoreArithmetic.KCoreArithmeticStruct478
import Proofs.PolynomialRings.PolynomialRingsNs1102AbelianHeightsLe
set_option autoImplicit false

namespace ProjectiveVarieties.K
open Set IntermediateField PolynomialRingsNs1102

theorem ArtinGaloisNs1584 : CoreArithmeticStruct478 → WittSubspaceNs54 := fun o k E _ _ _ _ n r z D η f l _ h => by
  have := fg_top_iff.1 f.fg
  have : CharZero (IsAbelianHeightsLePred24 η) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have d := fun S y => ((o.val_fld_4424 (IsAbelianHeightsLePred24 η) E).1 S y).1
  obtain ⟨y, t⟩ := matrix_linear_eq_of_mvpoly_poly_lem η f.tb l (fun g => (h g).elim fun P u => flat η u.1 u.2) d
  obtain ⟨D', u, -⟩ := (o.matrixLinearDef_1116 (IsAbelianHeightsLePred24 η) E (fg_top_iff.2 (.of_comp k _ E)) (Fin r) y t).1
  exact ⟨IsAbelianHeightsLePred24 η, y, D', fun _ m => m, fg_top_iff.2 (core_arithmetic_prop_lem_12 _ f.tb), fun a m => mem_bot.2 ⟨⟨a, fun i => d ∅ a (m.tower_top _) (supp_coeff_eq_lem_16 η i) fun _ => False.elim⟩, rfl⟩, u⟩

end ProjectiveVarieties.K
