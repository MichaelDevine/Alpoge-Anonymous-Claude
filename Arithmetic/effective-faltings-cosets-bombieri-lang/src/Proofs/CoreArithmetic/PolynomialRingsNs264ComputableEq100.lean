import Proofs.AbelianHeights.PolynomialRingsNs264AbelianHeights636
import Proofs.CoreArithmetic.AbelianHeightsStateNsComputableEq818

namespace Arithmetic2.PolynomialRingsNs264

open AbelianHeightsStateNs.ComputableBounds

theorem computable_eq_lem_100 : Computable abelianHeightsDef_636 :=
  (computable₂_ack.comp (Computable.const 12)
    (computable_eq_lem_818 Computable.id (Computable.const 5))).of_eq fun _ => rfl

theorem computable_eq_lem_1286 : Computable₂ fun g d : ℕ => abelianHeightsDef_636 (g + d) :=
  (computable_eq_lem_100.comp
    (Primrec.nat_add.to_comp : Computable₂ fun a b : ℕ => a + b)).of_eq fun _ => rfl

theorem computable_eq_lem_594 : Computable abelianHeightsDef_576 :=
  (computable_eq_lem_1218 Computable.id (computable_eq_lem_248 computable_eq_lem_100)).of_eq fun _ => rfl

theorem computable_eq_lem_684 : Computable₂ mvpolyPolyDef_1250 :=
  (computable_eq_lem_1218 Computable.fst
    ((computable_prop_lem_118 computable_eq_lem_100 computable_eq_lem_1286).comp
      Computable.fst Computable.snd)).of_eq fun _ => rfl

end Arithmetic2.PolynomialRingsNs264
