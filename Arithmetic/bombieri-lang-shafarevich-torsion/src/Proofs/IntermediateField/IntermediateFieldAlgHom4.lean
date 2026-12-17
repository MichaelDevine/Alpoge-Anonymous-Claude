import Proofs.General.AuxDefs2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly47
set_option autoImplicit false

namespace aux_sym_7646.K
open Set IntermediateField IntermediateFieldDerivationNs27

theorem AuxNs3560 : AuxStruct310 → AuxNs340 := fun o k E _ _ _ _ n r z D η f l _ h => by
  have := fg_top_iff.1 f.fg
  have : CharZero (aux_sym_2745 η) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have d := fun S y => ((o.aux_sym_7306 (aux_sym_2745 η) E).1 S y).1
  obtain ⟨y, t⟩ := aux_decl_33 η f.tb l (fun g => (h g).elim fun P u => flat η u.1 u.2) d
  obtain ⟨D', u, -⟩ := (o.aux_sym_7649 (aux_sym_2745 η) E (fg_top_iff.2 (.of_comp k _ E)) (Fin r) y t).1
  exact ⟨aux_sym_2745 η, y, D', fun _ m => m, fg_top_iff.2 (aux_sym_60 _ f.tb), fun a m => mem_bot.2 ⟨⟨a, fun i => d ∅ a (m.tower_top _) (aux_sym_7769 η i) fun _ => False.elim⟩, rfl⟩, u⟩

end aux_sym_7646.K
