import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.MvPolynomial.MvpolySubmoduleIdeal7

set_option autoImplicit false
namespace aux_sym_7646.B
theorem aux_lem_23945 : AlgHomStruct → auxDef_10629 → algHomDef_204 → algHomDef_28 := by
  intro o aux_sym_8265 pb N n d A E J _ _ _ _ _ _ _ G hG
  have : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  obtain ⟨u, u0, hu⟩ := o.fld_2736 N n d 0 0 A E J G hG
  by_cases c : auxDef_2101 n d 0 0 (aux_sym_10091 (algebraMap A E) G) → (aux_decl_279 (gen (aux_sym_10091 (algebraMap E (AlgebraicClosure E)) (aux_sym_10091 (algebraMap A E) G)))).IsPrime
  · exact ⟨u, u0, fun L _ φ p _ g => ⟨hu L φ p g.1, pb N n d E J _ (hu L φ p g.1) (c (hu L φ p g.1))⟩⟩
  obtain ⟨f, aux_sym_10535⟩ := Classical.not_imp.1 c
  obtain ⟨f1, f2, -⟩ := ((o.gen N E J _).2.2.2 _ (algebraMap E (AlgebraicClosure E))).2.2.2 n d 0 0 f
  obtain ⟨v, v0, aux_sym_6589⟩ := aux_sym_7910.aux_sym_1167 (aux_sym_7910.of_ring_hom_eval_lem ((o.gen N _ J _).2.1 (fun _ => d) f1).2.1
    (fun q h => o.radical N _ _ J _ f2 q _ (RingHom.id _) h) aux_sym_10535)
  refine ⟨v, v0, fun L _ φ p _ g => ?_⟩
  obtain ⟨g1, R, _, _, x, g2, -, aux_sym_8244, -⟩ := g
  obtain ⟨⟨R', _, _, j, l⟩, k⟩ := (aux_sym_8265 N d L R J _ x g1.1 g2).2.2.2 _ (algebraMap L (AlgebraicClosure L))
  exact (aux_sym_7910.aux_lem_440 (k R' j aux_sym_8244 l).1.1.2 (aux_sym_6589 L φ p)).elim
end aux_sym_7646.B
