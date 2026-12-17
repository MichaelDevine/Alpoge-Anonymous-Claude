import Proofs.Scheme.SchemeIntermediateFieldNumberField9
import Proofs.MvPolynomial.MvpolySubmoduleIdeal2

noncomputable section

open MvPolynomial

namespace aux_sym_7646.B

theorem aux_lem_33001 : AlgHomStruct → auxDef_6631 := fun o N c d J _ => by
  obtain ⟨T, a, B, e, b, h⟩ := AuxNs335.aux_decl_21 o.toAuxStruct3.toAuxStruct206 N c d J
  have v : ∀ {A : Type} [CommRing A] (G : J → aux_sym_123 N A) (w : AuxNs335.U J N d), aux_sym_2921 G (rename (fun u => (u.1, u.2.1)) w) = AuxNs335.aux_sym_251 d G w := fun G w => eval₂_rename _ _ _ _
  refine ⟨⟨T.card, fun l => rename (fun u => (u.1, u.2.1)) (T.equivFin.symm l).1, fun L _ O G g => (a L O G g).trans (and_congr_right' ?_), B, e, b, fun l G R g r u x m n => ?_⟩⟩
  · simp only [v]
    exact T.equivFin.symm.surjective.exists
  rw [v]
  exact h _ G R g r u x m n

end aux_sym_7646.B
