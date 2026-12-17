import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLt
import Proofs.IntermediateField.IntermediateFieldMvpolySubmoduleIff3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583.aux_sym_8426
open MvPolynomial IntermediateField aux_sym_10725
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {O V : ValuationSubring Ω} {E : IntermediateField k Ω} {m : ℕ}

theorem of_intermediate_field_mvpoly_lem_2 {O' : ValuationSubring Ω} {E' : IntermediateField k Ω} (hle : E ≤ E') (hO : Over k O)
    (G : Finset (MvPolynomial ι Ω)) (hG : aux_sym_1916 G ⊆ E) {x : ι → Ω} (h0 : ∀ g ∈ G, eval x g = 0)
    (hd : auxDef_3593 G {P | aux_sym_2554 P E ∧ eval x P = 0})
    (hc : ∀ a ∈ Algebra.adjoin k (aux_sym_1916 G), a ∈ O ∧ a ∈ O' ∧ (O.valuation a < 1 ↔ O'.valuation a < 1))
    {h : MvPolynomial ι k} (H : aux_sym_10258 E' O' x m h) : aux_sym_10258 E O x m h := by
  obtain ⟨V, ⟨h1, h2, w, h3⟩, h4⟩ := H
  have hR : ∀ r ∈ Algebra.adjoin k (aux_sym_1916 G), r ∈ E' := fun r hr => hle ((Algebra.adjoin_le hG : _ ≤ E.toSubalgebra) hr)
  refine of_mvpoly_coeff_lem_7 hO x w h fun j Q P a1 a2 a3 aux_sym_6438 aux_sym_6135 => ?_
  let A : Subring Ω := E.toSubring ⊓ O.toSubring
  let c : k →+* A := (algebraMap k Ω).codRestrict A fun a => ⟨E.algebraMap_mem a, hO a⟩
  have hA : aux_sym_2554 (MvPolynomial.map (algebraMap k Ω) h ^ j * bind₁ (fun i => MvPolynomial.map (algebraMap k Ω) (w i)) Q - P)
      A := fun α => by
    obtain ⟨Q, rfl⟩ := aux_lem_12589 A.subtype Q fun α => ⟨⟨_, a1 α, a2 α⟩, rfl⟩
    have e : ∀ T : MvPolynomial ι k, MvPolynomial.map (algebraMap k Ω) T =
      MvPolynomial.map A.subtype (MvPolynomial.map c T) := fun T => (MvPolynomial.map_map c A.subtype T).symm
    simp only [e]
    rw [← map_bind₁, ← map_pow, ← map_mul, coeff_sub, coeff_map]
    exact sub_mem (Subtype.property _) ⟨a3 α, (O.valuation_le_one_iff _).1 (aux_sym_6438 α).le⟩
  obtain ⟨a, aux_sym_8407, aux_sym_6691⟩ := hd A (fun r hr => ⟨hG hr, (hc r (Algebra.subset_adjoin hr)).1⟩) _ ⟨fun α => (hA α).1, by
    rw [map_sub, map_mul, map_pow, eval_eq_of_mvpoly_lem_5, ← aux_sym_6135, sub_eq_zero, ← funext fun a => eval_eq_of_mvpoly_lem_5 x (w a)]
    exact congrArg _ (eval₂Hom_bind₁ _ _ _ _)⟩ hA
  exact coeff_lt_of_mvpoly_alg_hom_lem G (fun r hr => hle (hG hr)) (fun r hr => ⟨(hc r hr).1, (h1 r (hR r hr)).2 (hc r hr).2.1,
    (hc r hr).2.2.trans (aux_sym_59 h1 (hR r hr)).symm⟩) h2 h0 h3 h4 j Q P a a2 aux_sym_6438 (fun g α => (aux_sym_8407 g α).2) aux_sym_6691

end
end aux_sym_10583.aux_sym_8426
