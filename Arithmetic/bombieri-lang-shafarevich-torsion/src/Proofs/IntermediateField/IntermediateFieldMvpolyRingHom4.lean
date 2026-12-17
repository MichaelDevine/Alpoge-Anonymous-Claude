import Proofs.IntermediateField.IntermediateFieldMvpolyPolyNeZero3
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998
open MvPolynomial IntermediateField AuxNs
open aux_sym_10583 (aux_sym_138)
variable {κ : Type} [Field κ]

variable {Ω : Type} [Field Ω] [Algebra κ Ω]
theorem of_intermediate_field_lem_26 {O R : IntermediateField κ Ω} (lt : O < R) (aux_sym_9845 : ∀ a ∈ R, IsAlgebraic O a → a ∈ O)
    (aux_sym_5344 : ∀ a : Fin 3 → Ω, (∀ i, a i ∈ R) → ¬ AlgebraicIndependent κ a) {u w : Ω} (hu : u ∈ O) (hw : w ∈ O)
    (aux_sym_8463 : Transcendental κ u) : IsAlgebraic κ⟮u⟯ w := by
  by_contra t1
  refine lt.not_ge fun a ha => aux_sym_9845 a ha (by_contra fun t2 => ?_)
  have aux_sym_7635 : AlgebraicIndependent κ fun o : Option Unit => o.elim w fun _ => u :=
    AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 aux_sym_8463,
      fun h => t1 (IntermediateField.isAlgebraic_adjoin_iff.2 (by rwa [Set.range_const] at h))⟩
  have le : Algebra.adjoin κ (Set.range fun o : Option Unit => o.elim w fun _ => u) ≤ O.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨_ | _, rfl⟩; exacts [hw, hu])
  have aux_sym_4725 := (AlgebraicIndependent.option_iff (a := a)).2 ⟨aux_sym_7635, fun h => t2 (h.tower_top_of_subalgebra_le le)⟩
  refine aux_sym_5344 _ (fun i => ?_) (aux_sym_4725.comp ![none, some none, some (some ())] (by decide))
  fin_cases i
  exacts [ha, lt.le hw, lt.le hu]
theorem aux_lem_20028 {L : Type} [Field L] [Algebra κ L] (g : L →ₐ[κ] Ω) {u w : L} (h : IsAlgebraic κ⟮u⟯ w) : IsAlgebraic κ⟮g u⟯ (g w) := by
  have le : κ⟮u⟯ ≤ κ⟮g u⟯.comap g := adjoin_simple_le_iff.2 (mem_adjoin_simple_self κ (g u))
  exact h.ringHom_of_comp_eq ((g.toRingHom.comp (algebraMap κ⟮u⟯ L)).codRestrict κ⟮g u⟯ fun b => le b.2) g.toRingHom
    (RingHom.injective _) (RingHom.ext fun _ => rfl)

end aux_sym_10004.AuxNs3998
