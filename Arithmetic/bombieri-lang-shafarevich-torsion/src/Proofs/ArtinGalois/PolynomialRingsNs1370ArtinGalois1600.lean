import Proofs.PolynomialRings.PolynomialRingsNs1370PolynomialRingsExists
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370
open MvPolynomial IntermediateField PolynomialRingsNs
open ArtinGaloisNs3042 (linear_recurrence_le_lem)
variable {κ : Type} [Field κ]

variable {Ω : Type} [Field Ω] [Algebra κ Ω]
theorem artin_galois_prop_lem_1600 {O R : IntermediateField κ Ω} (lt : O < R) (tac_step_34 : ∀ a ∈ R, IsAlgebraic O a → a ∈ O)
    (mvpolyPolyDef_720 : ∀ a : Fin 3 → Ω, (∀ i, a i ∈ R) → ¬ AlgebraicIndependent κ a) {u w : Ω} (hu : u ∈ O) (hw : w ∈ O)
    (core_arithmetic_eq_lem_19620 : Transcendental κ u) : IsAlgebraic κ⟮u⟯ w := by
  by_contra t1
  refine lt.not_ge fun a ha => tac_step_34 a ha (by_contra fun t2 => ?_)
  have core_arithmetic_le_lem_4728 : AlgebraicIndependent κ fun o : Option Unit => o.elim w fun _ => u :=
    AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_unique_type_iff.2 core_arithmetic_eq_lem_19620,
      fun h => t1 (IntermediateField.isAlgebraic_adjoin_iff.2 (by rwa [Set.range_const] at h))⟩
  have le : Algebra.adjoin κ (Set.range fun o : Option Unit => o.elim w fun _ => u) ≤ O.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨_ | _, rfl⟩; exacts [hw, hu])
  have core_arithmetic_le_lem_2850 := (AlgebraicIndependent.option_iff (a := a)).2 ⟨core_arithmetic_le_lem_4728, fun h => t2 (h.tower_top_of_subalgebra_le le)⟩
  refine mvpolyPolyDef_720 _ (fun i => ?_) (core_arithmetic_le_lem_2850.comp ![none, some none, some (some ())] (by decide))
  fin_cases i
  exacts [ha, lt.le hw, lt.le hu]
theorem schemes_curves_iff_lem_152 {L : Type} [Field L] [Algebra κ L] (g : L →ₐ[κ] Ω) {u w : L} (h : IsAlgebraic κ⟮u⟯ w) : IsAlgebraic κ⟮g u⟯ (g w) := by
  have le : κ⟮u⟯ ≤ κ⟮g u⟯.comap g := adjoin_simple_le_iff.2 (mem_adjoin_simple_self κ (g u))
  exact h.ringHom_of_comp_eq ((g.toRingHom.comp (algebraMap κ⟮u⟯ L)).codRestrict κ⟮g u⟯ fun b => le b.2) g.toRingHom
    (RingHom.injective _) (RingHom.ext fun _ => rfl)

end ArtinGaloisNs2890.PolynomialRingsNs1370
