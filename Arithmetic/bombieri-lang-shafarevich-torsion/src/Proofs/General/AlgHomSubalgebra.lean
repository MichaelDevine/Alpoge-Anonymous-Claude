import Proofs.IntermediateField.IntermediateFieldDerivationMatrix5
import Proofs.IntermediateField.IntermediateFieldPolyIdealMem
import Proofs.Derivation.DerivationMvpolyPoly7
set_option autoImplicit false

namespace aux_sym_7646.K

theorem aux_sym_10825.ex (o : AuxStruct310) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] (A : Subalgebra k E) (fg : A.FG)
    (fr : IsFractionRing A E) : ∃ 𝓛, aux_sym_10825.AuxStruct76 A 𝓛 := by
  have aux_sym_4494 := o.fld_1748 k E A fg
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : Module.Finite A (integralClosure A E) := aux_sym_4494
  have : IsNoetherianRing (integralClosure A E) := Algebra.FiniteType.isNoetherianRing A _
  have : IsFractionRing (integralClosure A E) E := integralClosure.isFractionRing_of_finite_extension E E
  refine ⟨{O | aux_sym_7646.B.AuxNs6806.aux_sym_9593 (integralClosure A E) O}, fun O h => ⟨⟨h.1, (aux_sym_7646.DerivationMvpolyNs28.aux_decl_367 A 0 (fun _ _ => isIntegral_zero) O h.2).1⟩,
    fun a ha => aux_sym_7646.B.AuxNs6806.aux_sym_9593.aux_sym_60 h (algebraMap A (integralClosure A E) ⟨a, ha⟩)⟩, fun f => ?_,
    fun δ hδ O h => (aux_sym_7646.DerivationMvpolyNs28.aux_decl_367 A δ (o.fld_2946 k E A fg δ hδ) O h.2).2, fun q hq O hO => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := integralClosure A E) f
    have aux_sym_3389 := nonZeroDivisors.ne_zero hb
    refine (aux_sym_7646.B.AuxNs6806.fin (K := E) aux_sym_3389).subset fun O h => ⟨h.1, fun h1 => h.2 ((h.1.2 _).2 ⟨a, b, h1, ?_⟩)⟩
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective (integralClosure A E) E)).2 aux_sym_3389)
  · exact aux_sym_7646.B.AuxNs6806.aux_sym_208 (R := A) O (fun r => hO r r.2)
      (aux_sym_7646.DerivationMvpolyNs28.aux_sym_5811 A fg aux_sym_4494 q fun _ _ _ => o.aux_sym_871 (integralClosure A E) E q fun O' aux_sym_3308 h => hq O' ⟨aux_sym_3308, h⟩)

theorem aux_lem_28987 : AuxStruct310 → AuxNs4657 → AuxStruct20 := fun o _ _ _ _ _ _ _ _ _ _ _ y μ F aux_sym_1032 => aux_sym_10825.aux_decl_21 o (aux_sym_10825.ex o) y μ F aux_sym_1032

end aux_sym_7646.K
