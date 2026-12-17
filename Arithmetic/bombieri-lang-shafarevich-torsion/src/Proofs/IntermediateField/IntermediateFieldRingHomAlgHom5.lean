import Proofs.Convex.ConvexGaloisIntermediateField
set_option autoImplicit false

noncomputable section

open IntermediateField Cardinal

namespace aux_sym_4033

namespace IntermediateFieldRingHomNs

theorem aux_sym_1139 (up : auxDef_4648) {A B : Type} [Field A] [CharZero A] [Field B] (e : A →+* B) (s : Function.Surjective e)
    (h : AuxNs193 A) : AuxNs193 B := by
  let _ := e.toAlgebra
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) s
  exact up A B h

def aux_sym_8530 (K : Type) [Field K] : Prop := AuxNs193 K ∧ Countable K ∧ Nonempty (K →+* ℂ)

theorem aux_sym_302 (up : auxDef_4648) (st : complexDef_79) (k E : Type) [Field k] [Field E] [Algebra k E] (x : E) (h : aux_sym_8530 k) :
    aux_sym_8530 k⟮x⟯ := by
  obtain ⟨aux_sym_10448, co, ⟨φ⟩⟩ := h
  let _ := φ.toAlgebra
  have : CharZero k := φ.charZero
  have c : Countable k⟮x⟯ := by
    rw [← mk_le_aleph0_iff]
    refine (cardinalMk_adjoin_le k {x}).trans (sup_le (sup_le (mk_le_aleph0_iff.2 co) ?_) le_rfl)
    exact mk_le_aleph0_iff.2 (Set.countable_singleton x)
  by_cases a : IsAlgebraic k x
  · have := adjoin.finiteDimensional a.isIntegral
    exact ⟨up k k⟮x⟯ aux_sym_10448, c, ⟨(IsAlgClosed.lift : k⟮x⟯ →ₐ[k] ℂ).toRingHom⟩⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, Transcendental k z := by
      by_contra n
      refine not_countable_complex ((Algebraic.countable k ℂ).mono fun z _ => ?_)
      by_contra m
      exact n ⟨z, m⟩
    let e := RatFunc.algEquivOfTranscendental x a
    let f := RatFunc.algEquivOfTranscendental z hz
    exact ⟨aux_sym_1139 up e.toAlgHom.toRingHom e.surjective (st k aux_sym_10448), c,
      ⟨(k⟮z⟯.val.comp (f.toAlgHom.comp e.symm.toAlgHom)).toRingHom⟩⟩

end IntermediateFieldRingHomNs

theorem aux_lem_20284 : auxDef_2517 → auxDef_4648 → complexDef_79 → intermediateFieldDef_67 := by
  intro q up st K _ _ fg
  have h : IntermediateFieldRingHomNs.aux_sym_8530 (⊤ : IntermediateField ℚ K) := by
    refine induction_on_adjoin_fg (fun L : IntermediateField ℚ K => IntermediateFieldRingHomNs.aux_sym_8530 L) ?_ (fun L x h => IntermediateFieldRingHomNs.aux_sym_302 up st L K x h) ⊤ fg
    let e := (botEquiv ℚ K).symm
    exact ⟨IntermediateFieldRingHomNs.aux_sym_1139 up e.toAlgHom.toRingHom e.surjective q, e.surjective.countable,
      ⟨(algebraMap ℚ ℂ).comp e.symm.toAlgHom.toRingHom⟩⟩
  exact IntermediateFieldRingHomNs.aux_sym_1139 up (⊤ : IntermediateField ℚ K).val.toRingHom (fun x => ⟨⟨x, trivial⟩, rfl⟩) h.1

end aux_sym_4033
