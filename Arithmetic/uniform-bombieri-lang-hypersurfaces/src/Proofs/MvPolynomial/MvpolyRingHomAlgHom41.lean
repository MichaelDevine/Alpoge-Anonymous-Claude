import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.MvPolynomial.MvpolyPolyIdealLe4

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs4817.S
open MvPolynomial Set

theorem aux_sym_6154 (iso : AuxNs2186.S.auxDef_388) : AuxNs2186.S.mvpolyCardEvalDef := by
  intro k _ _ _ ι _ δ T h
  classical
  refine ⟨_, (encard_image_le _ _).trans ?_, aux_sym_5928 T, ?_⟩
  · obtain ⟨Ω, _, _, _, t, ht⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω) (t : ι → Ω), AlgebraicIndependent k t := ⟨_, _, _, inferInstance, _, aux_sym_294⟩
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
    choose T' a b using fun I : Set ι => aux_sym_2835 T I t h
    refine (encard_le_encard fun p m => ?_).trans ((aux_sym_4293 Finset.univ _ _ fun I : Set ι =>
      (encard_image_le (fun x : ι → Ω => RingHom.ker (aeval x : MvPolynomial ι k →ₐ[k] Ω)) _).trans (iso Ω ι (δ + 1) (T' I) (a I))).trans_eq ?_)
    · obtain ⟨I, x, e, q⟩ := aux_sym_7325 ht m
      refine mem_iUnion₂.2 ⟨I, Finset.mem_univ I, x, ?_, e.symm⟩
      rw [b I]
      exact q
    · rw [Finset.card_univ, Fintype.card_set, ← Nat.cast_mul, ← mul_pow]
      rfl
  · rintro _ ⟨p, m, rfl⟩
    have := m.1.1
    refine ⟨⟨p, Set.ext fun x => ⟨fun a => ⟨trivial, a⟩, fun a => a.2⟩⟩, nonempty_iff_ne_empty.2 fun e => this.one_notMem ((aux_lem_28347 p 1).1 (by simp [e])), fun A B z => ?_⟩
    exact (this.mem_or_mem ((aux_lem_28347 p _).1 z)).imp (aux_lem_28347 p A).2 (aux_lem_28347 p B).2
end AuxNs2186.AuxNs4817.S
