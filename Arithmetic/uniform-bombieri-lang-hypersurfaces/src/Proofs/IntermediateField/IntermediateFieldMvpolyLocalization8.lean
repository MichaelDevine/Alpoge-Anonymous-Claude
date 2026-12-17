import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly121
set_option autoImplicit false
namespace AuxNs2186.AuxNs5387.S
open MvPolynomial

theorem aux_sym_369 (aux_sym_7930 : AuxNs2186.S.mvpolyFinrankCardDef) (aux_sym_9531 : AuxNs2186.auxDef_4192) : AuxNs2186.S.auxDef_388 := by
  intro k _ _ _ ι _ δ T d
  have e : ∀ g : MvPolynomial ι k, aeval (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g = algebraMap _ _ g := fun g =>
    (aeval_algebraMap_apply _ X g).trans (congrArg _ (aeval_X_left_apply g))
  refine aux_decl_160 fun P h => aux_decl_21 (K := FractionRing (MvPolynomial ι k)) (fun g a b => ?_) (fun T => (aux_sym_9531 k _ T fun t => algebraMap _ _ t.1).imp fun _ a => a.2.imp fun _ b =>
    ⟨b.1, b.2.1, b.2.2.2⟩) d P fun x m => h m
  have := aux_sym_7930 k _ ι (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g δ (eq_top_iff.2 fun z _ => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨p, q, by rw [e, e]⟩) a
  rw [funext fun i => e (g i)] at this
  exact this b
end AuxNs2186.AuxNs5387.S
