import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation3
set_option autoImplicit false

namespace AuxNs3482.B.AuxNs3579
open MvPolynomial aux_sym_10004 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

theorem aux_sym_9758 {σ τ F : Type} [CommRing F] {e : ℕ} {s : σ → F} {t : τ → F} (f : σ → τ) (i : Function.Injective f) (k : ∀ a, t (f a) = s a) :
    aux_sym_6190 e s → aux_sym_6190 e t := fun ⟨H, a, b, c⟩ =>
  ⟨rename f H, (map_ne_zero_iff _ (rename_injective f i)).2 a, (aux_sym_3452 σ τ e e H H).2.2.2.2.2.2.2.2.2.1 b f, by
    rw [aeval_rename, show t ∘ f = s from funext k, c]⟩

end AuxNs3482.B.AuxNs3579
