import Proofs.ArtinGalois.BMvpolyPolyStruct108
set_option autoImplicit false

namespace PolynomialRingsNs1172.B.PolynomialRingsNs1214
open MvPolynomial ArtinGaloisNs2890 Arithmetic2.V.EffectiveForm
open Fintype (card)

theorem core_arithmetic_eq_lem_22754 {σ τ F : Type} [CommRing F] {e : ℕ} {s : σ → F} {t : τ → F} (f : σ → τ) (i : Function.Injective f) (k : ∀ a, t (f a) = s a) :
    Exceptional e s → Exceptional e t := fun ⟨H, a, b, c⟩ =>
  ⟨rename f H, (map_ne_zero_iff _ (rename_injective f i)).2 a, (matrixLinearDef_486 σ τ e e H H).2.2.2.2.2.2.2.2.2.1 b f, by
    rw [aeval_rename, show t ∘ f = s from funext k, c]⟩

end PolynomialRingsNs1172.B.PolynomialRingsNs1214
