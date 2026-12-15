import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.ArtinGalois.SMatrixMatrix250
set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs2448.S
open MvPolynomial

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 (core_arithmetic_eq_lem_18338 : UniformPoints2.S.IsMvpolyPolyFinrankLePred6) (core_arithmetic_eq_lem_22208 : UniformPoints2.IsPolynomialRingsExistsPred142) : UniformPoints2.S.CardStruct2 := by
  intro k _ _ _ ι _ δ T d
  have e : ∀ g : MvPolynomial ι k, aeval (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g = algebraMap _ _ g := fun g =>
    (aeval_algebraMap_apply _ X g).trans (congrArg _ (aeval_X_left_apply g))
  refine IsTensorLiouvilleLtPred2 fun P h => ideal_exists_of_prime_lem (K := FractionRing (MvPolynomial ι k)) (fun g a b => ?_) (fun T => (core_arithmetic_eq_lem_22208 k _ T fun t => algebraMap _ _ t.1).imp fun _ a => a.2.imp fun _ b =>
    ⟨b.1, b.2.1, b.2.2.2⟩) d P fun x m => h m
  have := core_arithmetic_eq_lem_18338 k _ ι (algebraMap _ (FractionRing (MvPolynomial ι k)) ∘ X) g δ (eq_top_iff.2 fun z _ => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
    exact (IntermediateField.mem_adjoin_range_iff _ _ _).2 ⟨p, q, by rw [e, e]⟩) a
  rw [funext fun i => e (g i)] at this
  exact this b
end UniformPoints2.ArtinGaloisNs2448.S
