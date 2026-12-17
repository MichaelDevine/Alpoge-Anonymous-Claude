import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_eq_of_finset_lem_2 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    ∃ V : Kˣ →* Multiplicative (S → ℤ), ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {x}) p.1 : ℤ) := by
  classical
  let w : S → IsDedekindDomain.HeightOneSpectrum (𝓞 K) := fun p =>
    ⟨p.1, (hS p.1 p.2).isPrime,
      Ring.ne_bot_of_isMaximal_of_not_isField (hS p.1 p.2) (RingOfIntegers.not_isField K)⟩
  have aux_sym_2720 : ∀ u : Kˣ, FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (u : K) ≠ 0 := fun u =>
    FractionalIdeal.spanSingleton_eq_zero_iff.not.mpr u.ne_zero
  refine ⟨MonoidHom.mk' (fun u : Kˣ => Multiplicative.ofAdd (fun p : S =>
      FractionalIdeal.count K (w p) (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
        (u : K)))) ?_, ?_⟩
  · intro a b
    apply Multiplicative.toAdd.injective
    funext p
    simp only [Units.val_mul, toAdd_ofAdd, toAdd_mul, Pi.add_apply]
    rw [← FractionalIdeal.spanSingleton_mul_spanSingleton,
      FractionalIdeal.count_mul K (w p) (aux_sym_2720 a) (aux_sym_2720 b)]
  · intro x u h_step_54074 p
    have hx : x ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by rw [h_step_54074]; simp)
    have aux_sym_5952 : Ideal.span {x} ≠ 0 := by
      rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact hx
    rw [MonoidHom.mk'_apply, toAdd_ofAdd]
    rw [h_step_54074, ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe K (w p) aux_sym_5952]
    unfold AuxNs3766.AuxNs5869.aux_sym_199
    congr 1
    show (Associates.mk p.1).count (Associates.mk (Ideal.span {x})).factors = _
    rw [Associates.factors_mk _ aux_sym_5952,
      Associates.count_some (Associates.irreducible_mk.mpr (w p).irreducible),
      ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, Associates.map_subtype_coe_factors',
      UniqueFactorizationMonoid.factors_eq_normalizedFactors,
      ← Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal (𝓞 K)))]

end

end AuxNs288.AuxNs3937.AuxNs1215
