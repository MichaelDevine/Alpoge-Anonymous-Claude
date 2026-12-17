import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem exists_of_ideal_finset_lem (S : Finset (Ideal (𝓞 K))) (hK : numberFieldIdealDef_4 K (· ∈ S))
    (b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hb : b ≠ 0) :
    ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        FractionalIdeal.count K p b := by
  classical
  obtain ⟨c, I, hc, h_step_32617⟩ := FractionalIdeal.exists_eq_spanSingleton_mul b
  have hI : I ≠ ⊥ := FractionalIdeal.ideal_factor_ne_zero hb h_step_32617
  obtain ⟨J, α, β, hα, hβ, aux_sym_5952, heq, hsupp⟩ := hK I hI
  have hα' : algebraMap (𝓞 K) K α ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hα
  have hβ' : algebraMap (𝓞 K) K β ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hβ
  have hc' : algebraMap (𝓞 K) K c ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hc
  set a : K := algebraMap (𝓞 K) K α * algebraMap (𝓞 K) K c with h_step_6211
  have ha : a ≠ 0 := mul_ne_zero hα' hc'
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha), ?_⟩
  intro p hp
  set A := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) a with h_step_49589
  have hA : A ≠ 0 := by
    rw [h_step_49589, ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact ha
  have h_step_35628 : (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero]; exact aux_sym_5952
  have hB0 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hβ'
  have aux_sym_4786 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
      ((Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha) : Kˣ) : K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact div_ne_zero hβ' ha
  have h1 : A * b = FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
      (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    have heq' := congrArg (fun X : Ideal (𝓞 K) => (X : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) heq
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at heq'
    rw [← heq', h_step_32617, h_step_49589, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, h_step_6211,
      mul_assoc, mul_inv_cancel₀ hc', mul_one]
  have h2 : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
      ((Units.mk0 (algebraMap (𝓞 K) K β / a) (div_ne_zero hβ' ha) : Kˣ) : K) * A =
      FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) := by
    rw [h_step_49589, FractionalIdeal.spanSingleton_mul_spanSingleton, Units.val_mk0, div_mul_cancel₀ _ ha]
  have h_step_15218 : FractionalIdeal.count K p (J : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
    rw [FractionalIdeal.count_coe K p aux_sym_5952, Nat.cast_eq_zero]
    by_contra aux_sym_8036
    have hdvd := (Associates.count_ne_zero_iff_dvd aux_sym_5952 p.irreducible).mp aux_sym_8036
    rw [Ideal.dvd_iff_le] at hdvd
    exact hp (hsupp p.asIdeal p.isMaximal hdvd)
  have e1 := congrArg (FractionalIdeal.count K p) h1
  have e2 := congrArg (FractionalIdeal.count K p) h2
  rw [FractionalIdeal.count_mul K p hA hb, FractionalIdeal.count_mul K p hB0 h_step_35628, h_step_15218] at e1
  rw [FractionalIdeal.count_mul K p aux_sym_4786 hA] at e2
  linarith

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
