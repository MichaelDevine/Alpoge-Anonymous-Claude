import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.Galois.GaloisNumberFieldPlaceIff4

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem ideal_multiset_eq_zero_lem (z : 𝓞 K) (P : Ideal (𝓞 K)) (hz : z ∉ P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hz
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h
  rw [Ideal.dvd_iff_le] at hd
  exact hd (Ideal.mem_span_singleton_self z)

private theorem multiset_eq_zero_of_ideal_lem_2 (I P : Ideal (𝓞 K)) (hP : ¬ P.IsMaximal) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hP
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P h
  have aux_sym_8036 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h
  exact ((Ideal.prime_iff_isPrime aux_sym_8036).mp hpr).isMaximal aux_sym_8036

theorem eq_of_ideal_finset_lem_8 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (V : Kˣ →* Multiplicative (S → ℤ))
    (hV : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {x}) p.1 : ℤ))
    (y : Kˣ) (hy : y ∈ AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S) (h_step_26124 : V y = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (y : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y : K)
  have hab' : (a : K) / (b : K) = (y : K) := hab
  have aux_sym_989 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have h_step_44602 : (b : K) ≠ 0 := by exact_mod_cast aux_sym_989
  have haK : (a : K) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab'
    exact y.ne_zero hab'.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply haK
    rw [h0]
    simp
  have h_step_42568 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_7938 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_21539 : y = Units.mk0 (a : K) haK * (Units.mk0 (b : K) h_step_44602)⁻¹ := by
    ext
    simp [← hab', div_eq_mul_inv]
  have h_step_19615 : V (Units.mk0 (a : K) haK) = V (Units.mk0 (b : K) h_step_44602) := by
    rw [h_step_21539, map_mul, map_inv, mul_inv_eq_one] at h_step_26124
    exact h_step_26124
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) := by
    ext P
    by_cases h_step_1237 : P.IsMaximal
    · by_cases h_step_32314 : P ∈ S
      · have h1 := hV a (Units.mk0 (a : K) haK) rfl ⟨P, h_step_32314⟩
        have h2 := hV b (Units.mk0 (b : K) h_step_44602) rfl ⟨P, h_step_32314⟩
        rw [h_step_19615, h2] at h1
        have h3 : AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {b}) P = AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {a}) P := by
          exact_mod_cast h1
        unfold AuxNs3766.AuxNs5869.aux_sym_199 at h3
        convert h3.symm
      · have : P.IsPrime := h_step_1237.isPrime
        have h_step_49800 : y ∈ AuxNs3766.AuxNs5869.idealSubgroupDef K P 0 := by
          simp only [AuxNs3766.AuxNs5869.idealSubgroupFinsetDef, Subgroup.mem_iInf] at hy
          exact hy P ⟨h_step_1237, h_step_32314⟩
        obtain ⟨x, z, hx, hz, hyz, -⟩ := (AuxNs3766.AuxNs5869.iff_of_ideal_lem_15 P 0 y).mp h_step_49800
        have hE : a * z = b * x := by
          apply IsFractionRing.injective (𝓞 K) K
          have e1 : algebraMap (𝓞 K) K x = (y : K) * algebraMap (𝓞 K) K z := hyz.symm
          have h_step_1100 : algebraMap (𝓞 K) K b ≠ 0 := h_step_44602
          rw [map_mul, map_mul, e1, ← hab]
          field_simp
        have hI : Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hE]
        have h_step_18726 : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
        have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
        have h_step_39669 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have h_step_52395 : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hc := congrArg (fun I => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)) hI
        simp only [UniqueFactorizationMonoid.normalizedFactors_mul h_step_42568 h_step_39669,
          UniqueFactorizationMonoid.normalizedFactors_mul h_step_7938 h_step_52395, Multiset.count_add,
          ideal_multiset_eq_zero_lem z P hz, ideal_multiset_eq_zero_lem x P hx,
          add_zero] at hc
        exact hc
    · rw [multiset_eq_zero_of_ideal_lem_2 _ P h_step_1237, multiset_eq_zero_of_ideal_lem_2 _ P h_step_1237]
  have h_step_55061 : Associated (Ideal.span {a}) (Ideal.span {b}) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors h_step_42568 h_step_7938).mpr hfac
  have h_step_26873 : Ideal.span {b} = Ideal.span {a} := (associated_iff_eq.mp h_step_55061).symm
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp h_step_26873
  refine ⟨w, ?_⟩
  rw [← hab', ← hw]
  push_cast
  field_simp

end

end AuxNs288.AuxNs3937.AuxNs1215
