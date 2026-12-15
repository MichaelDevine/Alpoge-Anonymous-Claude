import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem ideal_eq_zero_lem_20 (z : 𝓞 K) (P : Ideal (𝓞 K)) (hz : z ∉ P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hz
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h
  rw [Ideal.dvd_iff_le] at hd
  exact hd (Ideal.mem_span_singleton_self z)

private theorem witt_subspace_eq_zero_of_ideal_lem (I P : Ideal (𝓞 K)) (hP : ¬ P.IsMaximal) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hP
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P h
  have coeff_ne_zero_of_val_lem := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h
  exact ((Ideal.prime_iff_isPrime coeff_ne_zero_of_val_lem).mp hpr).isMaximal coeff_ne_zero_of_val_lem

theorem witt_subspace_eq_of_ideal_lem_30 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (V : Kˣ →* Multiplicative (S → ℤ))
    (hV : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {x}) p.1 : ℤ))
    (y : Kˣ) (hy : y ∈ ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4 K S) (h_step_hyp_29564 : V y = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (y : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y : K)
  have hab' : (a : K) / (b : K) = (y : K) := hab
  have polynomial_rings_eq_lem_496 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have h_step_hyp_50392 : (b : K) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_496
  have haK : (a : K) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab'
    exact y.ne_zero hab'.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply haK
    rw [h0]
    simp
  have h_integrable_hyp_130 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_le_hyp_2164 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_mem_hyp_1730 : y = Units.mk0 (a : K) haK * (Units.mk0 (b : K) h_step_hyp_50392)⁻¹ := by
    ext
    simp [← hab', div_eq_mul_inv]
  have h_step_hyp_22184 : V (Units.mk0 (a : K) haK) = V (Units.mk0 (b : K) h_step_hyp_50392) := by
    rw [h_mem_hyp_1730, map_mul, map_inv, mul_inv_eq_one] at h_step_hyp_29564
    exact h_step_hyp_29564
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) := by
    ext P
    by_cases h_step_hyp_1450 : P.IsMaximal
    · by_cases h_step_hyp_36616 : P ∈ S
      · have h1 := hV a (Units.mk0 (a : K) haK) rfl ⟨P, h_step_hyp_36616⟩
        have h2 := hV b (Units.mk0 (b : K) h_step_hyp_50392) rfl ⟨P, h_step_hyp_36616⟩
        rw [h_step_hyp_22184, h2] at h1
        have h3 : ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {b}) P = ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {a}) P := by
          exact_mod_cast h1
        unfold ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 at h3
        convert h3.symm
      · have : P.IsPrime := h_step_hyp_1450.isPrime
        have h_step_hyp_56252 : y ∈ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K P 0 := by
          simp only [ArtinGaloisNs1706.WittSubspaceNs1036.idealIdealDef_4, Subgroup.mem_iInf] at hy
          exact hy P ⟨h_step_hyp_1450, h_step_hyp_36616⟩
        obtain ⟨x, z, hx, hz, hyz, -⟩ := (ArtinGaloisNs1706.WittSubspaceNs1036.artin_galois_mem_of_ideal_prime_lem_12 P 0 y).mp h_step_hyp_56252
        have hE : a * z = b * x := by
          apply IsFractionRing.injective (𝓞 K) K
          have e1 : algebraMap (𝓞 K) K x = (y : K) * algebraMap (𝓞 K) K z := hyz.symm
          have h_step_hyp_1290 : algebraMap (𝓞 K) K b ≠ 0 := h_step_hyp_50392
          rw [map_mul, map_mul, e1, ← hab]
          field_simp
        have hI : Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hE]
        have h_step_hyp_21172 : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
        have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
        have h_le_hyp_11072 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have h_eq_hyp_9140 : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hc := congrArg (fun I => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)) hI
        simp only [UniqueFactorizationMonoid.normalizedFactors_mul h_integrable_hyp_130 h_le_hyp_11072,
          UniqueFactorizationMonoid.normalizedFactors_mul h_le_hyp_2164 h_eq_hyp_9140, Multiset.count_add,
          ideal_eq_zero_lem_20 z P hz, ideal_eq_zero_lem_20 x P hx,
          add_zero] at hc
        exact hc
    · rw [witt_subspace_eq_zero_of_ideal_lem _ P h_step_hyp_1450, witt_subspace_eq_zero_of_ideal_lem _ P h_step_hyp_1450]
  have h_step_hyp_62192 : Associated (Ideal.span {a}) (Ideal.span {b}) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors h_integrable_hyp_130 h_le_hyp_2164).mpr hfac
  have h_mem_hyp_2074 : Ideal.span {b} = Ideal.span {a} := (associated_iff_eq.mp h_step_hyp_62192).symm
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp h_mem_hyp_2074
  refine ⟨w, ?_⟩
  rw [← hab', ← hw]
  push_cast
  field_simp

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
