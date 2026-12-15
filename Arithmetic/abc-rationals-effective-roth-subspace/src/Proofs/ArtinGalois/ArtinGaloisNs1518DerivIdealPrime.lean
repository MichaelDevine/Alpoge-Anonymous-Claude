import Proofs.ArtinGalois.ArtinGaloisNs48ArtinGalois812
import Mathlib.NumberTheory.NumberField.Discriminant.Different

noncomputable section

namespace ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48.ArtinGaloisNs1518
open CountingFields

open NumberField IsDedekindDomain Polynomial

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem deriv_prop_of_ideal_prime_lem {l : ℕ} (hl : l ≠ 0) (P : Ideal (𝓞 M)) [hP : P.IsPrime]
    (x : 𝓞 M) (c : 𝓞 K) (hx : x ^ l = algebraMap (𝓞 K) (𝓞 M) c)
    (hc : c ∉ P.comap (algebraMap (𝓞 K) (𝓞 M))) (h_le_hyp_7330 : (l : 𝓞 M) ∉ P) :
    aeval x (derivative (minpoly (𝓞 K) x)) ∉ P := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval x (X ^ l - C c) = 0 := by simp [hx]
  have hint : IsIntegral (𝓞 K) x := ⟨X ^ l - C c, monic_X_pow_sub_C c hl, by
    rw [← aeval_def, witt_subspace_prop_of_mvpoly_poly_lem_138]⟩
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd hint witt_subspace_prop_of_mvpoly_poly_lem_138
  have diff_deriv_eq_lem_12 := congrArg (fun q => aeval x (derivative q)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero, map_natCast, aeval_X_pow] at diff_deriv_eq_lem_12
  intro hmem
  have h1 : (l : 𝓞 M) * x ^ (l - 1) ∈ P := by
    rw [diff_deriv_eq_lem_12]
    exact P.mul_mem_right _ hmem
  rcases hP.mem_or_mem h1 with h2 | h2
  · exact h_le_hyp_7330 h2
  · apply hc
    rw [Ideal.mem_comap, ← hx]
    exact P.pow_mem_of_mem (hP.mem_of_pow_mem _ h2) l (Nat.pos_of_ne_zero hl)

theorem artin_galois_eq_lem_2262 {D y z n : K} (k : ℕ) (h : z / y ^ (k + 1) * D = n) :
    (D / y) ^ (k + 1) * z = D ^ k * n := by
  rw [← h]
  ring

end ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48.ArtinGaloisNs1518

namespace ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48
open CountingFields

open NumberField IsDedekindDomain Polynomial ArtinGaloisNs1518

theorem core_arithmetic_ne_zero_lem_522 : ArtinGaloisNs1518 := by
  intro K M _ _ _ _ _ m l p z θ hz hθ hadj deriv_coeff_nat_deg_le_lem_6 hp hM
  by_contra! h
  obtain ⟨hlm, hK⟩ := h
  have hl : ¬ p ∣ l := fun h' => hlm (dvd_mul_of_dvd_left h' m)
  have hm : ¬ p ∣ m := fun h' => hlm (dvd_mul_of_dvd_right h' l)
  have h_ne_zero_hyp_608 : l ≠ 0 := by rintro rfl; exact hl (dvd_zero p)
  have key := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) M (𝓞 M)
  have h_nat_deg_hyp : p ∣ Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 M)) := by
    have h1 : p ∣ (discr M).natAbs := Int.natCast_dvd.mp hM
    rw [key] at h1
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact h2
    · exact absurd (Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h2)) hK
  obtain ⟨P, h_step_hyp_2918, h_step_hyp_42710, h_step_hyp_56208⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp _ h_nat_deg_hyp
  have h_eq_hyp_7458 : differentIdeal (𝓞 K) (𝓞 M) ≤ P := Ideal.le_of_dvd h_step_hyp_56208
  have h_step_hyp_52900 : ∀ n : ℕ, (n : 𝓞 M) ∈ P ↔ p ∣ n := by
    intro n
    have h1 : ((n : ℤ) : 𝓞 M) ∈ P ↔ (n : ℤ) ∈ P.under ℤ := by
      rw [Ideal.under, Ideal.mem_comap, algebraMap_int_eq, eq_intCast]
    rw [h_step_hyp_42710, Ideal.mem_span_singleton, Int.cast_natCast] at h1
    exact h1.trans Int.natCast_dvd_natCast
  set Q : Ideal (𝓞 K) := P.comap (algebraMap (𝓞 K) (𝓞 M)) with h_step_hyp_55996
  have h_prime_hyp_14 : Q.IsPrime := Ideal.comap_isPrime _ _
  have h_val_hyp_54 : ∀ n : ℕ, (n : 𝓞 K) ∈ Q ↔ p ∣ n := by
    intro n
    rw [h_step_hyp_55996, Ideal.mem_comap, map_natCast]
    exact h_step_hyp_52900 n
  have h_step_hyp_48448 : Q ≠ ⊥ := by
    intro h
    have h1 := (h_val_hyp_54 p).mpr dvd_rfl
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at h1
    exact hp.ne_zero h1
  let w : HeightOneSpectrum (𝓞 K) := ⟨Q, h_prime_hyp_14, h_step_hyp_48448⟩
  have hmw : (m : 𝓞 K) ∉ w.asIdeal := fun h => hm ((h_val_hyp_54 m).mp h)
  obtain ⟨y, hy⟩ := deriv_coeff_nat_deg_le_lem_6 w hmw
  have witt_subspace_prop_lem_538 : w.valuation K z ≠ 0 := by simpa using hz
  have artin_galois_eq_lem_3756 : w.valuation K y ^ l ≠ 0 := hy ▸ witt_subspace_prop_lem_538
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply artin_galois_eq_lem_3756
    rw [map_zero, zero_pow h_ne_zero_hyp_608]
  set u : K := z / y ^ l with h_step_hyp_42056
  have hu : w.valuation K u = 1 := by
    rw [h_step_hyp_42056, map_div₀, map_pow, hy, div_self artin_galois_eq_lem_3756]
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w u hu.le
  have hd : (d : 𝓞 K) ∉ Q := d.prop
  have hn : n ∉ Q := by
    have h1 := congrArg (w.valuation K) hnd
    rw [map_mul, hu, one_mul, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      (w.intValuation_eq_one_iff_mem_primeCompl (d : 𝓞 K)).mpr d.prop, eq_comm,
      w.intValuation_eq_one_iff_mem_primeCompl] at h1
    exact h1
  set c : 𝓞 K := (d : 𝓞 K) ^ (l - 1) * n with h_step_hyp_53444
  have hc : c ∉ Q := by
    intro h1
    rcases h_prime_hyp_14.mem_or_mem h1 with h2 | h2
    · exact hd (h_prime_hyp_14.mem_of_pow_mem _ h2)
    · exact hn h2
  set x0 : M := algebraMap K M (algebraMap (𝓞 K) K d / y) * θ with h_step_hyp_26036
  have hx0 : x0 ^ l = algebraMap (𝓞 K) M c := by
    rw [h_step_hyp_26036, mul_pow, hθ, ← map_pow, ← map_mul, IsScalarTower.algebraMap_apply (𝓞 K) K M]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero h_ne_zero_hyp_608)).symm⟩
    rw [h_step_hyp_53444, map_mul, map_pow, Nat.add_sub_cancel]
    exact artin_galois_eq_lem_2262 k hnd
  have h_step_hyp_32806 : IsIntegral (𝓞 K) x0 := ⟨X ^ l - C c, monic_X_pow_sub_C c h_ne_zero_hyp_608, by
    rw [← aeval_def]
    simp [hx0]⟩
  let x : 𝓞 M := ⟨x0, isIntegral_trans x0 h_step_hyp_32806⟩
  have hx : x ^ l = algebraMap (𝓞 K) (𝓞 M) c := by
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact hx0.trans (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M c)
  have h_step_hyp_43730 : IntermediateField.adjoin K {x0} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_simple_le_iff]
    have h1 : θ = algebraMap K M (y / algebraMap (𝓞 K) K d) * x0 := by
      have core_arithmetic_exists_lem_828 : algebraMap (𝓞 K) K d ≠ 0 := by
        intro h2
        apply hd
        rw [(IsFractionRing.injective (𝓞 K) K).eq_iff.mp (h2.trans (map_zero _).symm)]
        exact Q.zero_mem
      rw [h_step_hyp_26036, ← mul_assoc, ← map_mul, div_mul_div_cancel₀ core_arithmetic_exists_lem_828, div_self hy0, map_one, one_mul]
    rw [h1]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self K x0)
  have h_step_hyp_58276 : Algebra.adjoin K {algebraMap (𝓞 M) M x} = ⊤ := by
    have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (h_step_hyp_32806.tower_top (A := K)).isAlgebraic
    change Algebra.adjoin K {x0} = ⊤
    rw [← h1, h_step_hyp_43730, IntermediateField.top_toSubalgebra]
  have hmem := aeval_derivative_mem_differentIdeal (A := 𝓞 K) (K := K) (L := M) x h_step_hyp_58276
  exact deriv_prop_of_ideal_prime_lem h_ne_zero_hyp_608 P x c hx hc (fun h1 => hl ((h_step_hyp_52900 l).mp h1)) (h_eq_hyp_7458 hmem)

end ExplicitBounds.ArtinGaloisNs1054.ArtinGaloisNs48
