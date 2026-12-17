import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13

namespace AuxNs288

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace aux_sym_193

variable {K : Type*} [Field K] [NumberField K]

private lemma iff_of_ideal_lem_24 (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (k : ℕ) :
    v.asIdeal ^ k ∣ I ↔ k ≤ (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
  rw [← Associates.mk_dvd_mk, Associates.mk_pow]
  exact Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hI) v.associates_irreducible

private lemma ideal_ne_zero_lem_4 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) : Ideal.absNorm I ≠ 0 := by
  rwa [Ne, Ideal.absNorm_eq_zero_iff]

private lemma ideal_le_lem_2 (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (Associates.mk v.asIdeal).count (Associates.mk I).factors ≤ Ideal.absNorm I := by
  set n := (Associates.mk v.asIdeal).count (Associates.mk I).factors
  have h1 : v.asIdeal ^ n ∣ I := (iff_of_ideal_lem_24 v I hI n).2 le_rfl
  have h2 : Ideal.absNorm (v.asIdeal ^ n) ∣ Ideal.absNorm I := map_dvd Ideal.absNorm h1
  rw [map_pow] at h2
  have aux_sym_6804 := ideal_ne_zero_lem_4 I hI
  have aux_sym_10642 := ideal_ne_zero_lem_4 v.asIdeal v.ne_bot
  have hv1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have h3 : 2 ≤ Ideal.absNorm v.asIdeal := by omega
  calc n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
    _ ≤ Ideal.absNorm v.asIdeal ^ n := Nat.pow_le_pow_left h3 n
    _ ≤ Ideal.absNorm I := Nat.le_of_dvd (Nat.pos_of_ne_zero aux_sym_6804) h2

open scoped Classical in
private lemma ideal_log_mem_lem (v : HeightOneSpectrum (𝓞 K)) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (∑ k ∈ Finset.Icc 1 (Ideal.absNorm I),
      if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal) := by
  have hle := ideal_le_lem_2 v I hI
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have : (Finset.Icc 1 (Ideal.absNorm I)).filter (fun k => v.asIdeal ^ k ∣ I) =
      Finset.Icc 1 ((Associates.mk v.asIdeal).count (Associates.mk I).factors) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, iff_of_ideal_lem_24 v I hI]
    omega
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

open scoped Classical in
theorem ideal_log_lem_2 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Real.log (Ideal.absNorm I) = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 (Ideal.absNorm I),
      if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  have hI0 : I ≠ 0 := hI
  set S := (Ideal.finite_factors hI0).toFinset with hS
  have hsub : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      (Associates.mk v.asIdeal).count (Associates.mk I).factors = 0 := by
    intro v aux_sym_6589
    rw [hS, Set.Finite.mem_toFinset] at aux_sym_6589
    by_contra h
    exact aux_sym_6589 ((Associates.count_ne_zero_iff_dvd hI0 v.irreducible).1 h)
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) => v.maxPowDividing I) ⊆ S := by
    intro v aux_sym_6589
    by_contra h
    apply aux_sym_6589
    simp only [HeightOneSpectrum.maxPowDividing, hsub v h, pow_zero]
  have hfac : ∏ v ∈ S, v.asIdeal ^ (Associates.mk v.asIdeal).count (Associates.mk I).factors = I := by
    have := Ideal.finprod_heightOneSpectrum_factorization hI0
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at this
    exact this
  have hN : Ideal.absNorm I = ∏ v ∈ S,
      Ideal.absNorm v.asIdeal ^ (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
    conv_lhs => rw [← hfac]
    rw [map_prod]
    simp_rw [map_pow]
  have h_step_54710 : Function.support (fun v : HeightOneSpectrum (𝓞 K) =>
      ∑ k ∈ Finset.Icc 1 (Ideal.absNorm I),
        if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0) ⊆ S := by
    intro v aux_sym_6589
    by_contra h
    apply aux_sym_6589
    simp only
    rw [ideal_log_mem_lem v I hI, hsub v h, Nat.cast_zero, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ h_step_54710]
  conv_lhs => rw [hN, Nat.cast_prod]
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [ideal_log_mem_lem v I hI, Nat.cast_pow, Real.log_pow]
  · intro v _
    have h0 : (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
      exact_mod_cast ideal_ne_zero_lem_4 v.asIdeal v.ne_bot
    rw [Nat.cast_pow]
    exact pow_ne_zero _ h0

end aux_sym_193

end AuxNs288
