import Mathlib
import Proofs.ArtinGalois.DeductionArtinGalois718

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace Local2

namespace ArtinGaloisNs1918

open NumberField IsDedekindDomain

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem ideal_exists_of_galois_lem [IsGalois K M] {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (k : ℕ)
    (m : M) (h : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p →
      ∃ y z : 𝓞 M, y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M)) :
    ∃ (t : 𝓞 K) (w : 𝓞 M), t ∉ p ∧
      (∀ Q : Ideal (𝓞 M), Q.IsMaximal → Q.under (𝓞 K) = p → w ∈ Q ^ k) ∧
      algebraMap K M (t : K) * m = (w : M) := by
  classical
  have : p.IsMaximal := hp
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ K M
  have h_step_hyp_55444 : ∀ Q : Ideal (𝓞 M), Q ∈ p.primesOver (𝓞 M) ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
    intro Q
    constructor
    · rintro ⟨hQp, hQl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hQl.over.symm⟩
    · rintro ⟨h_eq_hyp_5318, h_step_hyp_42156⟩
      exact ⟨h_eq_hyp_5318.isPrime, ⟨h_step_hyp_42156.symm⟩⟩
  set S : Finset (Ideal (𝓞 M)) := (IsDedekindDomain.primesOver_finite p (𝓞 M)).toFinset with h_step_hyp_43226
  have h_iff_hyp_16 : ∀ Q, Q ∈ S ↔ Q.IsMaximal ∧ Q.under (𝓞 K) = p := fun Q => by
    rw [h_step_hyp_43226, Set.Finite.mem_toFinset]
    exact h_step_hyp_55444 Q
  have h' : ∀ Q : Ideal (𝓞 M), ∃ y z : 𝓞 M,
      Q ∈ S → y ∉ Q ∧ z ∈ Q ^ k ∧ m * (y : M) = (z : M) := by
    intro Q
    by_cases hQ : Q ∈ S
    · obtain ⟨y, z, h1, h2, h3⟩ := h Q ((h_iff_hyp_16 Q).1 hQ).1 ((h_iff_hyp_16 Q).1 hQ).2
      exact ⟨y, z, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hQ⟩
  choose y z hyz using h'
  have he : ∀ Q ∈ S, ∃ e : 𝓞 M, e ∈ ∏ Q' ∈ S.erase Q, Q' ^ (k + 1) ∧ e ∉ Q := by
    intro Q hQ
    have h_eq_hyp_5318 := ((h_iff_hyp_16 Q).1 hQ).1
    have hnle : ¬ (∏ Q' ∈ S.erase Q, Q' ^ (k + 1)) ≤ Q := by
      rw [Ideal.IsPrime.prod_le h_eq_hyp_5318.isPrime]
      rintro ⟨Q', hQ', hle⟩
      have h1 : Q' ≤ Q := Ideal.IsPrime.le_of_pow_le (hP := h_eq_hyp_5318.isPrime) hle
      exact (Finset.ne_of_mem_erase hQ')
        ((((h_iff_hyp_16 Q').1 (Finset.mem_of_mem_erase hQ')).1).eq_of_le h_eq_hyp_5318.ne_top h1)
    obtain ⟨e, he1, matrix_linear_eq_lem_6442⟩ := SetLike.not_le_iff_exists.1 hnle
    exact ⟨e, he1, matrix_linear_eq_lem_6442⟩
  choose! e he using he
  have matrix_eq_zero_lem_168 : ∀ Q ∈ S, ∀ Q' ∈ S, Q' ≠ Q → e Q' ∈ Q ^ (k + 1) := by
    intro Q hQ Q' hQ' coeff_ne_zero_of_val_lem
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun Q'' => Q'' ^ (k + 1))
      (Finset.mem_erase.2 ⟨coeff_ne_zero_of_val_lem.symm, hQ⟩)) (he Q' hQ').1
  set Y : 𝓞 M := ∑ Q ∈ S, e Q * y Q with hY
  set W : 𝓞 M := ∑ Q ∈ S, e Q * z Q with hW
  have hWY : (W : M) = m * (Y : M) := by
    rw [hW, hY]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have h3 := (hyz Q hQ).2.2
    linear_combination (-((e Q : 𝓞 M) : M)) * h3
  have h_step_hyp_34450 : ∀ Q ∈ S, Y ∉ Q := by
    intro Q hQ h_step_hyp_44930
    have h_eq_hyp_5318 := ((h_iff_hyp_16 Q).1 hQ).1
    have h_prod_mem_hyp_4 : ∑ Q' ∈ S.erase Q, e Q' * y Q' ∈ Q :=
      Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
        (Ideal.pow_le_self (Nat.succ_ne_zero k)
          (matrix_eq_zero_lem_168 Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
    rw [hY, ← Finset.add_sum_erase _ _ hQ] at h_step_hyp_44930
    have h2 : e Q * y Q ∈ Q := by
      have h3 := Q.sub_mem h_step_hyp_44930 h_prod_mem_hyp_4
      simpa using h3
    rcases h_eq_hyp_5318.isPrime.mem_or_mem h2 with h3 | h3
    · exact (he Q hQ).2 h3
    · exact (hyz Q hQ).1 h3
  have h_le_hyp_7042 : ∀ Q ∈ S, W ∈ Q ^ k := by
    intro Q hQ
    rw [hW, ← Finset.add_sum_erase _ _ hQ]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hyz Q hQ).2.1) ?_
    exact Ideal.sum_mem _ fun Q' hQ' => Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.le_succ k)
        (matrix_eq_zero_lem_168 Q hQ Q' (Finset.mem_of_mem_erase hQ') (Finset.ne_of_mem_erase hQ')))
  obtain ⟨t, ht⟩ : ∃ t : 𝓞 K, ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ Y =
      algebraMap (𝓞 K) (𝓞 M) t := ⟨_, prod_galRestrict_eq_norm (𝓞 K) K M (𝓞 M) Y⟩
  have hdvd : Y ∣ algebraMap (𝓞 K) (𝓞 M) t := by
    rw [← ht]
    have h1 := Finset.dvd_prod_of_mem (fun σ : Gal(M/K) => galRestrict (𝓞 K) K M (𝓞 M) σ Y)
      (Finset.mem_univ 1)
    simpa using h1
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨t, W * c, ?_, fun Q h_eq_hyp_5318 h_step_hyp_42156 => Ideal.mul_mem_right _ _ (h_le_hyp_7042 Q ((h_iff_hyp_16 Q).2 ⟨h_eq_hyp_5318, h_step_hyp_42156⟩)), ?_⟩
  · intro htp
    obtain ⟨CoreArithmeticNs3418, h_step_hyp_22690, h_step_hyp_47510⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p
    have h_step_hyp_33812 : CoreArithmeticNs3418.under (𝓞 K) = p := h_step_hyp_47510.over.symm
    have hmem : algebraMap (𝓞 K) (𝓞 M) t ∈ CoreArithmeticNs3418 := by
      rw [← h_step_hyp_33812] at htp
      exact Ideal.mem_comap.1 htp
    rw [← ht] at hmem
    obtain ⟨σ, -, hσ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := h_step_hyp_22690.isPrime)).1 hmem
    set CoreArithmeticNs1878 : Ideal (𝓞 M) := CoreArithmeticNs3418.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with h_step_hyp_9322
    have h_step_hyp_33578 : CoreArithmeticNs1878.IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (EquivLike.surjective _)
    have h_step_hyp_16434 : CoreArithmeticNs1878.under (𝓞 K) = p := by
      rw [← h_step_hyp_33812]
      ext x
      change algebraMap (𝓞 K) (𝓞 M) x ∈ CoreArithmeticNs1878 ↔ algebraMap (𝓞 K) (𝓞 M) x ∈ CoreArithmeticNs3418
      rw [h_step_hyp_9322, Ideal.mem_comap, AlgEquiv.commutes]
    exact h_step_hyp_34450 CoreArithmeticNs1878 ((h_iff_hyp_16 CoreArithmeticNs1878).2 ⟨h_step_hyp_33578, h_step_hyp_16434⟩) (Ideal.mem_comap.2 hσ)
  · have h1 : algebraMap K M (t : K) = ((algebraMap (𝓞 K) (𝓞 M) t : 𝓞 M) : M) := rfl
    rw [h1, hc, show ((Y * c : 𝓞 M) : M) = (Y : M) * (c : M) from rfl,
      show ((W * c : 𝓞 M) : M) = (W : M) * (c : M) from rfl, hWY]
    ring

end ArtinGaloisNs1918

end Local2

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
