module

public import Proofs.ArtinGalois.ArtinGaloisNs600ArtinGaloisGalois
public import Proofs.ArtinGalois.ArtinGaloisNs600ArtinGaloisEqPart2

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem artin_galois_prop_of_prime_spectrum_galois_lem_14 [IsGalois K L] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) {y y' : Ideal (𝓞 L) × Gal(L/K)}
    (hy : y ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j) (hy' : y' ∈ IsPrimeSpectrumIdealPrimeMemPred (L := L) v j) (h1 : y.1 = y'.1) :
    (idealPrimeSpectrumGaloisDef M v j y).ncard = (idealPrimeSpectrumGaloisDef M v j y').ncard := by
  classical
  obtain ⟨hP, -, h_step_hyp_40060⟩ := hy
  obtain ⟨-, -, h_step_hyp_2018⟩ := hy'
  set i : Gal(L/K) := y.2⁻¹ * y'.2 with h_step_hyp_22858
  have hi : i ∈ y.1.inertia Gal(L/K) := by
    haveI := hP
    exact (artin_galois_iff_of_ideal_prime_lem h_step_hyp_40060).1 (by rw [h1]; exact h_step_hyp_2018)
  let ℓ : Ideal (𝓞 M) → Gal(M/K) := fun Q =>
    if hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 then
      haveI := hQ.1
      Classical.choose (artin_galois_exists_of_galois_ideal_lem Q i (by rw [hQ.2]; exact hi))
    else 1
  have hℓ : ∀ Q : Ideal (𝓞 M), Q.IsPrime → Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 →
      ℓ Q ∈ Q.inertia Gal(M/K) ∧ tensor_liouville_le_lem_2 L (ℓ Q) = i := by
    intro Q hQp matrix_linear_eq_lem_12664
    have hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := ⟨hQp, matrix_linear_eq_lem_12664⟩
    simp only [ℓ, dif_pos hQ]
    haveI := hQp
    exact Classical.choose_spec (artin_galois_exists_of_galois_ideal_lem Q i (by rw [hQ.2]; exact hi))
  apply Set.ncard_congr (fun x _ => (x.1, x.2 * ℓ x.1))
  · rintro ⟨Q, g⟩ ⟨⟨hQp, h_eq_hyp_7032, hg⟩, hres⟩
    have matrix_linear_eq_lem_12664 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := congrArg Prod.fst hres
    have hgr : tensor_liouville_le_lem_2 L g = y.2 := congrArg Prod.snd hres
    obtain ⟨core_arithmetic_prop_lem_2620, hri⟩ := hℓ Q hQp matrix_linear_eq_lem_12664
    haveI := hQp
    refine ⟨⟨hQp, h_eq_hyp_7032, ?_⟩, ?_⟩
    · exact (artin_galois_iff_of_ideal_prime_lem hg).2 (by rwa [inv_mul_cancel_left])
    · refine Prod.ext ?_ ?_
      · exact matrix_linear_eq_lem_12664.trans h1
      · change tensor_liouville_le_lem_2 L (g * ℓ Q) = y'.2
        rw [map_mul, hgr, hri, h_step_hyp_22858, mul_inv_cancel_left]
  · rintro ⟨Q, g⟩ ⟨Q', g'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [Prod.mk.injEq, true_and]
    exact mul_right_cancel h2
  · rintro ⟨Q, g'⟩ ⟨⟨hQp, h_eq_hyp_7032, hg'⟩, hres⟩
    have matrix_linear_eq_lem_12664 : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := (congrArg Prod.fst hres).trans h1.symm
    have hgr : tensor_liouville_le_lem_2 L g' = y'.2 := congrArg Prod.snd hres
    obtain ⟨core_arithmetic_prop_lem_2620, hri⟩ := hℓ Q hQp matrix_linear_eq_lem_12664
    haveI := hQp
    refine ⟨(Q, g' * (ℓ Q)⁻¹), ⟨⟨hQp, h_eq_hyp_7032, ?_⟩, ?_⟩, ?_⟩
    · exact (artin_galois_iff_of_ideal_prime_lem hg').2 (by rw [inv_mul_cancel_left]; exact inv_mem core_arithmetic_prop_lem_2620)
    · refine Prod.ext ?_ ?_
      · exact matrix_linear_eq_lem_12664
      · change tensor_liouville_le_lem_2 L (g' * (ℓ Q)⁻¹) = y.2
        rw [map_mul, map_inv, hgr, hri, h_step_hyp_22858]
        group
    · change (Q, g' * (ℓ Q)⁻¹ * ℓ Q) = (Q, g')
      rw [inv_mul_cancel_right]

end ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs600
