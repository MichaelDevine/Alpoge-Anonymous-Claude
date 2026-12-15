import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

private theorem core_arithmetic_eq_lem_19182 {K : Type} [Field K] {R S : ValuationSubring K}
    (hR : IsDiscreteValuationRing R) (hS : S ≠ ⊤) (h : R ≤ S) : R = S := by
  have hbot : ∀ (I : Ideal R) [I.IsPrime], I = ⊥ → R.ofPrime I = ⊤ := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_bot R
  have hmax : ∀ (I : Ideal R) [I.IsPrime], I = IsLocalRing.maximalIdeal R → R.ofPrime I = R := by
    rintro I _ rfl
    exact ValuationSubring.ofPrime_top R
  have coeff_ne_zero_of_val_lem : R.idealOfLE S h ≠ ⊥ := by
    intro h0
    apply hS
    rw [← ValuationSubring.ofPrime_idealOfLE R S h]
    exact hbot _ h0
  have hm : (R.idealOfLE S h).IsMaximal := IsPrime.to_maximal_ideal coeff_ne_zero_of_val_lem
  rw [← ValuationSubring.ofPrime_idealOfLE R S h]
  exact (hmax _ (IsLocalRing.eq_maximalIdeal hm)).symm

theorem core_arithmetic_le_lem_3342 : IsArtinGaloisEqPred1524 := by
  intro hD hM hR k F _ _ _ _ P Q hPQ
  have hle : ¬ Q.R ≤ P.R := fun h =>
    hPQ (Place.matrix_linear_eq_lem_12806 (core_arithmetic_eq_lem_19182 (hD k F Q) P.ne_top h).symm)
  obtain ⟨b, h_eq_hyp_9456, h_le_hyp_8214⟩ := SetLike.not_le_iff_exists.mp hle
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h => h_le_hyp_8214 (h ▸ P.R.zero_mem)
  have hPb : P.nat_deg_exists_lem b < 0 := by
    have h1 : ¬ P.suppSumProdDef 0 b := fun h => h_le_hyp_8214 ((hR k F P b).mpr h)
    unfold Place.suppSumProdDef at h1
    push Not at h1
    exact h1.2
  have hQb : 0 ≤ Q.nat_deg_exists_lem b := ((hR k F Q b).mp h_eq_hyp_9456).resolve_left polynomial_rings_eq_lem_496
  refine ⟨b⁻¹, inv_ne_zero polynomial_rings_eq_lem_496, ?_, ?_⟩
  · rw [P.artin_galois_eq_lem_9850 hM polynomial_rings_eq_lem_496]
    omega
  · rw [Q.artin_galois_eq_lem_9850 hM polynomial_rings_eq_lem_496]
    omega

end Arithmetic2.CoreArithmeticNs3662
