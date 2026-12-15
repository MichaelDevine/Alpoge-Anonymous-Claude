module
public import Proofs.AbelianHeights.AbelianHeightsNs268MvpolyPolyPrime
public import Proofs.WittSubspace.SchemesCurvesNs210ArtinGaloisPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50.AbelianHeightsNs268
open NumberField IsDedekindDomain

theorem supp_eq_lem_16 : MvpolyPolyPrimeSpectrumStruct2 := by
  intro L K _ _ _ _ n u w O hG _ hrank P hP
  classical
  have hsupp : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w.valuation L (P.coeff d)) hsupp
  have hcd : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hle : ∀ d', w.valuation L (P.coeff d') ≤ w.valuation L (P.coeff d) := by
    intro d'
    by_cases h : d' ∈ P.support
    · exact hmax d' h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]
      exact zero_le'
  refine ⟨d, hcd, hle, ?_⟩
  set P' := MvPolynomial.C (P.coeff d)⁻¹ * P with hP'
  have h_coeff_hyp_16 : ∀ d', P'.coeff d' = (P.coeff d)⁻¹ * P.coeff d' := fun d' => MvPolynomial.coeff_C_mul _ _ _
  have abs_sum_le_lem_246 : 0 < w.valuation L (P.coeff d) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcd)
  have h_val_hyp_64 : ∀ d', w.valuation L (P'.coeff d') ≤ 1 := by
    intro d'
    rw [h_coeff_hyp_16, map_mul, map_inv₀, inv_mul_le_iff₀ abs_sum_le_lem_246, mul_one]
    exact hle d'
  have h_coeff_hyp_86 : P'.coeff d = 1 := by rw [h_coeff_hyp_16, inv_mul_cancel₀ hcd]
  have hx : MvPolynomial.aeval u P' ∈ O := (hG P').2 h_val_hyp_64
  obtain ⟨l, hl, h_log_height_eq_hyp_10⟩ := SchemesCurvesNs210.prime_val_lt_of_prime_spectrum_lem w
  have polynomial_rings_eq_lem_1442 : (l : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have h_le_hyp_120 : 0 < w.valuation L (l : L) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 polynomial_rings_eq_lem_1442)
  have hunit : O.valuation (MvPolynomial.aeval u P') = 1 := by
    by_contra coeff_ne_zero_of_val_lem
    have hlt : O.valuation (MvPolynomial.aeval u P') < 1 :=
      lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hx) coeff_ne_zero_of_val_lem
    obtain ⟨k, hk⟩ : ∃ k : ℕ, MvPolynomial.aeval u P' ^ k * (algebraMap L K (l : L))⁻¹ ∈ O := by
      by_cases hx0 : MvPolynomial.aeval u P' = 0
      · exact ⟨1, by rw [hx0, pow_one, zero_mul]; exact O.zero_mem⟩
      · refine hrank (l : L) polynomial_rings_eq_lem_1442 h_log_height_eq_hyp_10 _ hx fun hinv => ?_
        have h2 := (O.valuation_le_one_iff _).2 hinv
        rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0))] at h2
        exact absurd hlt (not_lt.2 h2)
    have matrix_linear_eq_of_mvpoly_poly_lem_444 : MvPolynomial.aeval u (MvPolynomial.C (l : L)⁻¹ * P' ^ k) ∈ O := by
      rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]
      exact hk
    have h_step_hyp_47216 : ∀ d', w.valuation L ((P' ^ k).coeff d') < 1 := by
      intro d'
      have h := (hG _).1 matrix_linear_eq_of_mvpoly_poly_lem_444 d'
      rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ h_le_hyp_120, mul_one] at h
      exact lt_of_le_of_lt h h_log_height_eq_hyp_10
    set A := (w.valuation L).valuationSubring with hA
    have h_iff_hyp_24 : ∀ d', P'.coeff d' ∈ A := fun d' => (Valuation.mem_valuationSubring_iff _ _).2 (h_val_hyp_64 d')
    let MatrixLinearNs2564 : MvPolynomial (Fin n) A :=
      ∑ d' ∈ P'.support, MvPolynomial.monomial d' ⟨P'.coeff d', h_iff_hyp_24 d'⟩
    have h_step_hyp_10226 : ∀ d', ((MatrixLinearNs2564.coeff d' : A) : L) = P'.coeff d' := by
      intro d'
      simp only [MatrixLinearNs2564, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 h]
        rfl
    have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map A.subtype MatrixLinearNs2564 = P' :=
      MvPolynomial.ext _ _ fun d' => by rw [MvPolynomial.coeff_map]; exact h_step_hyp_10226 d'
    have h_step_hyp_4428 : ∀ x : L, w.valuation L x < 1 ↔ A.valuation x < 1 := fun x => by
      rw [← not_le, ← not_le]
      exact not_congr (by simpa only [map_one] using
        Valuation.isEquiv_valuation_valuationSubring (w.valuation L) 1 x)
    have hres : MvPolynomial.map (IsLocalRing.residue A) (MatrixLinearNs2564 ^ k) = 0 := by
      refine MvPolynomial.ext _ _ fun d' => ?_
      rw [MvPolynomial.coeff_map]
      change IsLocalRing.residue A ((MatrixLinearNs2564 ^ k).coeff d') = 0
      rw [IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← h_step_hyp_4428]
      have h := h_step_hyp_47216 d'
      rwa [← mvpoly_poly_coeff_eq_lem_106, ← map_pow, MvPolynomial.coeff_map] at h
    have h_step_hyp_11710 : MvPolynomial.map (IsLocalRing.residue A) MatrixLinearNs2564 ≠ 0 := by
      intro h
      have h1 := congrArg (fun p => p.coeff d) h
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h1
      have h2 : MatrixLinearNs2564.coeff d = 1 := Subtype.ext (by rw [h_step_hyp_10226, h_coeff_hyp_86]; rfl)
      rw [h2, map_one] at h1
      exact one_ne_zero h1
    exact h_step_hyp_11710 (IsReduced.eq_zero _ ⟨k, (map_pow _ _ _).symm.trans hres⟩)
  have h_eq_hyp_7744 : P = MvPolynomial.C (P.coeff d) * P' := by
    rw [hP', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcd, map_one, one_mul]
  conv_lhs => rw [h_eq_hyp_7744]
  rw [map_mul, MvPolynomial.aeval_C, map_mul, hunit, mul_one]

end Arithmetic2.AbelianHeights.Neron.AbelianHeightsNs164.AbelianHeightsNs50.AbelianHeightsNs268
