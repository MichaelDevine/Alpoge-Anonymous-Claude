module
public import Proofs.ArtinGalois.DualArtinGaloisEqPart2
public import Proofs.CoreArithmetic.NeronCoreArithmeticEqPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace ArtinGaloisNs170
open NumberField IsDedekindDomain Polynomial
open scoped NNReal

variable {L' K' F : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Field F] [Algebra ArtinGaloisStruct462 F]

theorem val_prop_of_prime_spectrum_lem {g : ℕ} (s : ArtinGaloisDefsNs6) (v : Valuation F ℝ≥0) (a' : L' →+* ArtinGaloisStruct462) (ψ' : K' →+* F)
    (w' : HeightOneSpectrum (𝓞 L')) (T' : Fin g → K')
    (hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap ArtinGaloisStruct462 F (a' c)) (hw' : s.WittSubspaceWeightNs2 a' w')
    (hG : ArtinGaloisNs1820 s.v v (ψ' ∘ T')) : IsPrimeSpectrumPropPred20 w' T' (v.comap ψ').valuationSubring := by
  intro P
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ψ' (MvPolynomial.aeval T' P) = MvPolynomial.aeval (ψ' ∘ T') (P.map a') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    ext c
    exact hsq c
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hG, Finset.sup_le_iff, MvPolynomial.support_map_of_injective _ a'.injective]
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · rw [← hw']
      simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le_one
  · intro h d _
    rw [MvPolynomial.coeff_map, hw']
    exact h d

end ArtinGaloisNs170

open ArtinGaloisNs170 Polynomial in
theorem ArtinGaloisNs170.artin_galois_eq_lem_9310 (hL : IsCoreArithmeticExistsPred152) : IsCoreArithmeticEqPred1806 := by
  classical
  intro h_exists_hyp_322 h_step_hyp_33654 h_eq_hyp_8428 L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g s v T φ hE
  obtain ⟨L', K', _, _, _, _, _, b, a', ψ', hcomp, hab, h_step_hyp_48136, hψ, hS, zmodDef_48⟩ :=
    hL h_exists_hyp_322 h_eq_hyp_8428 L K F a ψ polynomial_rings_eq_lem_148 g s v T (insert φ (Finset.univ.image T)) hE.place hE.frame.basis
  obtain ⟨w', hw'⟩ := (h_step_hyp_33654 L' a').2.1 s
  have h_le_hyp_5486 : ∀ i, T i ∈ Set.range ψ' := fun i => hS (by simp)
  choose T' hT' using h_le_hyp_5486
  obtain ⟨φ', hφ'⟩ := hS (Finset.mem_insert_self _ _)
  have h_step_hyp_26376 : ψ' ∘ T' = T := funext hT'
  have hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap ArtinGaloisStruct462 F (a' c) := fun c => congrArg (· c) h_step_hyp_48136.1
  set O := (v.comap ψ').valuationSubring with h_step_hyp_53412
  have hO : ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1 := fun x => by
    rw [h_step_hyp_53412, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have h_zmod_eq_hyp_14 := Valuation.isEquiv_valuation_valuationSubring (v.comap ψ')
  have hbasis : LinearRecurrenceNs4 L' T' := ((h_exists_hyp_322 L' K' F a' ψ' h_step_hyp_48136 g φ' T').1).2 (by rw [h_step_hyp_26376]; exact hE.frame.basis)
  have h_step_hyp_43754 : IsPrimeSpectrumPropPred20 w' T' O :=
    val_prop_of_prime_spectrum_lem s v a' ψ' w' T' hsq hw' (by rw [h_step_hyp_26376]; exact hE.matrix_linear_dvd_of_ideal_prime_lem)
  have h_step_hyp_56524 : ∀ x : K', ∃ c : L', O.valuation x = O.valuation (algebraMap L' K' c) := by
    intro x
    obtain ⟨c, hc⟩ := zmodDef_48 x
    refine ⟨c, (h_zmod_eq_hyp_14.val_eq).1 ?_⟩
    rw [Valuation.comap_apply, Valuation.comap_apply, hsq, hE.place.const, hc]
  have hres : ∀ x ∈ O, ∃ q : K'[X], (∀ i, q.coeff i ∈ O ∧
      q.coeff i ∈ IntermediateField.adjoin L' (Set.range T')) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hqc, polynomial_rings_eq_lem_1442, polynomial_rings_eq_lem_774⟩ := hE.IsMvpolyPolyExistsPred114 (ψ' x) ((hO x).1 hx)
    have polynomial_rings_eq_lem_148 : Subfield.closure (Set.range T) = (Subfield.closure (Set.range T')).map ψ' := by
      rw [RingHom.map_field_closure, ← Set.range_comp, h_step_hyp_26376]
    have hlift : q ∈ Polynomial.lifts ψ' := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have h := (hqc n).1
      rw [polynomial_rings_eq_lem_148] at h
      obtain ⟨d, -, hd⟩ := h
      exact ⟨d, hd⟩
    obtain ⟨q', rfl⟩ := Polynomial.mem_lifts _ |>.1 hlift
    refine ⟨q', fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hO, ← Polynomial.coeff_map]
      exact (hqc i).2
    · have h := (hqc i).1
      rw [Polynomial.coeff_map, polynomial_rings_eq_lem_148] at h
      obtain ⟨d, hd, hde⟩ := h
      rw [← ψ'.injective hde]
      exact (Subfield.closure_le.2 fun y hy => IntermediateField.subset_adjoin L' _ hy) hd
    · rw [← map_one O.valuation, ← h_zmod_eq_hyp_14.lt_iff_lt, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      rwa [map_one]
    · rw [← map_one O.valuation, ← h_zmod_eq_hyp_14.val_eq, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map]
      rwa [map_one]
  obtain ⟨O', h_eq_hyp_4800, h_step_hyp_260⟩ :=
    Neron.core_arithmetic_eq_lem_972 L' K' g w' O T' hbasis.1 hbasis.2 h_step_hyp_43754 h_step_hyp_56524 hres
  refine ⟨L', K', _, _, _, _, _, b, a', ψ', w', O', T', φ', hcomp, hab, h_step_hyp_48136, hψ, hw', h_step_hyp_260, h_step_hyp_26376, hφ', fun x => ?_⟩
  rw [← SetLike.mem_coe, h_eq_hyp_4800]
  exact hO x

public theorem artin_galois_eq_lem_5040 : IsCoreArithmeticEqPred1806 := ArtinGaloisNs170.artin_galois_eq_lem_9310 ArtinGaloisNs170.artin_galois_eq_lem_4036

end Arithmetic2.AbelianHeights.Dual
