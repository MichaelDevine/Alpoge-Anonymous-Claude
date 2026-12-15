module
public import Proofs.CoreArithmetic.LogCotangentPolynomialRingsNs284
public import Proofs.ArtinGalois.PolynomialRingsNs284ArtinGaloisMvpoly
public import Proofs.WittSubspace.PolynomialRingsNs284LogHeightLe
public import Proofs.PolynomialRings.PolynomialRingsNs284SizedPolynomialRings1226

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial PolynomialRingsNs284 PolynomialRingsNs854

theorem abelian_heights_eq_zero_lem_16 : PolynomialRingsNs284 := by
  intro h_step_hyp_26852 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω polynomial_rings_eq_lem_148 hsize F E _ _ _ _ _ _ _ _ σ hσ hcard IsPolyCoeffNatDegLePred6 z P hP h_step_hyp_23300
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have := hP.mvpoly_poly_iff_lem_6 hρ i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.polynomial_rings_eq_lem_40
  have h_coeff_ne_hyp : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : Interior ω.Λ z := ⟨o, hΛ, h_coeff_ne_hyp⟩
  set c := mvpolyPolyCoeffDef_34 σ with h_step_hyp_53444
  have hc0 : ∀ s, c s ≠ 0 := fun s => Finsupp.mem_support_iff.1 (Finset.mem_filter.1 s.2.2).1
  have hc1 : ∀ s, c s ≠ 1 := fun s => (Finset.mem_filter.1 s.2.2).2
  set ω' := core_arithmetic_prop_of_inj_lem (polynomialRingsDef_1166 (ConvexMeasureStruct σ) ω) (mvpolyPolyAbsDef k σ) with h_step_hyp_25444
  have hY : ∀ i, aeval (schemesCurvesDef_318 z c) (Sum.elim (eqns ρ) (mvpolyPolyAbsDef k σ) i) = 0 := by
    rintro (i | p)
    · exact polynomial_rings_eq_zero_lem_446 hρ hz hc0 hc1 i
    · simp only [Sum.elim_inr]
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1170]
      have h := (hP.ideal_iff_lem_104 hσ).1 h_step_hyp_23300 p.2
      rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at h
      rw [(map_eq_zero_iff _ (algebraMap F E).injective).1 h, mul_zero]
  have h_step_hyp_62276 : Interior ω'.Λ (schemesCurvesDef_318 z c) := polynomial_rings_prop_lem_1472 hint c
  by_cases hs : ω'.WittSubspaceNs904 fun j => algebraMap F (AlgebraicClosure F) (schemesCurvesDef_318 z c j)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz i)
    obtain ⟨P', hP'⟩ : ∃ P' : G.CoreArithmeticNs62 (AlgebraicClosure F), P'.ConvexMeasureNs74 z' :=
      PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 h_coeff_ne_hyp⟩
    obtain ⟨H', h_step_hyp_38160, h_step_hyp_20160⟩ := artin_galois_prop_of_mvpoly_poly_lem_144 h_step_hyp_26852 hρ G hω hσ hP' hs
    let f : AlgebraicClosure F →ₐ[F] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E)
    let matrix_linear_le_lem_842 : AlgebraicClosure F →ₐ[k] E := f.restrictScalars k
    have hPf : G.map hρ matrix_linear_le_lem_842 P' = P := by
      refine PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (G.polynomial_rings_eq_lem_3870 hρ matrix_linear_le_lem_842 hP') ?_
      convert hP using 2 with l
      simp [matrix_linear_le_lem_842, f, z']
    refine ⟨H'.map (G.map hρ matrix_linear_le_lem_842), ?_, fun b hb => ?_⟩
    · haveI := h_step_hyp_38160
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.matrix_linear_eq_lem_104 hρ matrix_linear_le_lem_842))
        (AddSubgroup.equivMapOfInjective H' _ (G.matrix_linear_eq_lem_104 hρ matrix_linear_le_lem_842)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      have hQ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 (P' + b')
      refine ((G.polynomial_rings_eq_lem_3870 hρ matrix_linear_le_lem_842 hQ).ideal_iff_lem_104 hσ).2 fun i => ?_
      have h0 := (hQ.ideal_iff_lem_104 hσ).1 (h_step_hyp_20160 b' hb') i
      have := congrArg f h0
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      exact this
  · right
    have h1 := hoff (abelianHeightsDef_646 g) k θ _ _ (Sum.elim (eqns ρ) (mvpolyPolyAbsDef k σ))
      (polynomial_rings_prop_of_mvpoly_poly_lem_326 (abs_eq_lem_1554 hρ) (polynomial_rings_prop_of_mvpoly_poly_lem_418 hσ)) ω'
      (polynomial_rings_prop_of_mvpoly_poly_lem_426 _ (polynomial_rings_eq_lem_3146 hω)) (convex_measure_prop_lem_1718 _ (polynomial_rings_eq_lem_736 polynomial_rings_eq_lem_148))
      (polynomial_rings_prop_of_mvpoly_poly_lem_86 hsize hcard IsPolyCoeffNatDegLePred6) F (schemesCurvesDef_318 z c) hY h_step_hyp_62276 hs
    have h2 := log_height_le_lem_30 z c
    have h3 := log_height_finrank_le_of_mvpoly_poly_lem_24 ω ω' rfl z c hc0 hc1
    set d := finrank ℚ F
    set fs := abelianHeightsDef_646 g
    set L := 1 + Real.log |(discr F : ℝ)|
    set H := ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)
    have hsum : ∑ s, (3 * logHeight₁ (c s) + (d : ℝ) * Real.log 2) =
        3 * ∑ s, logHeight₁ (c s) + (Fintype.card (ConvexMeasureStruct σ) : ℝ) * (d * Real.log 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ∑ s, logHeight₁ (c s) ≤ H := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.sum_coe_sort _ (fun α => logHeight₁ ((σ i).coeff α))).le.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_logHeight₁ _
    have hHs : 0 ≤ ∑ s, logHeight₁ (c s) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have h5 : (Fintype.card (ConvexMeasureStruct σ) : ℝ) ≤ fs := by exact_mod_cast polynomial_rings_le_lem_1370 hcard hsize.2.2.2.1 IsPolyCoeffNatDegLePred6
    have h_step_hyp_51620 : 0 ≤ ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ L := by have := Real.log_two_lt_d9; linarith
    have ha : (0 : ℝ) ≤ A fs := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ B fs d := Nat.cast_nonneg _
    have e1 : (Fintype.card (ConvexMeasureStruct σ) : ℝ) * (d * Real.log 2) ≤ fs * d * L := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have h_ne_zero_hyp_608 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rw [mul_assoc]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 hd) (mul_nonneg hd h_ne_zero_hyp_608) (Nat.cast_nonneg _)
    have e2 := mul_le_mul_of_nonneg_left h3 ha
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left e1 ha
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left h4 ha
    have matrix_linear_eq_lem_8308 := mul_nonneg ha h_step_hyp_51620
    show logHeight z ≤ ((3 * A fs : ℕ) : ℝ) * (ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z + H) + ((B fs d + A fs * fs * d : ℕ) : ℝ) * L
    push_cast
    rw [hsum] at e2
    linear_combination h2 + h1 + e2 + matrix_linear_eq_lem_9940 + 3 * matrix_linear_eq_lem_662 + 2 * matrix_linear_eq_lem_8308

end Corollaries.LogCotangent
