import Proofs.PolynomialRings.PolynomialRingsNs656AbsEq634
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs656
open MvPolynomial CoreArithmeticNs3662 IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem polyNatDegDef (i j : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf j ≤ 1 := by
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp only [degreeOf_C, degreeOf_X]
  split_ifs <;> omega

theorem mvpoly_poly_coeff_eq_zero_lem_44 (i : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff 0 = -c := by
  rw [coeff_sub, coeff_C, coeff_X']
  simp

theorem coeff_eq_zero_of_mvpoly_poly_lem_66 (hP : IrredMvpolyPolyStruct) {u v : K} {D : ℕ}
    (H : ∀ y, aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) = 0 → y (0, 0) = 0) (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ j, p.degreeOf j ≤ D) (h0 : aeval ![u, v] p = 0) : p.coeff 0 = 0 := by
  have he := hP.combinatorics_graph_eq_lem_462 p D hp
  have := H _ (by rw [he]; exact h0)
  have hz : (Finsupp.equivFunOnFinite.symm ![(0, 0).1, (0, 0).2] : Fin 2 →₀ ℕ) = 0 := by
    ext k; fin_cases k <;> rfl
  simpa only [hz] using this

theorem matrix_linear_prop_lem_1264 (hC : LinearRecurrenceNs64) (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hP : IrredMvpolyPolyStruct) [MatrixLinearNs232 ℂ K] (u v : K)
    (D : ℕ) (hu : mvpolyPolyDef_1002 ℂ u < D) (core_arithmetic_eq_lem_15176 : mvpolyPolyDef_1002 ℂ v < D)
    (H : ∀ y, aeval ![u, v] (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) = 0 → y (0, 0) = 0) : ∃ P : Place ℂ K, P.suppSumProdDef 1 u ∧ P.suppSumProdDef 1 v := by
  have H' := coeff_eq_zero_of_mvpoly_poly_lem_66 hP H
  by_cases hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c
  · obtain ⟨G, hG, det_exists_lem_30, core_arithmetic_eq_lem_3242, core_arithmetic_exists_lem_828⟩ := mvpoly_poly_irred_iff_lem hC h_eq_hyp_4996 hP u v hnc
    have h_ne_zero_hyp_1506 : G.coeff 0 = 0 := H' G (fun j => by fin_cases j <;> simp <;> omega) ((det_exists_lem_30 G).2 dvd_rfl)
    let A := (Algebra.adjoin ℂ (Set.range ![u, v])).toSubring
    have hmem : ∀ j, ![u, v] j ∈ A := fun j => Algebra.subset_adjoin (Set.mem_range_self j)
    let I : Ideal A := Ideal.span {⟨u, hmem 0⟩, ⟨v, hmem 1⟩}
    have hI : I ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ I := by rw [h]; exact Submodule.mem_top
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
      have ha : (a : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := a.2
      have hb : (b : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := b.2
      rw [← MvPolynomial.aeval_range] at ha hb
      obtain ⟨matrix_linear_prop_lem_860, hqa⟩ := ha
      obtain ⟨artin_galois_exists_lem_488, hqb⟩ := hb
      have hK := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at hK
      have hp : aeval ![u, v] (matrix_linear_prop_lem_860 * X 0 + artin_galois_exists_lem_488 * X 1 - 1) = 0 := by
        simp only [map_sub, map_add, map_mul, aeval_X, map_one]
        have e1 : aeval ![u, v] matrix_linear_prop_lem_860 = a := hqa
        have e2 : aeval ![u, v] artin_galois_exists_lem_488 = b := hqb
        rw [e1, e2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hK, sub_self]
      obtain ⟨r, hr⟩ := (det_exists_lem_30 _).1 hp
      have := congrArg constantCoeff hr
      rw [map_mul, constantCoeff_eq G, h_ne_zero_hyp_1506, zero_mul] at this
      simp at this
    obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
    have hn : ∀ j, ![u, v] j ∈ B.nonunits := fun j => hIB ⟨⟨![u, v] j, hmem j⟩,
      Ideal.subset_span (by fin_cases j <;> simp), rfl⟩
    have coeff_ne_zero_of_val_lem : B ≠ ⊤ := by
      intro hB
      obtain ⟨j, hj⟩ : ∃ j, ∀ c : ℂ, ![u, v] j ≠ algebraMap ℂ K c := by
        rcases hnc with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      rcases (ValuationSubring.mem_nonunits_iff_or (A := B)).1 (hn j) with h | h
      · exact hj 0 (by rw [h, map_zero])
      · exact h (by rw [hB]; exact ValuationSubring.mem_top _)
    let P : Place ℂ K := ⟨B, fun c => hAB (Subalgebra.algebraMap_mem _ c), coeff_ne_zero_of_val_lem⟩
    have IsSumExistsPred28 : ∀ j, P.suppSumProdDef 1 (![u, v] j) := fun j =>
      polynomial_rings_prop_of_ideal_lem_4 hC P ((ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A := B)).1 (hn j))
    exact ⟨P, IsSumExistsPred28 0, IsSumExistsPred28 1⟩
  · push Not at hnc
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hnc
    have hD : 1 ≤ D := by omega
    have hc0 : c = 0 := by
      have := H' (X 0 - MvPolynomial.C c) (fun j => (polyNatDegDef 0 j c).trans hD) (by simp [hc])
      rw [mvpoly_poly_coeff_eq_zero_lem_44] at this; exact neg_eq_zero.1 this
    have core_arithmetic_exists_lem_828 : d = 0 := by
      have := H' (X 1 - MvPolynomial.C d) (fun j => (polyNatDegDef 1 j d).trans hD) (by simp [hd])
      rw [mvpoly_poly_coeff_eq_zero_lem_44] at this; exact neg_eq_zero.1 this
    haveI := hC.val_fld_5518 ℂ K
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place ℂ K))
    refine ⟨P, Or.inl ?_, Or.inl ?_⟩
    · rw [hc, hc0, map_zero]
    · rw [hd, core_arithmetic_exists_lem_828, map_zero]

end Arithmetic2.EffectiveForm.PolynomialRingsNs656
