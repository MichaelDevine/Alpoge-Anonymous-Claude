import Proofs.MvPolynomial.MvpolyIdealLocalRing8
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs2059
open MvPolynomial AuxNs6291 IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem aux_decl_550 (i j : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf j ≤ 1 := by
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp only [degreeOf_C, degreeOf_X]
  split_ifs <;> omega

theorem mvpoly_complex_eq_lem_14 (i : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff 0 = -c := by
  rw [coeff_sub, coeff_C, coeff_X']
  simp

theorem coeff_eq_zero_of_mvpoly_complex_lem_4 (hP : MvpolyComplexCoeffStruct) {u v : K} {D : ℕ}
    (H : ∀ y, aeval ![u, v] (aux_sym_5331 D y) = 0 → y (0, 0) = 0) (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ j, p.degreeOf j ≤ D) (h0 : aeval ![u, v] p = 0) : p.coeff 0 = 0 := by
  have he := hP.aux_sym_1139 p D hp
  have := H _ (by rw [he]; exact h0)
  have hz : (Finsupp.equivFunOnFinite.symm ![(0, 0).1, (0, 0).2] : Fin 2 →₀ ℕ) = 0 := by
    ext k; fin_cases k <;> rfl
  simpa only [hz] using this

theorem complex_exists_of_aeval_lem (hC : AuxNs2638) (h_step_28935 : auxDef_4562) (hP : MvpolyComplexCoeffStruct) [AuxNs699 ℂ K] (u v : K)
    (D : ℕ) (hu : aux_sym_7568 ℂ u < D) (aux_sym_6589 : aux_sym_7568 ℂ v < D)
    (H : ∀ y, aeval ![u, v] (aux_sym_5331 D y) = 0 → y (0, 0) = 0) : ∃ P : aux_sym_9762 ℂ K, P.aux_decl_218 1 u ∧ P.aux_decl_218 1 v := by
  have H' := coeff_eq_zero_of_mvpoly_complex_lem_4 hP H
  by_cases hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c
  · obtain ⟨G, hG, aux_sym_5181, aux_sym_1538, aux_sym_6653⟩ := mvpoly_complex_iff_of_alg_hom_lem hC h_step_28935 hP u v hnc
    have h_step_41509 : G.coeff 0 = 0 := H' G (fun j => by fin_cases j <;> simp <;> omega) ((aux_sym_5181 G).2 dvd_rfl)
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
      obtain ⟨aux_sym_4055, hqa⟩ := ha
      obtain ⟨aux_sym_5581, hqb⟩ := hb
      have hK := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at hK
      have hp : aeval ![u, v] (aux_sym_4055 * X 0 + aux_sym_5581 * X 1 - 1) = 0 := by
        simp only [map_sub, map_add, map_mul, aeval_X, map_one]
        have e1 : aeval ![u, v] aux_sym_4055 = a := hqa
        have e2 : aeval ![u, v] aux_sym_5581 = b := hqb
        rw [e1, e2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hK, sub_self]
      obtain ⟨r, hr⟩ := (aux_sym_5181 _).1 hp
      have := congrArg constantCoeff hr
      rw [map_mul, constantCoeff_eq G, h_step_41509, zero_mul] at this
      simp at this
    obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
    have hn : ∀ j, ![u, v] j ∈ B.nonunits := fun j => hIB ⟨⟨![u, v] j, hmem j⟩,
      Ideal.subset_span (by fin_cases j <;> simp), rfl⟩
    have aux_sym_8036 : B ≠ ⊤ := by
      intro hB
      obtain ⟨j, hj⟩ : ∃ j, ∀ c : ℂ, ![u, v] j ≠ algebraMap ℂ K c := by
        rcases hnc with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      rcases (ValuationSubring.mem_nonunits_iff_or (A := B)).1 (hn j) with h | h
      · exact hj 0 (by rw [h, map_zero])
      · exact h (by rw [hB]; exact ValuationSubring.mem_top _)
    let P : aux_sym_9762 ℂ K := ⟨B, fun c => hAB (Subalgebra.algebraMap_mem _ c), aux_sym_8036⟩
    have aux_sym_1561 : ∀ j, P.aux_decl_218 1 (![u, v] j) := fun j =>
      of_complex_lem_148 hC P ((ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A := B)).1 (hn j))
    exact ⟨P, aux_sym_1561 0, aux_sym_1561 1⟩
  · push Not at hnc
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hnc
    have hD : 1 ≤ D := by omega
    have hc0 : c = 0 := by
      have := H' (X 0 - MvPolynomial.C c) (fun j => (aux_decl_550 0 j c).trans hD) (by simp [hc])
      rw [mvpoly_complex_eq_lem_14] at this; exact neg_eq_zero.1 this
    have aux_sym_6653 : d = 0 := by
      have := H' (X 1 - MvPolynomial.C d) (fun j => (aux_decl_550 1 j d).trans hD) (by simp [hd])
      rw [mvpoly_complex_eq_lem_14] at this; exact neg_eq_zero.1 this
    haveI := hC.fld_2430 ℂ K
    obtain ⟨P⟩ := (inferInstance : Nonempty (aux_sym_9762 ℂ K))
    refine ⟨P, Or.inl ?_, Or.inl ?_⟩
    · rw [hc, hc0, map_zero]
    · rw [hd, aux_sym_6653, map_zero]

end aux_sym_5167.aux_sym_7037.AuxNs2059
