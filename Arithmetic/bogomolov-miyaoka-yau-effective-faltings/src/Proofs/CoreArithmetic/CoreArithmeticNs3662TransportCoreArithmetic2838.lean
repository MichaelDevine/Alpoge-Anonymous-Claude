import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

section Transport

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] [MatrixLinearNs232 k E]

omit [MatrixLinearNs232 k E] in
private theorem core_arithmetic_prop_lem_2838 (Q : Place k E) (σ : E ≃ₐ[F] E) :
    (Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 (k := k) σ)).IsPolynomialRingsLePred F = Q.IsPolynomialRingsLePred F := by
  apply Place.matrix_linear_eq_lem_12806
  ext a
  simp [Place.IsPolynomialRingsLePred, Place.convex_measure_le_lem_14, CoreArithmeticValuesNs2.artinGaloisDef_32, ValuationSubring.mem_comap]

omit [FiniteDimensional F E] [MatrixLinearNs232 k F] in
private theorem core_arithmetic_prop_lem_250 (Q : Place k E) (σ : E ≃ₐ[F] E) :
    (Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 (k := k) σ.symm)).convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) = Q := by
  apply Place.matrix_linear_eq_lem_12806
  ext a
  simp [Place.convex_measure_le_lem_14, CoreArithmeticValuesNs2.artinGaloisDef_32, ValuationSubring.mem_comap]

omit [Algebra k F] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [MatrixLinearNs232 k F] in
private theorem sum_prod_mem_lem_162 (hM : ArtinGaloisStruct316) (Q : Place k E) {ι : Type} (s : Finset ι) (g : ι → E)
    (hg : ∀ i ∈ s, g i ≠ 0) : Q.nat_deg_exists_lem (∏ i ∈ s, g i) = ∑ i ∈ s, Q.nat_deg_exists_lem (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Q.artin_galois_eq_zero_lem_10 hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k E Q _ _ (hg j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

end Transport

theorem core_arithmetic_eq_lem_13506 : IsArtinGaloisEqPred348 := by
  intro h_step_hyp_6654 h_step_hyp_41266 h_step_hyp_37424 h_le_hyp_5486 h_step_hyp_58122 hM hA _ h_mem_hyp_1476 k F E _ _ _ _ _ _ _ _ _ _ _ Q Q' hQ
  by_contra coeff_ne_zero_of_val_lem
  simp only [not_exists] at coeff_ne_zero_of_val_lem
  let abelian_heights_le_lem_94 : Finset (Place k E) :=
    Finset.univ.image fun σ : E ≃ₐ[F] E => Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ)
  have hmem : ∀ σ : E ≃ₐ[F] E, Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) ∈ abelian_heights_le_lem_94 :=
    fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  have hbelow : ∀ R ∈ abelian_heights_le_lem_94, R.IsPolynomialRingsLePred F = Q.IsPolynomialRingsLePred F := by
    intro R hR
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hR
    exact core_arithmetic_prop_lem_2838 Q σ
  have h_step_hyp_28430 : Q' ∉ abelian_heights_le_lem_94 := by
    intro h
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp h
    exact coeff_ne_zero_of_val_lem σ hσ
  obtain ⟨S, hS, -⟩ := h_step_hyp_6654 k F E (Q.IsPolynomialRingsLePred F)
  obtain ⟨f, hf⟩ := h_step_hyp_37424 k E S (fun R => if R ∈ abelian_heights_le_lem_94 then 1 else 0) (fun _ => 1)
  have h_mem_hyp_2626 : ∀ R ∈ abelian_heights_le_lem_94, R.suppSumProdDef 1 (f - 1) := fun R hR => by
    simpa [hR] using hf R ((hS R).1 (hbelow R hR))
  have h_step_hyp_56858 : Q'.suppSumProdDef 1 f := by simpa [h_step_hyp_28430] using hf Q' ((hS Q').1 hQ.symm)
  have h_step_hyp_46906 : ∀ R, R.IsPolynomialRingsLePred F = Q.IsPolynomialRingsLePred F → R ∉ abelian_heights_le_lem_94 → R.suppSumProdDef 1 f := fun R hR hR' => by
    simpa [hR'] using hf R ((hS R).1 hR)
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    intro h0
    rcases h_mem_hyp_2626 _ (hmem 1) with h | h
    · rw [h0] at h
      norm_num at h
    · rw [h0, zero_sub, Place.artin_galois_eq_lem_102 _ hM, Place.artin_galois_eq_zero_lem_10 _ hM] at h
      omega
  have hR1 : ∀ R : Place k E, R.suppSumProdDef 0 (1 : E) := fun R => Or.inr (by rw [R.artin_galois_eq_zero_lem_10 hM])
  have h_mem_hyp_1074 : ∀ R ∈ abelian_heights_le_lem_94, R.nat_deg_exists_lem f = 0 := by
    intro R hR
    have h0 : R.suppSumProdDef 0 f := by
      have := hA k E R 0 _ _ (R.sum_mem_lem_1812 (by norm_num) (h_mem_hyp_2626 R hR)) (hR1 R)
      rwa [sub_add_cancel] at this
    have h_deriv_hyp_28 : 0 ≤ R.nat_deg_exists_lem f := h0.resolve_left core_arithmetic_eq_zero_lem_46
    by_contra h_step_hyp_11710
    have h1 : R.suppSumProdDef 1 f := Or.inr (by omega)
    have h2 := R.matrix_linear_eq_lem_4472 hM hA h1 (h_mem_hyp_2626 R hR)
    rw [sub_sub_cancel] at h2
    rcases h2 with h | h
    · exact one_ne_zero h
    · rw [R.artin_galois_eq_zero_lem_10 hM] at h
      omega
  have h_step_hyp_22914 : ∀ R : Place k E, R.IsPolynomialRingsLePred F = Q.IsPolynomialRingsLePred F → 0 ≤ R.nat_deg_exists_lem f := by
    intro R hR
    by_cases h_step_hyp_62336 : R ∈ abelian_heights_le_lem_94
    · rw [h_mem_hyp_1074 R h_step_hyp_62336]
    · have := (h_step_hyp_46906 R hR h_step_hyp_62336).resolve_left core_arithmetic_eq_zero_lem_46
      omega
  have val_fld_4070 : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr core_arithmetic_eq_zero_lem_46
  obtain ⟨S', hS', hPN⟩ := h_step_hyp_58122 k F E (Q.IsPolynomialRingsLePred F) f core_arithmetic_eq_zero_lem_46
  have h_lt_hyp_200 : 1 ≤ (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem (Algebra.norm F f) := by
    rw [hPN]
    calc (1 : ℤ) ≤ Q'.nat_deg_exists_lem f := h_step_hyp_56858.resolve_left core_arithmetic_eq_zero_lem_46
      _ ≤ ∑ R ∈ S', R.nat_deg_exists_lem f :=
        Finset.single_le_sum (f := fun R => R.nat_deg_exists_lem f) (fun R hR => h_step_hyp_22914 R ((hS' R).2 hR))
          ((hS' Q').1 hQ.symm)
  have h_le_hyp_4876 : Q.nat_deg_exists_lem (algebraMap F E (Algebra.norm F f)) = 0 := by
    rw [Algebra.norm_eq_prod_automorphisms, sum_prod_mem_lem_162 hM Q _ _ fun σ _ => (map_ne_zero σ).mpr core_arithmetic_eq_zero_lem_46]
    apply Finset.sum_eq_zero
    intro σ _
    have h := (h_le_hyp_5486 k E E (CoreArithmeticValuesNs2.artinGaloisDef_32 σ) (Q.convex_measure_le_lem_14 (CoreArithmeticValuesNs2.artinGaloisDef_32 σ.symm)) f).1
    rw [core_arithmetic_prop_lem_250] at h
    have hσ : (CoreArithmeticValuesNs2.artinGaloisDef_32 (k := k) σ).σ f = σ f := rfl
    rw [hσ] at h
    rw [h]
    exact h_mem_hyp_1074 _ (hmem σ.symm)
  have h_sum_eq_zero_hyp : Q.matrix_linear_ne_zero_lem_412 F ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ (Q.IsPolynomialRingsLePred F).R := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact (Q.IsPolynomialRingsLePred F).ne_top (eq_top_iff.mpr fun a _ => h a)
    have hPa : ¬ (Q.IsPolynomialRingsLePred F).suppSumProdDef 0 a := fun h => ha ((h_mem_hyp_1476 k F _ a).2 h)
    have ha0 : a ≠ 0 := fun h => hPa (Or.inl h)
    have hQa : ¬ Q.suppSumProdDef 0 (algebraMap F E a) :=
      fun h => ha (ValuationSubring.mem_comap.mpr ((h_mem_hyp_1476 k E Q _).2 h))
    have h2 := h_step_hyp_41266 k F E Q a ha0
    rw [h0] at h2
    exact hQa (Or.inr (by simp at h2; omega))
  rw [h_step_hyp_41266 k F E Q _ val_fld_4070] at h_le_hyp_4876
  have h1 : (1 : ℤ) ≤ Q.matrix_linear_ne_zero_lem_412 F := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_sum_eq_zero_hyp
  nlinarith

end Arithmetic2.CoreArithmeticNs3662
