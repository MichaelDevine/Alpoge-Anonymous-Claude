import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

section Transport

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E]

omit [AuxNs699 k E] in
private theorem eq_of_alg_hom_lem_218 (Q : aux_sym_9762 k E) (σ : E ≃ₐ[F] E) :
    (Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef (k := k) σ)).aux_sym_277 F = Q.aux_sym_277 F := by
  apply aux_sym_9762.aux_eq_lem_15170
  ext a
  simp [aux_sym_9762.aux_sym_277, aux_sym_9762.aux_sym_166, AuxNs1877.ringHomAlgHomDef, ValuationSubring.mem_comap]

omit [FiniteDimensional F E] [AuxNs699 k F] in
private theorem eq_of_alg_hom_lem_13 (Q : aux_sym_9762 k E) (σ : E ≃ₐ[F] E) :
    (Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef (k := k) σ.symm)).aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ) = Q := by
  apply aux_sym_9762.aux_eq_lem_15170
  ext a
  simp [aux_sym_9762.aux_sym_166, AuxNs1877.ringHomAlgHomDef, ValuationSubring.mem_comap]

omit [Algebra k F] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] in
private theorem prod_of_finset_lem_6 (hM : auxDef_6758) (Q : aux_sym_9762 k E) {ι : Type} (s : Finset ι) (g : ι → E)
    (hg : ∀ i ∈ s, g i ≠ 0) : Q.aux_sym_61 (∏ i ∈ s, g i) = ∑ i ∈ s, Q.aux_sym_61 (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Q.aux_lem_603 hM]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hM k E Q _ _ (hg j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

end Transport

theorem aux_lem_17435 : auxDef_2340 := by
  intro h_step_5812 h_step_36433 h_step_33040 h_step_19766 h_step_51424 hM hA _ h_step_18265 k F E _ _ _ _ _ _ _ _ _ _ _ Q Q' hQ
  by_contra aux_sym_8036
  simp only [not_exists] at aux_sym_8036
  let aux_sym_1032 : Finset (aux_sym_9762 k E) :=
    Finset.univ.image fun σ : E ≃ₐ[F] E => Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ)
  have hmem : ∀ σ : E ≃ₐ[F] E, Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ) ∈ aux_sym_1032 :=
    fun σ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  have hbelow : ∀ R ∈ aux_sym_1032, R.aux_sym_277 F = Q.aux_sym_277 F := by
    intro R hR
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hR
    exact eq_of_alg_hom_lem_218 Q σ
  have h_step_25134 : Q' ∉ aux_sym_1032 := by
    intro h
    obtain ⟨σ, -, hσ⟩ := Finset.mem_image.mp h
    exact aux_sym_8036 σ hσ
  obtain ⟨S, hS, -⟩ := h_step_5812 k F E (Q.aux_sym_277 F)
  obtain ⟨f, hf⟩ := h_step_33040 k E S (fun R => if R ∈ aux_sym_1032 then 1 else 0) (fun _ => 1)
  have h_step_33825 : ∀ R ∈ aux_sym_1032, R.aux_decl_218 1 (f - 1) := fun R hR => by
    simpa [hR] using hf R ((hS R).1 (hbelow R hR))
  have h_step_50331 : Q'.aux_decl_218 1 f := by simpa [h_step_25134] using hf Q' ((hS Q').1 hQ.symm)
  have h_step_41437 : ∀ R, R.aux_sym_277 F = Q.aux_sym_277 F → R ∉ aux_sym_1032 → R.aux_decl_218 1 f := fun R hR hR' => by
    simpa [hR'] using hf R ((hS R).1 hR)
  have aux_sym_706 : f ≠ 0 := by
    intro h0
    rcases h_step_33825 _ (hmem 1) with h | h
    · rw [h0] at h
      norm_num at h
    · rw [h0, zero_sub, aux_sym_9762.aux_sym_285 _ hM, aux_sym_9762.aux_lem_603 _ hM] at h
      omega
  have hR1 : ∀ R : aux_sym_9762 k E, R.aux_decl_218 0 (1 : E) := fun R => Or.inr (by rw [R.aux_lem_603 hM])
  have h_step_13366 : ∀ R ∈ aux_sym_1032, R.aux_sym_61 f = 0 := by
    intro R hR
    have h0 : R.aux_decl_218 0 f := by
      have := hA k E R 0 _ _ (R.aux_lem_27824 (by norm_num) (h_step_33825 R hR)) (hR1 R)
      rwa [sub_add_cancel] at this
    have h_step_51736 : 0 ≤ R.aux_sym_61 f := h0.resolve_left aux_sym_706
    by_contra h_step_10306
    have h1 : R.aux_decl_218 1 f := Or.inr (by omega)
    have h2 := R.aux_sym_3675 hM hA h1 (h_step_33825 R hR)
    rw [sub_sub_cancel] at h2
    rcases h2 with h | h
    · exact one_ne_zero h
    · rw [R.aux_lem_603 hM] at h
      omega
  have h_step_20291 : ∀ R : aux_sym_9762 k E, R.aux_sym_277 F = Q.aux_sym_277 F → 0 ≤ R.aux_sym_61 f := by
    intro R hR
    by_cases h_step_55195 : R ∈ aux_sym_1032
    · rw [h_step_13366 R h_step_55195]
    · have := (h_step_41437 R hR h_step_55195).resolve_left aux_sym_706
      omega
  have aux_sym_6804 : Algebra.norm F f ≠ 0 := Algebra.norm_ne_zero_iff.mpr aux_sym_706
  obtain ⟨S', hS', hPN⟩ := h_step_51424 k F E (Q.aux_sym_277 F) f aux_sym_706
  have h_step_5230 : 1 ≤ (Q.aux_sym_277 F).aux_sym_61 (Algebra.norm F f) := by
    rw [hPN]
    calc (1 : ℤ) ≤ Q'.aux_sym_61 f := h_step_50331.resolve_left aux_sym_706
      _ ≤ ∑ R ∈ S', R.aux_sym_61 f :=
        Finset.single_le_sum (f := fun R => R.aux_sym_61 f) (fun R hR => h_step_20291 R ((hS' R).2 hR))
          ((hS' Q').1 hQ.symm)
  have h_step_17581 : Q.aux_sym_61 (algebraMap F E (Algebra.norm F f)) = 0 := by
    rw [Algebra.norm_eq_prod_automorphisms, prod_of_finset_lem_6 hM Q _ _ fun σ _ => (map_ne_zero σ).mpr aux_sym_706]
    apply Finset.sum_eq_zero
    intro σ _
    have h := (h_step_19766 k E E (AuxNs1877.ringHomAlgHomDef σ) (Q.aux_sym_166 (AuxNs1877.ringHomAlgHomDef σ.symm)) f).1
    rw [eq_of_alg_hom_lem_13] at h
    have hσ : (AuxNs1877.ringHomAlgHomDef (k := k) σ).σ f = σ f := rfl
    rw [hσ] at h
    rw [h]
    exact h_step_13366 _ (hmem σ.symm)
  have h_step_5122 : Q.aux_sym_5212 F ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ : ∃ a : F, a ∉ (Q.aux_sym_277 F).R := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact (Q.aux_sym_277 F).ne_top (eq_top_iff.mpr fun a _ => h a)
    have hPa : ¬ (Q.aux_sym_277 F).aux_decl_218 0 a := fun h => ha ((h_step_18265 k F _ a).2 h)
    have ha0 : a ≠ 0 := fun h => hPa (Or.inl h)
    have hQa : ¬ Q.aux_decl_218 0 (algebraMap F E a) :=
      fun h => ha (ValuationSubring.mem_comap.mpr ((h_step_18265 k E Q _).2 h))
    have h2 := h_step_36433 k F E Q a ha0
    rw [h0] at h2
    exact hQa (Or.inr (by simp at h2; omega))
  rw [h_step_36433 k F E Q _ aux_sym_6804] at h_step_17581
  have h1 : (1 : ℤ) ≤ Q.aux_sym_5212 F := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_step_5122
  nlinarith

end aux_sym_5167.AuxNs6291
