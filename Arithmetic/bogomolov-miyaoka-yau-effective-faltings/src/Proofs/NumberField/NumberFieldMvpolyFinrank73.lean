module
public import Proofs.General.AuxLemmas725
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyMem13
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe56
public import Proofs.NumberField.NumberFieldMvpolyFinset8

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial AuxNs961 AuxNs2655

theorem aux_lem_2784 : AuxNs961 := by
  intro h_step_23741 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω aux_sym_446 hsize F E _ _ _ _ _ _ _ _ σ hσ hcard aux_sym_8921 z P hP h_step_20619
  classical
  have hz : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have := hP.aeval_lem_2 hρ i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.aux_lem_175
  have h_step_49849 : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : InteriorInternal ω.Λ z := ⟨o, hΛ, h_step_49849⟩
  set c := auxDef_8043 σ with h_step_47321
  have hc0 : ∀ s, c s ≠ 0 := fun s => Finsupp.mem_support_iff.1 (Finset.mem_filter.1 s.2.2).1
  have hc1 : ∀ s, c s ≠ 1 := fun s => (Finset.mem_filter.1 s.2.2).2
  set ω' := aux_decl_105 (cardCoeffDef_2 (auxDef_35 σ) ω) (aux_sym_104 k σ) with h_step_22505
  have hY : ∀ i, aeval (aux_sym_3969 z c) (Sum.elim (eqns ρ) (aux_sym_104 k σ) i) = 0 := by
    rintro (i | p)
    · exact aeval_eq_zero_lem_28 hρ hz hc0 hc1 i
    · simp only [Sum.elim_inr]
      rw [aeval_eq_of_mvpoly_lem_212]
      have h := (hP.aux_sym_7477 hσ).1 h_step_20619 p.2
      rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at h
      rw [(map_eq_zero_iff _ (algebraMap F E).injective).1 h, mul_zero]
  have h_step_55134 : InteriorInternal ω'.Λ (aux_sym_3969 z c) := of_finset_lem_286 hint c
  by_cases hs : ω'.AuxNs5216 fun j => algebraMap F (AlgebraicClosure F) (aux_sym_3969 z c j)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz i)
    obtain ⟨P', hP'⟩ : ∃ P' : G.AuxStruct13 (AlgebraicClosure F), P'.AuxNs346 z' :=
      AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 h_step_49849⟩
    obtain ⟨H', h_step_33698, h_step_17832⟩ := mem_of_mvpoly_alg_hom_lem_5 h_step_23741 hρ G hω hσ hP' hs
    let f : AlgebraicClosure F →ₐ[F] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E)
    let aux_sym_3939 : AlgebraicClosure F →ₐ[k] E := f.restrictScalars k
    have hPf : G.map hρ aux_sym_3939 P' = P := by
      refine AuxNs3590.AuxStruct13.AuxNs346.ext (G.aux_lem_17408 hρ aux_sym_3939 hP') ?_
      convert hP using 2 with l
      simp [aux_sym_3939, f, z']
    refine ⟨H'.map (G.map hρ aux_sym_3939), ?_, fun b hb => ?_⟩
    · haveI := h_step_33698
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.aux_lem_266 hρ aux_sym_3939))
        (AddSubgroup.equivMapOfInjective H' _ (G.aux_lem_266 hρ aux_sym_3939)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      have hQ := AuxNs3590.AuxStruct13.aux_lem_21389 (P' + b')
      refine ((G.aux_lem_17408 hρ aux_sym_3939 hQ).aux_sym_7477 hσ).2 fun i => ?_
      have h0 := (hQ.aux_sym_7477 hσ).1 (h_step_17832 b' hb') i
      have := congrArg f h0
      rw [map_zero, MvPolynomial.comp_aeval_apply] at this
      exact this
  · right
    have h1 := hoff (aux_sym_8316 g) k θ _ _ (Sum.elim (eqns ρ) (aux_sym_104 k σ))
      (of_mvpoly_lem_120 (aux_lem_33324 hρ) (of_mvpoly_lem_154 hσ)) ω'
      (of_mvpoly_lem_158 _ (aux_lem_14168 hω)) (aux_lem_31560 _ (aux_lem_3514 aux_sym_446))
      (of_number_field_mvpoly_lem_2 hsize hcard aux_sym_8921) F (aux_sym_3969 z c) hY h_step_55134 hs
    have h2 := aux_le_lem_2274 z c
    have h3 := finrank_log_le_of_mvpoly_lem ω ω' rfl z c hc0 hc1
    set d := finrank ℚ F
    set fs := aux_sym_8316 g
    set L := 1 + Real.log |(discr F : ℝ)|
    set H := ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)
    have hsum : ∑ s, (3 * logHeight₁ (c s) + (d : ℝ) * Real.log 2) =
        3 * ∑ s, logHeight₁ (c s) + (Fintype.card (auxDef_35 σ) : ℝ) * (d * Real.log 2) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ∑ s, logHeight₁ (c s) ≤ H := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (Finset.sum_coe_sort _ (fun α => logHeight₁ ((σ i).coeff α))).le.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_logHeight₁ _
    have hHs : 0 ≤ ∑ s, logHeight₁ (c s) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have h5 : (Fintype.card (auxDef_35 σ) : ℝ) ≤ fs := by exact_mod_cast card_le_lem_309 hcard hsize.2.2.2.1 aux_sym_8921
    have h_step_45713 : 0 ≤ ω.aux_sym_2182 z := finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
    have hD : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have aux_sym_7560 : Real.log 2 ≤ L := by have := Real.log_two_lt_d9; linarith
    have ha : (0 : ℝ) ≤ A fs := Nat.cast_nonneg _
    have hb : (0 : ℝ) ≤ B fs d := Nat.cast_nonneg _
    have e1 : (Fintype.card (auxDef_35 σ) : ℝ) * (d * Real.log 2) ≤ fs * d * L := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      have h_step_17229 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      rw [mul_assoc]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left aux_sym_7560 hd) (mul_nonneg hd h_step_17229) (Nat.cast_nonneg _)
    have e2 := mul_le_mul_of_nonneg_left h3 ha
    have aux_sym_7858 := mul_le_mul_of_nonneg_left e1 ha
    have aux_sym_755 := mul_le_mul_of_nonneg_left h4 ha
    have aux_sym_6595 := mul_nonneg ha h_step_45713
    show logHeight z ≤ ((3 * A fs : ℕ) : ℝ) * (ω.aux_sym_2182 z + H) + ((B fs d + A fs * fs * d : ℕ) : ℝ) * L
    push_cast
    rw [hsum] at e2
    linear_combination h2 + h1 + e2 + aux_sym_7858 + 3 * aux_sym_755 + 2 * aux_sym_6595

end AuxNs3019.AuxNs3294
