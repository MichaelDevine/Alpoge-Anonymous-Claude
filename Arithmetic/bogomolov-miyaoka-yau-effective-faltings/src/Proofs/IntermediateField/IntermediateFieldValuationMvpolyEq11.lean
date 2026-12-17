import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero3
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs4727

open Module AuxNs6291 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace AuxNs1351

variable {Ω J : Type} [Field Ω] [Fintype J] {r : ℕ}

omit [Fintype J] in
theorem sum_eq_lem_15 (σ : Fin r ≃ J) (d : J → Ω) (a : Fin r → Ω) (j : J) :
    (∑ i, a i • d (σ i) • Pi.single (σ i) (1 : Ω) : J → Ω) j = a (σ.symm j) * d j := by
  rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    have h : σ i ≠ j := fun h => hi (by simp [← h])
    simp [h.symm]
  · simp

theorem finset_of_valuation_nnreal_lem (σ : Fin r ≃ J) (b : Valuation Ω ℝ≥0) (m : J → ℝ≥0) (d : J → Ω)
    (hm : ∀ j, m j ≠ 0) (hd : ∀ j, b (d j) = m j) :
    AuxNs3290 b (fun z : J → Ω => Finset.univ.sup fun j => b (z j) / m j)
      (fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) := by
  intro a
  simp only [sum_eq_lem_15, map_mul, hd, mul_div_cancel_right₀ _ (hm _)]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ _)
  · have h := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using h

theorem submodule_lem (σ : Fin r ≃ J) (d : J → Ω) (hd : ∀ j, d j ≠ 0) :
    Submodule.span Ω (Set.range fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : Pi.single j (z j) =
      (z j * (d j)⁻¹) • (d (σ (σ.symm j)) • Pi.single (σ (σ.symm j)) (1 : Ω)) := by
    rw [Equiv.apply_symm_apply, smul_smul, inv_mul_cancel_right₀ (hd j)]
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.symm j, rfl⟩)

theorem eq_of_nnreal_lem_11 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x = aux_sym_6360 y) : x = y := by
  have h' : Real.log x = Real.log y := by simpa [aux_sym_6360] using h
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h'
  exact_mod_cast this

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem mem_of_finset_lem_55 (hA : ∀ p q : aux_sym_3292 L t → Prop, AuxNs1717 p → AuxNs1717 q → AuxNs1717 fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (p : ι → aux_sym_3292 L t → Prop) (h : ∀ j ∈ s, AuxNs1717 (p j)) :
    AuxNs1717 fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ j hj => by simp at hj⟩
  | insert j s hj ih =>
    obtain ⟨a, ha, hb⟩ := hA _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨a, ha, fun b hb' i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hb b hb').1
    · exact (hb b hb').2 i hi

end AuxNs1351

theorem AuxNs1351 : auxDef_11825 := by
  intro hB L Ω _ _ _ t ht J _ l hl
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht (J → Ω) (J → Ω) (J → Ω)
  let σ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  choose c hc0 hcb using fun j b => (hl j).1 b
  have h_step_17229 : ∀ j b, l j b ≠ 0 := fun j b => by
    rw [← hcb j b]; exact (Valuation.ne_zero_iff _).mpr (hc0 j b)
  choose h_step_24899 h_step_19525 using fun j => (hl j).2.1
  have : ∀ j, FiniteDimensional L⟮t⟯ (h_step_24899 j).1 := fun j => (h_step_24899 j).2
  let N : AuxNs345 L t := ⟨⨆ j, (h_step_24899 j).1, IntermediateField.finiteDimensional_iSup_of_finite⟩
  have h_step_41110 : ∀ j, (h_step_24899 j).1 ≤ N.1 := fun j => le_iSup (fun j => (h_step_24899 j).1) j
  let e₀ : Fin (Fintype.card J) → J → Ω := fun i => (fun _ : J => (1 : Ω)) (σ i) • Pi.single (σ i) 1
  have h_step_37728 : Submodule.span Ω (Set.range e₀) = ⊤ :=
    AuxNs1351.submodule_lem σ (fun _ : J => (1 : Ω)) fun _ => one_ne_zero
  have h_step_24555 : ∀ (a : Fin (Fintype.card J) → Ω) j, (∑ i, a i • e₀ i) j = a (σ.symm j) :=
      fun a j => by
    have h := AuxNs1351.sum_eq_lem_15 σ (fun _ : J => (1 : Ω)) a j
    rw [mul_one] at h; exact h
  have h_step_44515 : ∀ j (b b' : aux_sym_3292 L t), aux_sym_3292.aux_sym_7859 N b b' → l j b = l j b' := fun j b b' h =>
    AuxNs1351.eq_of_nnreal_lem_11 (h_step_17229 j b) (h_step_17229 j b') (h_step_19525 j b b' fun a ha => h a (h_step_41110 j ha))
  have aux_sym_1012 : AuxNs1126 (aux_decl_431 l) (⊤ : Submodule Ω (J → Ω)) := by
    refine ⟨fun b => ⟨_, _, AuxNs1351.submodule_lem σ (fun j => c j b) fun j => hc0 j b,
      AuxNs1351.finset_of_valuation_nnreal_lem σ b.1 (fun j => l j b) (fun j => c j b) (fun j => h_step_17229 j b) fun j => hcb j b⟩,
      N, _, e₀, h_step_37728, ?_, ?_⟩
    · intro γ b b' h_step_27897 a
      have hs : aux_sym_3292.aux_sym_7859 N b b' := fun x hx => by
        rw [h_step_27897 x]; congr 1; exact (γ.commutes ⟨x, hx⟩).symm
      have hl' : ∀ j, l j b' = l j b := fun j => (h_step_44515 j b b' hs).symm
      show (Finset.univ.sup fun j => b'.1 ((∑ i, a i • e₀ i) j) / l j b') =
        Finset.univ.sup fun j => b.1 ((∑ i, γ (a i) • e₀ i) j) / l j b
      have h_step_29654 : ∀ x, b'.1 x = b.1 (γ x) := h_step_27897
      simp only [h_step_24555, h_step_29654, hl']
    · obtain ⟨a, ha, hab⟩ := AuxNs1351.mem_of_finset_lem_55 hM.both Finset.univ (fun j b => aux_sym_6360 (l j b) = 0)
        fun j _ => (hl j).2.2
      refine ⟨a, ha, fun b hb => ?_⟩
      have h1 : ∀ j, l j b = 1 := fun j =>
        AuxNs1351.eq_of_nnreal_lem_11 (h_step_17229 j b) one_ne_zero ((hab b hb j (Finset.mem_univ j)).trans aux_sym_1385.symm)
      exact AuxNs1351.finset_of_valuation_nnreal_lem σ b.1 (fun j => l j b) (fun _ => 1) (fun j => h_step_17229 j b) fun j => by simp [h1]
  refine ⟨aux_sym_1012, ?_⟩
  have hli : LinearIndependent Ω e₀ := by
    have h : e₀ = fun i => Pi.basisFun Ω J (σ i) := by funext i; simp [e₀]
    rw [h]; exact (Pi.basisFun Ω J).linearIndependent.comp _ σ.injective
  obtain ⟨-, aux_sym_8921, -⟩ := hD.basis (aux_decl_431 l) _ e₀ (by rw [h_step_37728]; exact aux_sym_1012) hli
  rw [h_step_37728] at aux_sym_8921
  have hvol : ∀ b : aux_sym_3292 L t, aux_sym_6360 (aux_sym_10069 Ω (aux_decl_431 l b) e₀) = -∑ j, aux_sym_6360 (l j b) := by
    intro b
    have h_step_2341 := AuxNs1351.finset_of_valuation_nnreal_lem σ b.1 (fun j => l j b) (fun j => c j b) (fun j => h_step_17229 j b)
      fun j => hcb j b
    have h := (hB.2.norm Ω (J → Ω) (J → Ω) b.1).aux_sym_3275 _ _ _
      (Matrix.diagonal fun i => (c (σ i) b)⁻¹) h_step_2341
    have he : (fun i => ∑ k, Matrix.diagonal (fun i => (c (σ i) b)⁻¹) i k •
        (fun j => c j b) (σ k) • Pi.single (σ k) (1 : Ω)) = e₀ := by
      funext i
      simp [Matrix.diagonal_apply, smul_smul, inv_mul_cancel₀ (hc0 _ b), e₀]
    rw [he] at h
    have h' : aux_sym_10069 Ω (aux_decl_431 l b) e₀ = b.1 (Matrix.diagonal fun i => (c (σ i) b)⁻¹).det := h
    rw [h', Matrix.det_diagonal, map_prod, sum_prod_eq_of_nnreal_lem _ _ fun i _ => by
      rw [map_inv₀, hcb]; exact inv_ne_zero (h_step_17229 _ b)]
    simp only [map_inv₀, hcb, aux_eq_lem_503, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp σ (fun j => aux_sym_6360 (l j b))]
  have h_step_55675 : (fun b => aux_sym_6360 (aux_sym_10069 Ω (aux_decl_431 l b) e₀)) = (-1 : ℝ) • ∑ j, fun b => aux_sym_6360 (l j b) := by
    funext b; simp [hvol b, Finset.sum_apply]
  obtain ⟨hs, hsum⟩ := hM.fld_1035.aux_sym_39 hM.both Finset.univ (fun j b => aux_sym_6360 (l j b)) fun j _ => (hl j).2
  rw [aux_sym_8921, h_step_55675, hM.fld_1035.smul _ _ hs, hsum]
  ring

end aux_sym_5167.AuxNs6225.AuxNs4727
