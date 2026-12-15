import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace MatrixLinearNs508

variable {Ω J : Type} [Field Ω] [Fintype J] {r : ℕ}

omit [Fintype J] in
theorem sum_eq_lem_64 (σ : Fin r ≃ J) (d : J → Ω) (a : Fin r → Ω) (j : J) :
    (∑ i, a i • d (σ i) • Pi.single (σ i) (1 : Ω) : J → Ω) j = a (σ.symm j) * d j := by
  rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    have h : σ i ≠ j := fun h => hi (by simp [← h])
    simp [h.symm]
  · simp

theorem matrix_linear_eq_lem_962 (σ : Fin r ≃ J) (b : Valuation Ω ℝ≥0) (m : J → ℝ≥0) (d : J → Ω)
    (hm : ∀ j, m j ≠ 0) (hd : ∀ j, b (d j) = m j) :
    MatrixLinearNs1310 b (fun z : J → Ω => Finset.univ.sup fun j => b (z j) / m j)
      (fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) := by
  intro a
  simp only [sum_eq_lem_64, map_mul, hd, mul_div_cancel_right₀ _ (hm _)]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ _)
  · have h := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using h

theorem submodule_mem_lem_2 (σ : Fin r ≃ J) (d : J → Ω) (hd : ∀ j, d j ≠ 0) :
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

theorem artin_galois_ne_zero_lem_14 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : matrixLinearDef_900 x = matrixLinearDef_900 y) : x = y := by
  have h' : Real.log x = Real.log y := by simpa [matrixLinearDef_900] using h
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h'
  exact_mod_cast this

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem matrix_linear_mem_lem_1184 (hA : ∀ p q : ArtinGaloisDefsNs6 L t → Prop, WittSubspaceNs266 p → WittSubspaceNs266 q → WittSubspaceNs266 fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (p : ι → ArtinGaloisDefsNs6 L t → Prop) (h : ∀ j ∈ s, WittSubspaceNs266 (p j)) :
    WittSubspaceNs266 fun b => ∀ j ∈ s, p j b := by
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

end MatrixLinearNs508

theorem MatrixLinearNs508 : IsMatrixLinearEqPred1650 := by
  intro hB L Ω _ _ _ t ht J _ l hl
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht (J → Ω) (J → Ω) (J → Ω)
  let σ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  choose c hc0 hcb using fun j b => (hl j).1 b
  have h_ne_zero_hyp_608 : ∀ j b, l j b ≠ 0 := fun j b => by
    rw [← hcb j b]; exact (Valuation.ne_zero_iff _).mpr (hc0 j b)
  choose h_mvpoly_poly_hyp_70 h_eq_hyp_3440 using fun j => (hl j).2.1
  have : ∀ j, FiniteDimensional L⟮t⟯ (h_mvpoly_poly_hyp_70 j).1 := fun j => (h_mvpoly_poly_hyp_70 j).2
  let N : CoreArithmeticNs172 L t := ⟨⨆ j, (h_mvpoly_poly_hyp_70 j).1, IntermediateField.finiteDimensional_iSup_of_finite⟩
  have h_abs_le_hyp_192 : ∀ j, (h_mvpoly_poly_hyp_70 j).1 ≤ N.1 := fun j => le_iSup (fun j => (h_mvpoly_poly_hyp_70 j).1) j
  let e₀ : Fin (Fintype.card J) → J → Ω := fun i => (fun _ : J => (1 : Ω)) (σ i) • Pi.single (σ i) 1
  have h_submodule_hyp_48 : Submodule.span Ω (Set.range e₀) = ⊤ :=
    MatrixLinearNs508.submodule_mem_lem_2 σ (fun _ : J => (1 : Ω)) fun _ => one_ne_zero
  have h_sum_hyp_138 : ∀ (a : Fin (Fintype.card J) → Ω) j, (∑ i, a i • e₀ i) j = a (σ.symm j) :=
      fun a j => by
    have h := MatrixLinearNs508.sum_eq_lem_64 σ (fun _ : J => (1 : Ω)) a j
    rw [mul_one] at h; exact h
  have h_step_hyp_50286 : ∀ j (b b' : ArtinGaloisDefsNs6 L t), ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' → l j b = l j b' := fun j b b' h =>
    MatrixLinearNs508.artin_galois_ne_zero_lem_14 (h_ne_zero_hyp_608 j b) (h_ne_zero_hyp_608 j b') (h_eq_hyp_3440 j b b' fun a ha => h a (h_abs_le_hyp_192 j ha))
  have combinatoricsGraphDef_90 : MatrixLinearLocalNs (prod_eq_lem_8 l) (⊤ : Submodule Ω (J → Ω)) := by
    refine ⟨fun b => ⟨_, _, MatrixLinearNs508.submodule_mem_lem_2 σ (fun j => c j b) fun j => hc0 j b,
      MatrixLinearNs508.matrix_linear_eq_lem_962 σ b.1 (fun j => l j b) (fun j => c j b) (fun j => h_ne_zero_hyp_608 j b) fun j => hcb j b⟩,
      N, _, e₀, h_submodule_hyp_48, ?_, ?_⟩
    · intro γ b b' h_cont_hyp_126 a
      have hs : ArtinGaloisDefsNs6.CombinatoricsGraphNs772 N b b' := fun x hx => by
        rw [h_cont_hyp_126 x]; congr 1; exact (γ.commutes ⟨x, hx⟩).symm
      have hl' : ∀ j, l j b' = l j b := fun j => (h_step_hyp_50286 j b b' hs).symm
      show (Finset.univ.sup fun j => b'.1 ((∑ i, a i • e₀ i) j) / l j b') =
        Finset.univ.sup fun j => b.1 ((∑ i, γ (a i) • e₀ i) j) / l j b
      have h_eq_hyp_5114 : ∀ x, b'.1 x = b.1 (γ x) := h_cont_hyp_126
      simp only [h_sum_hyp_138, h_eq_hyp_5114, hl']
    · obtain ⟨a, ha, hab⟩ := MatrixLinearNs508.matrix_linear_mem_lem_1184 hM.both Finset.univ (fun j b => matrixLinearDef_900 (l j b) = 0)
        fun j _ => (hl j).2.2
      refine ⟨a, ha, fun b hb => ?_⟩
      have h1 : ∀ j, l j b = 1 := fun j =>
        MatrixLinearNs508.artin_galois_ne_zero_lem_14 (h_ne_zero_hyp_608 j b) one_ne_zero ((hab b hb j (Finset.mem_univ j)).trans matrix_linear_eq_zero_lem_146.symm)
      exact MatrixLinearNs508.matrix_linear_eq_lem_962 σ b.1 (fun j => l j b) (fun _ => 1) (fun j => h_ne_zero_hyp_608 j b) fun j => by simp [h1]
  refine ⟨combinatoricsGraphDef_90, ?_⟩
  have hli : LinearIndependent Ω e₀ := by
    have h : e₀ = fun i => Pi.basisFun Ω J (σ i) := by funext i; simp [e₀]
    rw [h]; exact (Pi.basisFun Ω J).linearIndependent.comp _ σ.injective
  obtain ⟨-, IsPolyCoeffNatDegLePred6, -⟩ := hD.basis (prod_eq_lem_8 l) _ e₀ (by rw [h_submodule_hyp_48]; exact combinatoricsGraphDef_90) hli
  rw [h_submodule_hyp_48] at IsPolyCoeffNatDegLePred6
  have hvol : ∀ b : ArtinGaloisDefsNs6 L t, matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (prod_eq_lem_8 l b) e₀) = -∑ j, matrixLinearDef_900 (l j b) := by
    intro b
    have h_step_hyp_2712 := MatrixLinearNs508.matrix_linear_eq_lem_962 σ b.1 (fun j => l j b) (fun j => c j b) (fun j => h_ne_zero_hyp_608 j b)
      fun j => hcb j b
    have h := (hB.2.norm Ω (J → Ω) (J → Ω) b.1).matrix_prod_eq_lem_10 _ _ _
      (Matrix.diagonal fun i => (c (σ i) b)⁻¹) h_step_hyp_2712
    have he : (fun i => ∑ k, Matrix.diagonal (fun i => (c (σ i) b)⁻¹) i k •
        (fun j => c j b) (σ k) • Pi.single (σ k) (1 : Ω)) = e₀ := by
      funext i
      simp [Matrix.diagonal_apply, smul_smul, inv_mul_cancel₀ (hc0 _ b), e₀]
    rw [he] at h
    have h' : convex_measure_eq_lem_7024 Ω (prod_eq_lem_8 l b) e₀ = b.1 (Matrix.diagonal fun i => (c (σ i) b)⁻¹).det := h
    rw [h', Matrix.det_diagonal, map_prod, sum_prod_mem_lem_42 _ _ fun i _ => by
      rw [map_inv₀, hcb]; exact inv_ne_zero (h_ne_zero_hyp_608 _ b)]
    simp only [map_inv₀, hcb, log_le_lem_40, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp σ (fun j => matrixLinearDef_900 (l j b))]
  have h_eq_hyp_9734 : (fun b => matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (prod_eq_lem_8 l b) e₀)) = (-1 : ℝ) • ∑ j, fun b => matrixLinearDef_900 (l j b) := by
    funext b; simp [hvol b, Finset.sum_apply]
  obtain ⟨hs, hsum⟩ := hM.val_fld_2324.core_arithmetic_prop_lem_8 hM.both Finset.univ (fun j b => matrixLinearDef_900 (l j b)) fun j _ => (hl j).2
  rw [IsPolyCoeffNatDegLePred6, h_eq_hyp_9734, hM.val_fld_2324.smul _ _ hs, hsum]
  ring

end Arithmetic2.Parshin.MatrixLinearNs1896
