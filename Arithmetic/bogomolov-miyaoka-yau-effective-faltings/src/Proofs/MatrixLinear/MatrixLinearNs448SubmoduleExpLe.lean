import Proofs.ArtinGalois.PairBirational
import Proofs.ArtinGalois.MatrixLinearNs448FramesAbelianHeightsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : CoreArithmeticNs172 L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0} {ν' : ArtinGaloisDefsNs6 L t → V' → ℝ≥0} {e : Fin r → V}

theorem submodule_exp_le_of_lin_indep_lem (h_le_hyp_11758 : DegStruct10) (hG : IsSubadditiveTensorNorm) (hbase : CoreArithmeticValuesNs L t) (h_step_hyp_57022 : PolynomialRingsNs2126 N σ j ν ν' e)
    (h_lin_indep_hyp_122 : LinearIndependent Ω (j ∘ e)) (b : ArtinGaloisDefsNs6 L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) = both Ω j e ∧ AbelianHeightsNs22 b.1 (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) = r * IsMatrixLinearMemPred78 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ matrixLinearDef_206 N σ j ν ν' e b p ∧
        Real.exp (-IsMatrixLinearMemPred78 N σ b) * matrixLinearDef_206 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  have hM := h_le_hyp_11758.mean L Ω t hbase
  obtain ⟨H, hH, h_step_hyp_2712⟩ := matrix_sum_mem_of_lin_indep_submodule_lem N (h_le_hyp_11758.degree L Ω t hbase V V V) b h_step_hyp_57022.ind h_step_hyp_57022.nat_deg_ne_zero_of_coeff_lem
    (h_step_hyp_57022.val_fld_1726.1 b) (h_step_hyp_57022.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have matrix_eq_lem_1888 := submodule_eq_of_lin_indep_lem_4 h_step_hyp_2712 h_step_hyp_57022.ind hfe
  have h_step_hyp_17228 := sum_eq_lem_2376 hM h_step_hyp_57022 hcol hH h_step_hyp_2712
  have h_eq_hyp_9520 := submodule_eq_of_lin_indep_lem_4 h_step_hyp_17228 h_lin_indep_hyp_122 fun i => submodule_mem_lem_16 h_step_hyp_57022 (hfe i)
  have prop_fld_2334 : IsMatrixLinearMemPred78 N σ b = b.tensor_liouville_prop_lem_2 N := by
    unfold IsMatrixLinearMemPred78
    split_ifs with h
    · rfl
    · exact absurd hcol h
  obtain ⟨-, ⟨w, -, hw⟩, -⟩ := hM.deriv_norm_eventually_lem N b
  obtain ⟨h_lt_hyp_888, hw1, h_exp_hyp_116⟩ := exp_lt_lem_34 hM hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at h_lt_hyp_888
  have matrix_linear_eq_lem_5150 : ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-IsMatrixLinearMemPred78 N σ b) := by rw [prop_fld_2334, h_exp_hyp_116]
  refine artin_galois_prop_of_submodule_exp_lem matrix_eq_lem_1888 h_eq_hyp_9520 matrix_linear_eq_lem_5150 (by rw [prop_fld_2334, hw])
    (submodule_eq_of_sum_lem hG (h_le_hyp_11758.norm Ω (V × V') (V × V') b.1) h_step_hyp_2712 h_step_hyp_17228 hw0 hw1.le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [IsWittSubspaceNePred2, Fin.append_left]
      exact submodule_exp_iff_lem.mpr (Or.inl ⟨⟨H i, hH i, rfl⟩, rfl, (h_step_hyp_2712.apply i).le, (h_step_hyp_17228.apply i).le⟩)
    | right i =>
      simp only [IsWittSubspaceNePred2, Fin.append_right]
      refine submodule_exp_iff_lem.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [MatrixLinearNs1310.smul h_step_hyp_2712 w (Submodule.subset_span ⟨i, rfl⟩), h_step_hyp_2712.apply i, h_step_hyp_17228.core_arithmetic_eq_zero_lem_6, mul_one,
        max_eq_left zero_le, matrix_linear_eq_lem_5150]
  · rw [matrix_eq_lem_1888, h_eq_hyp_9520]
    exact artin_galois_subset_lem_22 h_step_hyp_57022 b
  · intro p hp
    rcases submodule_exp_iff_lem.mp hp with ⟨core_arithmetic_eq_lem_15176, h2, h3, -⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a, haN, ha⟩ := sum_mem_of_lin_indep_matrix_lem N hH h_step_hyp_2712.nat_deg_eq_of_lin_indep_deriv_lem core_arithmetic_eq_lem_15176
      refine ⟨a, fun i => σ (a i), Prod.ext ha ?_, fun i => ?_⟩
      · rw [h2, ha, map_sum]
        exact Finset.sum_congr rfl fun i _ => h_step_hyp_57022.mvpoly_poly_eq_lem_416 _ _
      · have hai : b.1 (a i) ≤ 1 := by
          have := MatrixLinearNs1310.abelian_heights_le_lem_8 h_step_hyp_2712 a i
          rw [← ha] at this
          exact this.trans h3
        refine ⟨(hcol _ (haN i)).trans_le hai, ?_⟩
        rw [Valuation.map_sub_swap]
        exact artin_galois_le_lem_288 hM hcol hw (haN i) hai
    · have hs : ν b p.1 ⊔ ν' b p.2 ≤ b.1 w := by
        rw [← matrix_linear_eq_lem_5150] at h3
        exact_mod_cast h3
      exact sum_le_of_submodule_lem_6 h_step_hyp_2712 h_step_hyp_17228 (matrix_eq_lem_1888 ▸ h1) (h_eq_hyp_9520 ▸ h2) hs hw1.le

theorem submodule_mem_of_lin_indep_lem_4 (h_le_hyp_11758 : DegStruct10) (hG : IsSubadditiveTensorNorm) (hbase : CoreArithmeticValuesNs L t) (h_step_hyp_57022 : PolynomialRingsNs2126 N σ j ν ν' e)
    (h_lin_indep_hyp_122 : LinearIndependent Ω (j ∘ e)) (h_step_hyp_57442 : MatrixLinearLocalNs ν' (Submodule.span Ω (Set.range (j ∘ e))))
    (b : ArtinGaloisDefsNs6 L t) (hcol : ¬∀ c ∈ N.1, b.1 (σ c) = b.1 c) :
    Submodule.span Ω (core_arithmetic_eq_of_disjoint_lem N σ j ν ν' e b) = both Ω j e ∧ AbelianHeightsNs22 b.1 (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) ∧
      drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (matrixLinearDef_206 N σ j ν ν' e b) (both Ω j e) = r * IsMatrixLinearMemPred78 N σ b ∧
      ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ matrixLinearDef_206 N σ j ν ν' e b p ∧
        Real.exp (-IsMatrixLinearMemPred78 N σ b) * matrixLinearDef_206 N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0) := by
  obtain ⟨H, -, h_step_hyp_2712⟩ := matrix_sum_mem_of_lin_indep_submodule_lem N (h_le_hyp_11758.degree L Ω t hbase V V V) b h_step_hyp_57022.ind h_step_hyp_57022.nat_deg_ne_zero_of_coeff_lem
    (h_step_hyp_57022.val_fld_1726.1 b) (h_step_hyp_57022.value b)
  have hfe : ∀ i, ∑ l, H i l • e l ∈ Submodule.span Ω (Set.range e) := fun i =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have matrix_eq_lem_1888 := submodule_eq_of_lin_indep_lem_4 h_step_hyp_2712 h_step_hyp_57022.ind hfe
  obtain ⟨s, f', hs, h_step_hyp_17228⟩ := h_step_hyp_57442.1 b
  have hr : s = r := by
    have h1 := AbelianHeightsNs22.finrank_matrix_eq_lem h_step_hyp_17228 hs
    rw [finrank_span_eq_card h_lin_indep_hyp_122, Fintype.card_fin] at h1
    exact h1.symm
  subst hr
  have prop_fld_2334 : IsMatrixLinearMemPred78 N σ b = 0 := by
    unfold IsMatrixLinearMemPred78
    split_ifs with h
    · exact absurd h hcol
    · rfl
  have matrix_linear_eq_lem_5150 : ((b.1 1 : ℝ≥0) : ℝ) = Real.exp (-IsMatrixLinearMemPred78 N σ b) := by simp [prop_fld_2334]
  refine artin_galois_prop_of_submodule_exp_lem matrix_eq_lem_1888 hs matrix_linear_eq_lem_5150 (by rw [prop_fld_2334, map_one, matrix_linear_eq_zero_lem_146])
    (submodule_eq_of_sum_lem hG (h_le_hyp_11758.norm Ω (V × V') (V × V') b.1) h_step_hyp_2712 h_step_hyp_17228 one_ne_zero (map_one b.1).le ?_ ?_ ?_)
  · intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [IsWittSubspaceNePred2, Fin.append_left]
      refine submodule_exp_iff_lem.mpr (Or.inr ⟨hfe i, hs ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
      rw [h_step_hyp_2712.apply i, h_step_hyp_17228.apply i, prop_fld_2334]
      simp
    | right i =>
      simp only [IsWittSubspaceNePred2, Fin.append_right]
      refine submodule_exp_iff_lem.mpr (Or.inr ⟨Submodule.smul_mem _ _ (hfe i), Submodule.zero_mem _, ?_⟩)
      rw [one_smul, h_step_hyp_2712.apply i, h_step_hyp_17228.core_arithmetic_eq_zero_lem_6, prop_fld_2334]
      simp
  · rw [matrix_eq_lem_1888, hs]
    exact artin_galois_subset_lem_22 h_step_hyp_57022 b
  · intro p hp
    have hmem := Submodule.mem_prod.mp (artin_galois_subset_lem_22 h_step_hyp_57022 b hp)
    have hle : ν b p.1 ⊔ ν' b p.2 ≤ b.1 1 := by
      rw [map_one]
      rcases submodule_exp_iff_lem.mp hp with ⟨-, -, h3, h4⟩ | ⟨-, -, h3⟩
      · exact max_le h3 h4
      · rw [prop_fld_2334, neg_zero, Real.exp_zero] at h3
        exact_mod_cast h3
    exact sum_le_of_submodule_lem_6 h_step_hyp_2712 h_step_hyp_17228 (matrix_eq_lem_1888 ▸ hmem.1) (hs ▸ hmem.2) hle (map_one b.1).le

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs448

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open MatrixLinearNs448

theorem matrix_linear_eq_lem_13842 : IsArtinGaloisEqPred992 := by
  intro h_le_hyp_11758 hG h_step_hyp_17296 L Ω _ _ _ t hbase N σ V V' _ _ _ _ r j ν ν' e h_step_hyp_57022 b
  obtain ⟨h_lin_indep_hyp_122, h_step_hyp_57442, -⟩ := h_step_hyp_17296 L Ω t hbase N σ V V' r j ν ν' e h_step_hyp_57022
  by_cases hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c
  · exact submodule_exp_le_of_lin_indep_lem h_le_hyp_11758 hG hbase h_step_hyp_57022 h_lin_indep_hyp_122 b hcol
  · exact submodule_mem_of_lin_indep_lem_4 h_le_hyp_11758 hG hbase h_step_hyp_57022 h_lin_indep_hyp_122 h_step_hyp_57442 b hcol

end Arithmetic2.CoreArithmeticNs3662.Pair
