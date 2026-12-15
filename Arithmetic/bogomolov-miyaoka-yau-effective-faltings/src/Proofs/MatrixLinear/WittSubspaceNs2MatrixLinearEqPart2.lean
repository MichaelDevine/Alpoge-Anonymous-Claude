import Proofs.WittSubspace.WittSubspaceNs2Iff

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

theorem matrix_linear_eq_lem_11052 : IsMatrixLinearEqPred466 := by
  intro T hR hF hG hM F K _ _ _ _ _ _ n C X s N g ν b l W e v₀ t κ hP hg h2 hW h_eq_hyp_4844 hl hc he core_arithmetic_eq_lem_15176 ht hκ h_step_hyp_914 hn
  obtain ⟨G, CoreArithmeticNs3954, G2⟩ := hG F K n C X s N g ν b l W hP hg h2 hW hl hc
  have a₀ : WittSubspaceWeightNs2 v₀ l := ⟨core_arithmetic_eq_lem_15176, t, ht, h_step_hyp_914⟩
  obtain ⟨β₀, hβ₀⟩ := T.val_fld_5240 ArtinGaloisStruct462 v₀ (abs_sum_le_lem_98 core_arithmetic_eq_lem_15176)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → MatrixLinearExpansionNs v₀ X b w f δ →
      MatrixLinearExpansionNs v₀ X b w f' δ' → (∀ j, C.WittSubspaceNs42 F (f j)) → (∀ j, C.WittSubspaceNs42 F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 polynomial_rings_not_lem_24 r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ArtinGaloisStruct462).1
        (show f' i ∈ Submodule.span ArtinGaloisStruct462 (.range f) by rw [n1.1, ← polynomial_rings_not_lem_24.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have mvpoly_poly_eq_lem_1986 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have polynomial_rings_eq_lem_4406 := (polynomial_rings_not_lem_24.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → ArtinGaloisStruct462) j • f' j = f' i by simp [Pi.single_apply]] at polynomial_rings_eq_lem_4406
      rw [ha] at mvpoly_poly_eq_lem_1986
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← h_step_hyp_914, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact mvpoly_poly_eq_lem_1986.trans (mul_le_mul_of_nonneg_left (polynomial_rings_eq_lem_4406.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (witt_subspace_le_lem_506 v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have h_le_hyp_672 : ∀ w ∈ W, MatrixLinearExpansionNs v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).sum_ne_zero_of_abs_lem w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (h_le_hyp_672 w hw) (he w hw) (CoreArithmeticNs3954 w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c hc => ?_⟩
  have good : ∀ v β, WittSubspaceWeightNs2 v l → ⇑v = matrix_linear_le_lem_4 β → CoreArithmeticNs3170 β X b W (matrix_linear_eq_lem_120 e c) ν := fun v β core_arithmetic_eq_lem_15176 hβ => by
    refine hM K X s b hP.branch β W g ν G _ h_eq_hyp_4844 (G2 v β core_arithmetic_eq_lem_15176 hβ) fun w hw => ?_
    obtain ⟨c', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := co w hw _ _ 0 _ (zero_add _) (h_le_hyp_672 w hw) (hn w hw) (CoreArithmeticNs3954 w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => β.map_sum_lt one_ne_zero fun j _ => ?_,
      fun i => ?_⟩
    · rw [← NNReal.coe_lt_one]
      change matrix_linear_le_lem_4 β _ < 1
      rw [← hβ, core_arithmetic_eq_lem_15176.val_lt_of_irred_lem, map_mul]
      refine (mul_le_mul_of_nonneg_left (mvpoly_poly_eq_lem_1986 j k) (apply_nonneg _ _)).trans_lt ?_
      rw [← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
      exact hc w hw i j
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← polynomial_rings_eq_lem_4406]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  refine ⟨fun w hw h => ?_, good⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F ArtinGaloisStruct462)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).sum_ne_zero_of_abs_lem w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end Arithmetic2.Parshin.WittSubspaceNs2
