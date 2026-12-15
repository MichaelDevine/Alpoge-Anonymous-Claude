import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

namespace Arithmetic2.CoreArithmeticNs3662

open scoped NNReal

theorem core_arithmetic_eq_lem_20894 : IsArtinGaloisEqPred1874 := by
  classical
  intro hC primeDef_116 hR L Ω _ _ _ t hb N p ⟨a, ha0, hp⟩
  obtain ⟨N', hNN', h_step_hyp_54410, -⟩ := primeDef_116 L Ω t hb N {a}
  have haN : a ∈ N'.1 := h_step_hyp_54410 a (Finset.mem_singleton_self a)
  obtain ⟨h_mem_hyp_2010, π, hsurj, h_step_hyp_50286, h_step_hyp_30152⟩ := hR L Ω t hb N'
  have ha' : (⟨a, haN⟩ : N'.1) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hfin := hC.val_fld_6160 L N'.1 ⟨a, haN⟩ ha'
  refine ⟨hfin.toFinset.image fun P => Classical.choose (hsurj P), fun b => ?_⟩
  by_cases h1 : b.1 a = 1
  · exact Or.inl (hp b h1)
  · right
    have hP : π b ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply h1
      have hlg := h_step_hyp_30152 b ⟨a, haN⟩
      rw [h0, Int.cast_zero, zero_mul] at hlg
      have coeff_ne_zero_of_val_lem : (b.1 a : ℝ) ≠ 0 := by
        rw [NNReal.coe_ne_zero]
        exact (Valuation.ne_zero_iff _).2 ha0
      have diff_on_diff_exists_lem_8 : Real.log (b.1 a : ℝ) = 0 := by
        simpa [matrixLinearDef_900] using hlg
      rcases Real.log_eq_zero.1 diff_on_diff_exists_lem_8 with h | h | h
      · exact absurd h coeff_ne_zero_of_val_lem
      · exact_mod_cast h
      · exact absurd h (by have := (b.1 a).2; linarith)
    refine ⟨_, Finset.mem_image_of_mem _ hP, fun x hx => ?_⟩
    exact (h_step_hyp_50286 b _).1 (Classical.choose_spec (hsurj (π b))).symm x (hNN' hx)

end Arithmetic2.CoreArithmeticNs3662
