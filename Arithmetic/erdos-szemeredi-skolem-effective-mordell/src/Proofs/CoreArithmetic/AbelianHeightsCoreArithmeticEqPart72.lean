module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

private lemma core_arithmetic_eq_lem_9464 (mvpoly_poly_supp_mem_lem_114 : IsNormLtPred2) (g M : ℕ) (hM : 0 < M) :
    (IsSumLtPred22 M 1 : CoreArithmeticNs3768 g M → ℂ) = fun _ => 1 :=
  funext ((mvpoly_poly_supp_mem_lem_114 g M hM 1).2.2)

theorem finrank_eq_lem_204 : IsPolynomialRingsLtPred58 := by
  intro hcyc hbij mvpoly_poly_supp_mem_lem_114 hrefl g M hM N₁ hC hN hB τ hτ L _ _ i y hy hζ _
  refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · rw [Module.finrank_self]
    norm_num
  intro F _ _ ρ hρ
  have e : (algebraMap L L ∘ y) = y := funext fun _ => rfl
  rw [e]
  obtain ⟨m₀, H⟩ := hN τ hτ L i y hy hζ F ρ hρ
  refine ⟨m₀, ?_, ?_⟩
  · obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := hy
    have matrix_linear_le_lem_796 := core_arithmetic_eq_lem_9464 mvpoly_poly_supp_mem_lem_114 g M hM
    have det_exists_lem_30 : RingHom.ker ρ =
        mvpolyPolyIdealDef_146 L i τ M (Equiv.refl _) (IsSumLtPred22 M 1) := by
      rw [matrix_linear_le_lem_796, hrefl]
      exact hρ
    have h_step_hyp_34084 : (fun c => IsSumLtPred22 M 1 c * matrixDef_668 M τ (Equiv.refl _ c)) =
        inf_place_fld_8 • (i ∘ y) := by
      funext c
      rw [matrix_linear_le_lem_796, one_mul, Equiv.refl_apply, h_le_hyp_8596]
    have h_eq_hyp_8974 := H i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
      (fun c => ((mvpoly_poly_supp_mem_lem_114 g M hM 1).2.1 c).symm) τ inf_place_fld_8 hτ det_exists_lem_30 h_step_hyp_34084
    rw [matrix_linear_le_lem_796] at h_eq_hyp_8974
    exact hB τ hτ L i y inf_place_fld_8 h_le_hyp_8596 hζ F ρ hρ m₀ h_eq_hyp_8974
  · intro s
    obtain ⟨k, hk, matrix_linear_exists_of_surj_lem⟩ := (hcyc M hM L i s hζ).2
    obtain ⟨σ, hσ⟩ := hbij g M hM k hk
    obtain ⟨τ', κ, hτ', det_exists_lem_30, h_step_hyp_34084⟩ := hC τ hτ L i y hy hζ F ρ hρ s k hk matrix_linear_exists_of_surj_lem σ hσ
    exact ⟨τ', σ, IsSumLtPred22 M k, κ, hτ', (mvpoly_poly_supp_mem_lem_114 g M hM k).1, det_exists_lem_30, h_step_hyp_34084,
      H s k hk matrix_linear_exists_of_surj_lem σ hσ τ' κ hτ' det_exists_lem_30 h_step_hyp_34084⟩

end Arithmetic2.AbelianHeights
