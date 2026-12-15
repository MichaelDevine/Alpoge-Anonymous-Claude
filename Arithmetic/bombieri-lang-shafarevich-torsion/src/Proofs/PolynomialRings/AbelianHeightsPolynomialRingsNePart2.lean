module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

private lemma polynomial_rings_ne_zero_lem_272 {L E W : Type} [Field L] [Field E] [Algebra L E]
    [AddCommGroup W] [Module E W] {ω ω' h_step_hyp_41136 : W} {a a' : L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ω = algebraMap L E a • h_step_hyp_41136) (h' : ω' = algebraMap L E a' • h_step_hyp_41136) :
    ∃ b : L, b ≠ 0 ∧ ω = algebraMap L E b • ω' := by
  refine ⟨a / a', div_ne_zero ha ha', ?_⟩
  rw [h, h', smul_smul, ← map_mul, div_mul_cancel₀ a ha']

private lemma polynomial_rings_ne_zero_of_matrix_det_lem {g M : ℕ} {L : Type} [Field L] {i : L →+* ℂ}
    {y : CoreArithmeticNs3768 g M → L} {τ : Matrix (Fin g) (Fin g) ℂ} {inf_place_fld_8 : ℂ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (h_le_hyp_8596 : matrixDef_668 M τ = inf_place_fld_8 • (i ∘ y))
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : b₀ ≤ (⨆ c, ‖matrixDef_668 M τ c‖) ^ 4 * (τ.map Complex.im).det) : inf_place_fld_8 ≠ 0 := by
  rintro rfl
  rw [h_le_hyp_8596] at polynomial_rings_le_of_mvpoly_poly_lem_152
  simp only [zero_smul, Pi.zero_apply, norm_zero, Real.iSup_const_zero] at polynomial_rings_le_of_mvpoly_poly_lem_152
  norm_num at polynomial_rings_le_of_mvpoly_poly_lem_152
  linarith

theorem polynomial_rings_eq_lem_6310 : IsArtinGaloisExistsPred172 := by
  intro h_step_hyp_20278 hNF h_step_hyp_51326 hTS hTR g
  obtain ⟨M₁, hM₁, h_step_hyp_42808⟩ := hNF g
  obtain ⟨M₂, hM₂, h_step_hyp_16388⟩ := h_step_hyp_51326 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM log_height_le_lem_26 τ hτ L _ _ i y h_step_hyp_2004 hζ h_step_hyp_50860 F _ _ ρ hcone m m' hm hm'
  obtain ⟨N₁, δ, b₀, -, hb₀, -, polynomial_rings_le_of_mvpoly_poly_lem_152, hconst, -, hsep⟩ :=
    h_step_hyp_16388 M hM (dvd_trans (dvd_mul_left M₂ M₁) log_height_le_lem_26)
  obtain ⟨m₀, hm₀⟩ := h_step_hyp_42808 M hM (dvd_trans (dvd_mul_right M₁ M₂) log_height_le_lem_26) τ hτ L i y h_step_hyp_2004 hζ F ρ
    hcone
  obtain ⟨inf_place_fld_8, h_le_hyp_8596⟩ := h_step_hyp_2004
  have hε : IsSumLtPred22 (g := g) M 1 = fun _ => 1 := funext ((hTS g M hM 1).2.2)
  have det_exists_lem_30 : RingHom.ker ρ = mvpolyPolyIdealDef_146 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [hTR]; exact hcone
  have h_eq_hyp_8974 := hm₀ i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
    (fun c => ((hTS g M hM 1).2.1 c).symm) τ inf_place_fld_8 hτ (by rw [hε]; exact det_exists_lem_30)
    (by funext c; simp only [hε, Equiv.refl_apply, one_mul]; exact congrFun h_le_hyp_8596 c)
  rw [hε] at h_eq_hyp_8974
  have h_ne_zero_hyp_370 : inf_place_fld_8 ≠ 0 := polynomial_rings_ne_zero_of_matrix_det_lem hb₀ h_le_hyp_8596 (polynomial_rings_le_of_mvpoly_poly_lem_152 τ hτ)
  have hc₀ : inf_place_fld_8 ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_370) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm : ∀ c : CoreArithmeticNs3768 g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => norm_one
  have h_step_hyp_61926 := hsep τ hτ L i y ⟨inf_place_fld_8, h_le_hyp_8596⟩ F ρ hcone i τ (Equiv.refl _) (fun _ => 1) hτ hnorm det_exists_lem_30
  have hconst' := hconst τ hτ L i y ⟨inf_place_fld_8, h_le_hyp_8596⟩ hζ h_step_hyp_50860 F ρ hcone i τ (Equiv.refl _) (fun _ => 1)
    hτ hnorm det_exists_lem_30
  obtain ⟨a, ha, matrix_linear_mem_lem_2736⟩ :=
    h_step_hyp_20278 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m m₀ _ hτ hnorm det_exists_lem_30 h_step_hyp_61926 hconst' hc₀
      h_eq_hyp_8974 hm
  obtain ⟨a', ha', h_le_hyp_3608⟩ :=
    h_step_hyp_20278 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m' m₀ _ hτ hnorm det_exists_lem_30 h_step_hyp_61926 hconst' hc₀
      h_eq_hyp_8974 hm'
  exact polynomial_rings_ne_zero_lem_272 ha ha' matrix_linear_mem_lem_2736 h_le_hyp_3608

end Arithmetic2.AbelianHeights
