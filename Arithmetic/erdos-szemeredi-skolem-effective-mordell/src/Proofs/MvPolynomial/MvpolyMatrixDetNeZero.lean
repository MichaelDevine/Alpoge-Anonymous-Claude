module
public import Proofs.Measure.MeasureGaloisIntermediateField

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private lemma alg_hom_ne_zero_lem_32 {L E W : Type} [Field L] [Field E] [Algebra L E]
    [AddCommGroup W] [Module E W] {ω ω' h_step_36316 : W} {a a' : L} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (h : ω = algebraMap L E a • h_step_36316) (h' : ω' = algebraMap L E a' • h_step_36316) :
    ∃ b : L, b ≠ 0 ∧ ω = algebraMap L E b • ω' := by
  refine ⟨a / a', div_ne_zero ha ha', ?_⟩
  rw [h, h', smul_smul, ← map_mul, div_mul_cancel₀ a ha']

private lemma ne_zero_of_matrix_det_lem_11 {g M : ℕ} {L : Type} [Field L] {i : L →+* ℂ}
    {y : aux_sym_10374 g M → L} {τ : Matrix (Fin g) (Fin g) ℂ} {aux_sym_6518 : ℂ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (h_step_30784 : matrixComplexDef_138 M τ = aux_sym_6518 • (i ∘ y))
    (aux_sym_8976 : b₀ ≤ (⨆ c, ‖matrixComplexDef_138 M τ c‖) ^ 4 * (τ.map Complex.im).det) : aux_sym_6518 ≠ 0 := by
  rintro rfl
  rw [h_step_30784] at aux_sym_8976
  simp only [zero_smul, Pi.zero_apply, norm_zero, Real.iSup_const_zero] at aux_sym_8976
  norm_num at aux_sym_8976
  linarith

theorem aux_lem_28179 : auxDef_4742 := by
  intro h_step_17935 hNF h_step_45446 hTS hTR g
  obtain ⟨M₁, hM₁, h_step_37795⟩ := hNF g
  obtain ⟨M₂, hM₂, h_step_14428⟩ := h_step_45446 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM aux_sym_2075 τ hτ L _ _ i y h_step_1732 hζ h_step_45035 F _ _ ρ hcone m m' hm hm'
  obtain ⟨N₁, δ, b₀, -, hb₀, -, aux_sym_8976, hconst, -, hsep⟩ :=
    h_step_14428 M hM (dvd_trans (dvd_mul_left M₂ M₁) aux_sym_2075)
  obtain ⟨m₀, hm₀⟩ := h_step_37795 M hM (dvd_trans (dvd_mul_right M₁ M₂) aux_sym_2075) τ hτ L i y h_step_1732 hζ F ρ
    hcone
  obtain ⟨aux_sym_6518, h_step_30784⟩ := h_step_1732
  have hε : complexExpSumDef_5 (g := g) M 1 = fun _ => 1 := funext ((hTS g M hM 1).2.2)
  have aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [hTR]; exact hcone
  have h_step_51422 := hm₀ i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
    (fun c => ((hTS g M hM 1).2.1 c).symm) τ aux_sym_6518 hτ (by rw [hε]; exact aux_sym_5181)
    (by funext c; simp only [hε, Equiv.refl_apply, one_mul]; exact congrFun h_step_30784 c)
  rw [hε] at h_step_51422
  have h_step_11041 : aux_sym_6518 ≠ 0 := ne_zero_of_matrix_det_lem_11 hb₀ h_step_30784 (aux_sym_8976 τ hτ)
  have hc₀ : aux_sym_6518 ^ 2 * (2 * Real.pi * Complex.I) ^ g ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ h_step_11041) (pow_ne_zero _ ?_)
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hnorm : ∀ c : aux_sym_10374 g M, ‖(fun _ => (1 : ℂ)) c‖ = 1 := fun _ => norm_one
  have h_step_54826 := hsep τ hτ L i y ⟨aux_sym_6518, h_step_30784⟩ F ρ hcone i τ (Equiv.refl _) (fun _ => 1) hτ hnorm aux_sym_5181
  have hconst' := hconst τ hτ L i y ⟨aux_sym_6518, h_step_30784⟩ hζ h_step_45035 F ρ hcone i τ (Equiv.refl _) (fun _ => 1)
    hτ hnorm aux_sym_5181
  obtain ⟨a, ha, aux_sym_10627⟩ :=
    h_step_17935 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m m₀ _ hτ hnorm aux_sym_5181 h_step_54826 hconst' hc₀
      h_step_51422 hm
  obtain ⟨a', ha', h_step_13095⟩ :=
    h_step_17935 g M hM L F ρ i τ (Equiv.refl _) (fun _ => 1) m' m₀ _ hτ hnorm aux_sym_5181 h_step_54826 hconst' hc₀
      h_step_51422 hm'
  exact alg_hom_ne_zero_lem_32 ha ha' aux_sym_10627 h_step_13095

end aux_sym_5167.aux_sym_6953
