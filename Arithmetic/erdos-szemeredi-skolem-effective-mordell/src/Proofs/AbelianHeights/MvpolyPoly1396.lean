module
public import Proofs.AbelianHeights.LogHeightDiscr
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrixCardNorm
public import Proofs.ComplexAnalytic.AbelianHeightsComplexAnalyticNe
public import Proofs.ArtinGalois.PolynomialRingsNs260ArtinGaloisEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def mvpolyPolyDef_1396 {M : ℕ} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (r : ℕ) (a : CoreArithmeticNs3768 g M) :
    MvPolynomial (CoreArithmeticNs3768 g M) ℚ :=
  (∏ s, MvPolynomial.X (σ s)) * MvPolynomial.X a ^ r

theorem abelian_heights_prop_lem_328 {M : ℕ} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (r : ℕ)
    (a : CoreArithmeticNs3768 g M) : (mvpolyPolyDef_1396 σ r a).IsHomogeneous (4 ^ g + r) := by
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ s, (MvPolynomial.X (σ s) : MvPolynomial (CoreArithmeticNs3768 g M) ℚ)).IsHomogeneous
      (∑ _s : CoreArithmeticNs3768 g 2, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun s _ => MvPolynomial.isHomogeneous_X ℚ (σ s)
  have deriv_coeff_nat_deg_le_lem_6 := (MvPolynomial.isHomogeneous_X ℚ a).pow r
  rw [Finset.sum_const, Finset.card_univ, matrix_card_norm_exists_lem, smul_eq_mul, mul_one] at mvpoly_poly_tot_deg_le_lem_206
  rw [one_mul] at deriv_coeff_nat_deg_le_lem_6
  exact mvpoly_poly_tot_deg_le_lem_206.mul deriv_coeff_nat_deg_le_lem_6

theorem mvpoly_poly_prod_eq_lem_6 {M : ℕ} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) (r : ℕ)
    (a : CoreArithmeticNs3768 g M) (f : CoreArithmeticNs3768 g M → ℂ) :
    MvPolynomial.aeval f (mvpolyPolyDef_1396 σ r a) = (∏ s, f (σ s)) * f a ^ r := by
  simp [mvpolyPolyDef_1396, map_prod]

theorem abelian_heights_prop_of_matrix_norm_lem {M T r : ℕ} (hi : IsMvpolyPolyMatrixExistsPred50 g M) (hM : 0 < M) (h4 : 4 ∣ M) (hT : 0 < T)
    (hr : 4 ^ g + r = abelianHeightsDef_282 g * T) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, CombinatoricsGraphNs862 σ →
        ‖prodMatrixDef_2 M τ σ‖ * ‖matrixDef_668 M τ‖ ^ r ≤ C * ‖matrixDetMatrixDef_8 M τ‖ ^ T) :
    ∃ C' : ℕ → ℝ, IsFinrankLogSumLePred g M ((r : ℝ) / T) C' := by
  classical
  have key : ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, ∃ matrix_eq_lem_160 : ℝ, 0 ≤ matrix_eq_lem_160 ∧ (CombinatoricsGraphNs862 σ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ)
        (x : CoreArithmeticNs3768 g M → L) (w : Frame g M → L) (s t : ℂ), s ≠ 0 → t ≠ 0 → w ≠ 0 →
        (∀ a, s * φ (x a) = MvPolynomial.aeval (matrixDef_668 M τ) (mvpolyPolyDef_1396 σ r a)) →
        (fun k => t * φ (w k)) = matrixDetMatrixDef_8 M τ →
        Height.logHeight x ≤ T * Height.logHeight w + matrix_eq_lem_160 * Module.finrank ℚ L) := by
    intro σ
    by_cases hσ : CombinatoricsGraphNs862 σ
    · have hb : ∀ a : CoreArithmeticNs3768 g M, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ),
          (∀ j, (Q j).IsHomogeneous (j * T)) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
            MvPolynomial.aeval (matrixDef_668 M τ) (mvpolyPolyDef_1396 σ r a) ^ m + ∑ j ∈ Finset.range m,
              MvPolynomial.aeval (matrixDetMatrixDef_8 M τ) (Q (m - j)) *
                MvPolynomial.aeval (matrixDef_668 M τ) (mvpolyPolyDef_1396 σ r a) ^ j = 0 := by
        intro a
        refine hi T (mvpolyPolyDef_1396 σ r a) (hr ▸ abelian_heights_prop_lem_328 σ r a) ⟨C, fun τ hτ => ?_⟩
        rw [mvpoly_poly_prod_eq_lem_6, norm_mul, norm_pow]
        refine le_trans ?_ (hC τ hτ σ hσ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ a) r)
          (norm_nonneg _)
      choose m Q hQ heq using hb
      obtain ⟨C₀, hC₀, h_eq_hyp_2610⟩ := Arithmetic2.PolynomialRingsNs260.LogHeightFinrankSumStruct8 T m Q hQ
      refine ⟨C₀, hC₀, fun _ τ hτ L _ _ φ x w s t hs ht hw hx hW => h_eq_hyp_2610 L φ x w s t hs ht hw fun a => ?_⟩
      rw [hx a, hW]
      exact heq a τ hτ
    · exact ⟨0, le_rfl, fun h => absurd h hσ⟩
  choose matrix_eq_lem_160 h_step_hyp_29064 h_eq_hyp_1114 using key
  refine ⟨fun d => (∑ σ, matrix_eq_lem_160 σ) * d / T, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨σ, hσ, hχ⟩ := complex_analytic_ne_zero_of_matrix_lem hM h4 hτ
  obtain ⟨κ, hκ⟩ := hy
  obtain ⟨κ', hκ'⟩ := hw
  have hθ : ∀ c, matrixDef_668 M τ c = κ * i (algebraMap L L' (y c)) := fun c => by
    rw [hκ]; rfl
  have hχ' : ∀ s, matrixDef_668 M τ (σ s) ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mp hχ s (Finset.mem_univ s)
  have h_le_hyp_8596 : κ ≠ 0 := by
    have h := hχ' default
    rw [hθ] at h
    exact left_ne_zero_of_mul h
  have h_step_hyp_1906 : ∀ s, algebraMap L L' (y (σ s)) ≠ 0 := fun s h => hχ' s (by rw [hθ, h, map_zero, mul_zero])
  have hθ₀ : matrixDef_668 M τ ≠ 0 := fun h => hχ' default (by rw [h]; rfl)
  have hpos : 0 < ‖prodMatrixDef_2 M τ σ‖ * ‖matrixDef_668 M τ‖ ^ r :=
    mul_pos (norm_pos_iff.mpr hχ) (pow_pos (norm_pos_iff.mpr hθ₀) r)
  have h_step_hyp_49882 : matrixDetMatrixDef_8 M τ ≠ 0 := by
    intro h
    have hb := hC τ hτ σ hσ
    rw [h, norm_zero, zero_pow hT.ne', mul_zero] at hb
    linarith
  have h_ne_zero_hyp_1402 : κ' ≠ 0 := by
    rintro rfl
    exact h_step_hyp_49882 (by rw [hκ', zero_smul])
  have hw₀ : w ≠ 0 := by
    rintro rfl
    apply h_step_hyp_49882
    rw [hκ']
    ext k
    simp
  set χ : L' := ∏ s, algebraMap L L' (y (σ s)) with h_step_hyp_9744
  have hχ₀ : χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => h_step_hyp_1906 s
  have h_eq_hyp_2610 := h_eq_hyp_1114 σ hσ τ hτ L' i (χ • (algebraMap L L' ∘ y) ^ r) w (κ ^ (4 ^ g + r)) κ'
    (pow_ne_zero _ h_le_hyp_8596) h_ne_zero_hyp_1402 hw₀ (fun a => ?_) (by rw [hκ']; rfl)
  · rw [Height.logHeight_smul_eq_logHeight _ hχ₀, Height.logHeight_pow, Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34] at h_eq_hyp_2610
    have hfr : Module.finrank ℚ L * Module.finrank L L' = Module.finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
    have hn : 0 < Module.finrank L L' := by
      refine Nat.pos_of_ne_zero fun h => ?_
      rw [h, mul_zero] at hfr
      exact (Module.finrank_pos (R := ℚ) (M := L')).ne' hfr.symm
    have h_sum_eq_hyp_18 : (Module.finrank ℚ L' : ℝ) = Module.finrank ℚ L * Module.finrank L L' := by
      rw [← hfr]; push_cast; ring
    rw [h_sum_eq_hyp_18] at h_eq_hyp_2610
    have hle : matrix_eq_lem_160 σ ≤ ∑ σ, matrix_eq_lem_160 σ := Finset.single_le_sum (fun σ _ => h_step_hyp_29064 σ) (Finset.mem_univ σ)
    have hnR : (0 : ℝ) < Module.finrank L L' := by exact_mod_cast hn
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hd : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hle' : matrix_eq_lem_160 σ * (Module.finrank ℚ L * Module.finrank L L') ≤
        (∑ σ, matrix_eq_lem_160 σ) * (Module.finrank ℚ L * Module.finrank L L') :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have h_eq_hyp_1326 : (r : ℝ) * (Module.finrank L L' * Height.logHeight y) ≤
        T * Height.logHeight w + (∑ σ, matrix_eq_lem_160 σ) * (Module.finrank ℚ L * Module.finrank L L') := by linarith
    unfold abelianHeightsDef_280
    rw [div_mul_eq_mul_div, div_add_div _ _ hnR.ne' hTR.ne', div_le_div_iff₀ hTR (by positivity)]
    nlinarith
  · rw [mvpoly_poly_prod_eq_lem_6]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, matrix_card_norm_exists_lem,
      Pi.smul_apply, Pi.pow_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow, map_prod, h_step_hyp_9744]
    ring

theorem abelian_heights_exists_lem_108 (hr : IsMatrixNormExistsPred2) (hi : IsPolynomialRingsExistsPred196) : IsAbelianHeightsExistsPred138 := by
  intro g _ ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈ε⁻¹⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, h_step_hyp_60652⟩ : ∃ T : ℕ, T = 4 ^ g * N := ⟨_, rfl⟩
  have hk : 1 ≤ abelianHeightsDef_282 g := by unfold abelianHeightsDef_282; omega
  have h_le_hyp_1950 : 0 < N := by omega
  have hT : 0 < T := by rw [h_step_hyp_60652]; positivity
  have h_le_hyp_2200 : 4 ^ g ≤ abelianHeightsDef_282 g * T := by
    rw [h_step_hyp_60652]
    calc 4 ^ g ≤ 4 ^ g * N := Nat.le_mul_of_pos_right _ h_le_hyp_1950
      _ ≤ abelianHeightsDef_282 g * (4 ^ g * N) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, 4 ^ g + r = abelianHeightsDef_282 g * T := ⟨_, Nat.add_sub_of_le h_le_hyp_2200⟩
  obtain ⟨M₀, h_step_hyp_8892⟩ := norm_le_of_matrix_lem_32 hr g T r hr'
  obtain ⟨M₁, hM₁⟩ := hi g
  refine ⟨4 * (M₀ + M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  have hle : M₀ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  have hle₁ : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨C, hC⟩ := h_step_hyp_8892 M hM hle h4
  obtain ⟨C', hC'⟩ := abelian_heights_prop_of_matrix_norm_lem (hM₁ M hM hle₁ h4) hM h4 hT hr' hC
  refine ⟨C', fun τ hτ L L' _ _ _ _ _ i y w hy hw => le_trans ?_ (hC' τ hτ L L' i y w hy hw)⟩
  refine mul_le_mul_of_nonneg_right ?_ (Height.logHeight_nonneg y)
  have hrR : (r : ℝ) = abelianHeightsDef_282 g * T - 4 ^ g := by
    have : ((4 ^ g + r : ℕ) : ℝ) = ((abelianHeightsDef_282 g * T : ℕ) : ℝ) := by rw [hr']
    push_cast at this
    linarith
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hceil : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
  have h_le_hyp_11796 : (N : ℝ) = ⌈ε⁻¹⌉₊ + 1 := by rw [hN]; push_cast; ring
  have h_step_hyp_8092 : 1 ≤ ε * N := by
    rw [h_le_hyp_11796]
    have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have h_eq_hyp_4694 : (T : ℝ) = 4 ^ g * N := by rw [h_step_hyp_60652]; push_cast; ring
  rw [hrR, le_div_iff₀ hTR, h_eq_hyp_4694]
  have h_le_hyp_3072 : (0 : ℝ) < 4 ^ g := by positivity
  nlinarith

end Arithmetic2.AbelianHeights
