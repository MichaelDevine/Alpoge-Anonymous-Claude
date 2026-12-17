module
public import Proofs.NumberField.NumberFieldMatrixFinrank16
public import Proofs.Matrix.MatrixComplexNormEq3
public import Proofs.Matrix.MatrixComplexFinsetNeZero
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def mvpolyProdDef_18 {M : ℕ} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) (r : ℕ) (a : aux_sym_10374 g M) :
    MvPolynomial (aux_sym_10374 g M) ℚ :=
  (∏ s, MvPolynomial.X (σ s)) * MvPolynomial.X a ^ r

theorem aux_lem_14335 {M : ℕ} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) (r : ℕ)
    (a : aux_sym_10374 g M) : (mvpolyProdDef_18 σ r a).IsHomogeneous (4 ^ g + r) := by
  have aux_sym_8200 : (∏ s, (MvPolynomial.X (σ s) : MvPolynomial (aux_sym_10374 g M) ℚ)).IsHomogeneous
      (∑ _s : aux_sym_10374 g 2, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun s _ => MvPolynomial.isHomogeneous_X ℚ (σ s)
  have aux_sym_5406 := (MvPolynomial.isHomogeneous_X ℚ a).pow r
  rw [Finset.sum_const, Finset.card_univ, card_eq_lem_184, smul_eq_mul, mul_one] at aux_sym_8200
  rw [one_mul] at aux_sym_5406
  exact aux_sym_8200.mul aux_sym_5406

theorem mvpoly_aeval_eq_of_complex_lem {M : ℕ} (σ : aux_sym_10374 g 2 → aux_sym_10374 g M) (r : ℕ)
    (a : aux_sym_10374 g M) (f : aux_sym_10374 g M → ℂ) :
    MvPolynomial.aeval f (mvpolyProdDef_18 σ r a) = (∏ s, f (σ s)) * f a ^ r := by
  simp [mvpolyProdDef_18, map_prod]

theorem exists_of_matrix_complex_lem_11 {M T r : ℕ} (hi : mvpolyMatrixComplexDef_20 g M) (hM : 0 < M) (h4 : 4 ∣ M) (hT : 0 < T)
    (hr : 4 ^ g + r = auxDef_4242 g * T) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, AuxNs5505 σ →
        ‖matrixComplexProdDef_3 M τ σ‖ * ‖matrixComplexDef_138 M τ‖ ^ r ≤ C * ‖auxDef_8630 M τ‖ ^ T) :
    ∃ C' : ℕ → ℝ, finrankDef_4 g M ((r : ℝ) / T) C' := by
  classical
  have key : ∀ σ : aux_sym_10374 g 2 → aux_sym_10374 g M, ∃ aux_sym_677 : ℝ, 0 ≤ aux_sym_677 ∧ (AuxNs5505 σ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ)
        (x : aux_sym_10374 g M → L) (w : Frame g M → L) (s t : ℂ), s ≠ 0 → t ≠ 0 → w ≠ 0 →
        (∀ a, s * φ (x a) = MvPolynomial.aeval (matrixComplexDef_138 M τ) (mvpolyProdDef_18 σ r a)) →
        (fun k => t * φ (w k)) = auxDef_8630 M τ →
        Height.logHeight x ≤ T * Height.logHeight w + aux_sym_677 * Module.finrank ℚ L) := by
    intro σ
    by_cases hσ : AuxNs5505 σ
    · have hb : ∀ a : aux_sym_10374 g M, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ),
          (∀ j, (Q j).IsHomogeneous (j * T)) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
            MvPolynomial.aeval (matrixComplexDef_138 M τ) (mvpolyProdDef_18 σ r a) ^ m + ∑ j ∈ Finset.range m,
              MvPolynomial.aeval (auxDef_8630 M τ) (Q (m - j)) *
                MvPolynomial.aeval (matrixComplexDef_138 M τ) (mvpolyProdDef_18 σ r a) ^ j = 0 := by
        intro a
        refine hi T (mvpolyProdDef_18 σ r a) (hr ▸ aux_lem_14335 σ r a) ⟨C, fun τ hτ => ?_⟩
        rw [mvpoly_aeval_eq_of_complex_lem, norm_mul, norm_pow]
        refine le_trans ?_ (hC τ hτ σ hσ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ a) r)
          (norm_nonneg _)
      choose m Q hQ heq using hb
      obtain ⟨C₀, hC₀, h_step_15000⟩ := aux_sym_5167.AuxStruct51.number_field_finrank_ne_zero_of_mvpoly_lem T m Q hQ
      refine ⟨C₀, hC₀, fun _ τ hτ L _ _ φ x w s t hs ht hw hx hW => h_step_15000 L φ x w s t hs ht hw fun a => ?_⟩
      rw [hx a, hW]
      exact heq a τ hτ
    · exact ⟨0, le_rfl, fun h => absurd h hσ⟩
  choose aux_sym_677 h_step_25691 h_step_6417 using key
  refine ⟨fun d => (∑ σ, aux_sym_677 σ) * d / T, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨σ, hσ, hχ⟩ := ne_zero_of_matrix_complex_lem_2 hM h4 hτ
  obtain ⟨κ, hκ⟩ := hy
  obtain ⟨κ', hκ'⟩ := hw
  have hθ : ∀ c, matrixComplexDef_138 M τ c = κ * i (algebraMap L L' (y c)) := fun c => by
    rw [hκ]; rfl
  have hχ' : ∀ s, matrixComplexDef_138 M τ (σ s) ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mp hχ s (Finset.mem_univ s)
  have h_step_30784 : κ ≠ 0 := by
    have h := hχ' default
    rw [hθ] at h
    exact left_ne_zero_of_mul h
  have h_step_1650 : ∀ s, algebraMap L L' (y (σ s)) ≠ 0 := fun s h => hχ' s (by rw [hθ, h, map_zero, mul_zero])
  have hθ₀ : matrixComplexDef_138 M τ ≠ 0 := fun h => hχ' default (by rw [h]; rfl)
  have hpos : 0 < ‖matrixComplexProdDef_3 M τ σ‖ * ‖matrixComplexDef_138 M τ‖ ^ r :=
    mul_pos (norm_pos_iff.mpr hχ) (pow_pos (norm_pos_iff.mpr hθ₀) r)
  have h_step_44149 : auxDef_8630 M τ ≠ 0 := by
    intro h
    have hb := hC τ hτ σ hσ
    rw [h, norm_zero, zero_pow hT.ne', mul_zero] at hb
    linarith
  have h_step_38900 : κ' ≠ 0 := by
    rintro rfl
    exact h_step_44149 (by rw [hκ', zero_smul])
  have hw₀ : w ≠ 0 := by
    rintro rfl
    apply h_step_44149
    rw [hκ']
    ext k
    simp
  set χ : L' := ∏ s, algebraMap L L' (y (σ s)) with h_step_8569
  have hχ₀ : χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => h_step_1650 s
  have h_step_15000 := h_step_6417 σ hσ τ hτ L' i (χ • (algebraMap L L' ∘ y) ^ r) w (κ ^ (4 ^ g + r)) κ'
    (pow_ne_zero _ h_step_30784) h_step_38900 hw₀ (fun a => ?_) (by rw [hκ']; rfl)
  · rw [Height.logHeight_smul_eq_logHeight _ hχ₀, Height.logHeight_pow, aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5] at h_step_15000
    have hfr : Module.finrank ℚ L * Module.finrank L L' = Module.finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
    have hn : 0 < Module.finrank L L' := by
      refine Nat.pos_of_ne_zero fun h => ?_
      rw [h, mul_zero] at hfr
      exact (Module.finrank_pos (R := ℚ) (M := L')).ne' hfr.symm
    have h_step_28823 : (Module.finrank ℚ L' : ℝ) = Module.finrank ℚ L * Module.finrank L L' := by
      rw [← hfr]; push_cast; ring
    rw [h_step_28823] at h_step_15000
    have hle : aux_sym_677 σ ≤ ∑ σ, aux_sym_677 σ := Finset.single_le_sum (fun σ _ => h_step_25691 σ) (Finset.mem_univ σ)
    have hnR : (0 : ℝ) < Module.finrank L L' := by exact_mod_cast hn
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hd : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hle' : aux_sym_677 σ * (Module.finrank ℚ L * Module.finrank L L') ≤
        (∑ σ, aux_sym_677 σ) * (Module.finrank ℚ L * Module.finrank L L') :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have h_step_7688 : (r : ℝ) * (Module.finrank L L' * Height.logHeight y) ≤
        T * Height.logHeight w + (∑ σ, aux_sym_677 σ) * (Module.finrank ℚ L * Module.finrank L L') := by linarith
    unfold numberFieldFinrankDef_41
    rw [div_mul_eq_mul_div, div_add_div _ _ hnR.ne' hTR.ne', div_le_div_iff₀ hTR (by positivity)]
    nlinarith
  · rw [mvpoly_aeval_eq_of_complex_lem]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_eq_lem_184,
      Pi.smul_apply, Pi.pow_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow, map_prod, h_step_8569]
    ring

theorem aux_lem_18700 (hr : matrixComplexNormDef_8) (hi : auxDef_5906) : auxDef_6959 := by
  intro g _ ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈ε⁻¹⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, h_step_53689⟩ : ∃ T : ℕ, T = 4 ^ g * N := ⟨_, rfl⟩
  have hk : 1 ≤ auxDef_4242 g := by unfold auxDef_4242; omega
  have h_step_7190 : 0 < N := by omega
  have hT : 0 < T := by rw [h_step_53689]; positivity
  have h_step_8061 : 4 ^ g ≤ auxDef_4242 g * T := by
    rw [h_step_53689]
    calc 4 ^ g ≤ 4 ^ g * N := Nat.le_mul_of_pos_right _ h_step_7190
      _ ≤ auxDef_4242 g * (4 ^ g * N) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, 4 ^ g + r = auxDef_4242 g * T := ⟨_, Nat.add_sub_of_le h_step_8061⟩
  obtain ⟨M₀, h_step_7816⟩ := matrix_complex_le_lem_14 hr g T r hr'
  obtain ⟨M₁, hM₁⟩ := hi g
  refine ⟨4 * (M₀ + M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  have hle : M₀ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  have hle₁ : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨C, hC⟩ := h_step_7816 M hM hle h4
  obtain ⟨C', hC'⟩ := exists_of_matrix_complex_lem_11 (hM₁ M hM hle₁ h4) hM h4 hT hr' hC
  refine ⟨C', fun τ hτ L L' _ _ _ _ _ i y w hy hw => le_trans ?_ (hC' τ hτ L L' i y w hy hw)⟩
  refine mul_le_mul_of_nonneg_right ?_ (Height.logHeight_nonneg y)
  have hrR : (r : ℝ) = auxDef_4242 g * T - 4 ^ g := by
    have : ((4 ^ g + r : ℕ) : ℝ) = ((auxDef_4242 g * T : ℕ) : ℝ) := by rw [hr']
    push_cast at this
    linarith
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hceil : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
  have h_step_42370 : (N : ℝ) = ⌈ε⁻¹⌉₊ + 1 := by rw [hN]; push_cast; ring
  have h_step_7112 : 1 ≤ ε * N := by
    rw [h_step_42370]
    have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have h_step_27167 : (T : ℝ) = 4 ^ g * N := by rw [h_step_53689]; push_cast; ring
  rw [hrR, le_div_iff₀ hTR, h_step_27167]
  have h_step_11332 : (0 : ℝ) < 4 ^ g := by positivity
  nlinarith

end aux_sym_5167.aux_sym_6953
