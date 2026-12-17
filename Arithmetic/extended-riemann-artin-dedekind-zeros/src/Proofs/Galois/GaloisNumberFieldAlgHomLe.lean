module

public import Proofs.Integration.IntegralGaloisNumberField

@[expose] public section

namespace aux_sym_10207.GaloisNumberFieldNs93

open aux_sym_9833 aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs404

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem le_of_alg_hom_lem_43 {ι : Type} [Fintype ι] [DecidableEq ι] (D : AuxNs6532 F) {h_step_9047 K0 : ℕ} {η β₀ : ℝ}
    (h_step_6258 : LogStruct10 D h_step_9047 K0 η β₀) (num : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (n : auxDef_5289 D num)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j ≤ num n.1 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = aux_sym_5829 k
    · simp only [algHomDef_137, hτ, ↓reduceIte]
      exact h_step_6258.aux_sym_1786 _ _ _
    · simp only [algHomDef_137, hτ, ↓reduceIte]
      exact Nat.zero_le _
  · simp only [algHomDef_137]
    exact h_step_6258.fld_324 _ _ _ _

omit [IsGalois ℚ L] [Field F] [Fintype F] [DecidableEq F] in
theorem eq_zero_of_alg_hom_lem_39 {ι : Type} [Fintype ι] [DecidableEq ι] (D : AuxNs6532 F) {h_step_9047 K0 : ℕ} {η β₀ : ℝ}
    (h_step_6258 : LogStruct10 D h_step_9047 K0 η β₀) (num : ι → ℕ) (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (n : auxDef_5289 D num)
    (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : h_step_9047 ≤ j) : algHomDef_137 L D num aux_sym_5829 h_step_9047 n τ j = 0 := by
  obtain ⟨k, a, r, t | t⟩ := n
  · by_cases hτ : τ = aux_sym_5829 k
    · simp only [algHomDef_137, hτ, ↓reduceIte, aux_decl_442]
      by_contra aux_sym_8036
      have := (h_step_6258.g_supp _ _ _ aux_sym_8036).1
      omega
    · simp only [algHomDef_137, hτ, ↓reduceIte]
  · simp only [algHomDef_137, aux_decl_442]
    by_contra aux_sym_8036
    have := (h_step_6258.fld_141 _ _ _ _ aux_sym_8036).1
    omega

omit [IsGalois ℚ L] in
theorem le_of_alg_hom_lem_34 {ι : Type} [Fintype ι] [DecidableEq ι] (D : AuxNs6532 F) (h_step_9047 : ℕ) (η : ℝ)
    (aux_sym_5829 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    0 ≤ algHomDef_151 L D h_step_9047 η aux_sym_5829 num start τ u := by
  unfold algHomDef_151 aux_decl_779
  apply Finset.sum_nonneg
  intro i _
  unfold aux_sym_7892
  split_ifs
  · simp only [cardOptionSumDef_2]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro y _
    generalize D.ρ (num i) y = o
    cases o <;> simp [optionDef_108, auxDef_1281]
  · exact le_rfl

end aux_sym_10207.GaloisNumberFieldNs93
