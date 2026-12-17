import Proofs.WittVector.WittNumberFieldMvpoly55
import Proofs.NumberField.NumberFieldPolyFinrankLe30
import Proofs.NumberField.NumberFieldPolyFinrankLe32
import Proofs.NumberField.NumberFieldPolyMatrixLe13

section

noncomputable section

namespace aux_sym_4781.AuxNs4956

open NumberField

private theorem aux_le_lem_3448 (F : Type) [Field F] [NumberField F] : 0 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold aux_sym_5167.aux_sym_349.aux_sym_7133
  linarith [Real.log_nonneg h]

private theorem aux_le_lem_3941 (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ auxDef_2466 d := by
  unfold auxDef_2466
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem aux_le_lem_2768 (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ auxDef_2466 d := by
  unfold auxDef_2466
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

theorem poly_exists_of_number_field_finrank_lem (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      NumberFieldPolyFinrankStruct F d θ f Δ co := by
  obtain ⟨θ, aux_sym_8921, hθ⟩ := aux_lem_5838 F d hd
  obtain ⟨f, h_step_16576, hfd, aux_sym_5102, hind, hf⟩ := poly_lin_indep_eq_zero_of_number_field_lem F d θ hd aux_sym_8921 hθ
  obtain ⟨Δ, hΔ, h_step_20222, h_step_40255, h_step_40667⟩ :=
    aux_lem_21336 F d θ f hd h_step_16576 hfd aux_sym_5102 hind hθ
  choose c hc using h_step_40667
  have aux_sym_1264 (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := aux_le_lem_3448 F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c aux_sym_1264,
    { finrank_eq := hd
      monic := h_step_16576
      natDegree_eq := hfd
      aeval_eq_zero := aux_sym_5102
      linearIndependent := hind
      aux_sym_7186 := h_step_20222
      ne_zero := hΔ
      fld_2940 := h_step_40255.trans <|
        mul_le_mul_of_nonneg_right (aux_le_lem_3941 d) hL
      coeff_fld_3 := hf
      aux_sym_2870 := hθ.trans <|
        mul_le_mul_of_nonneg_right (aux_le_lem_2768 d) hL
      aux_sym_684 := hc
      log_le_of_number_field_poly_lem := fun x a =>
        log_le_of_number_field_poly_lem F d θ f Δ hd h_step_16576 hfd aux_sym_5102 hind hθ hΔ h_step_40255 x (c x) (hc x) a }⟩

end aux_sym_4781.AuxNs4956
