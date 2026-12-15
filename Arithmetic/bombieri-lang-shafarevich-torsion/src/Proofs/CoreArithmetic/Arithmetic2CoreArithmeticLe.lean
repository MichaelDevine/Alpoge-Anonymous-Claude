module
public import Proofs.MatrixLinear.Arithmetic2FinrankLogNat

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville NumberField

theorem core_arithmetic_le_lem_4008 (d : ℕ) : 4 * ((d : ℝ) + 1) ^ 3 ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have : 0 ≤ ((d : ℝ) + 1) ^ 3 := by positivity
  linarith

theorem core_arithmetic_le_lem_3918 (d : ℕ) : 2 * ((d : ℝ) + 1) ≤ (primitiveElementConstant d : ℝ) := by
  unfold primitiveElementConstant
  push_cast
  have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h2 : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith

theorem core_arithmetic_le_lem_676 : IsMatrixLinearEqPred1432 := by
  intro h_eq_hyp_8170 hMin h_step_hyp_62018 h_eq_hyp_8192 F _ _ d hd
  have hX : 0 ≤ discrLogAbsDef_16 F := zero_le_one.trans (discr_abs_le_lem_20 F)
  obtain ⟨θ, IsPolyCoeffNatDegLePred6, hθ⟩ := h_eq_hyp_8170 F d hd
  obtain ⟨f, h_step_hyp_18768, hfd, witt_subspace_prop_of_mvpoly_poly_lem_138, hind, h_step_hyp_38594⟩ := hMin F d θ hd IsPolyCoeffNatDegLePred6 hθ
  obtain ⟨Δ, coeff_ne_zero_of_val_lem, h_step_hyp_22856, h_step_hyp_45600, h_step_hyp_46074⟩ := h_step_hyp_62018 F d θ f hd h_step_hyp_18768 hfd witt_subspace_prop_of_mvpoly_poly_lem_138 hind hθ
  choose c hc using h_step_hyp_46074
  have huniq : ∀ v w : Fin d → ℤ,
      ∑ a : Fin d, v a • θ ^ (a : ℕ) = ∑ a : Fin d, w a • θ ^ (a : ℕ) → v = w := by
    intro v w h
    have h0 : ∑ a : Fin d, (v - w) a • θ ^ (a : ℕ) = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
    funext a
    have := Fintype.linearIndependent_iff.1 hind (v - w) h0 a
    simpa [sub_eq_zero] using this
  have matrix_linear_le_lem_250 : ∀ x y : 𝓞 F, c (x + y) = c x + c y := by
    intro x y
    apply huniq
    rw [← hc (x + y)]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hc x, ← hc y, mul_add]
  let co : 𝓞 F →+ (Fin d → ℤ) := AddMonoidHom.mk' c matrix_linear_le_lem_250
  have matrix_linear_eq_lem_10524 : ∀ x, co x = c x := fun _ => rfl
  refine ⟨θ, f, Δ, co, ?_⟩
  exact
    { rank := hd
      monic := h_step_hyp_18768
      nat_deg_fld := hfd
      root := witt_subspace_prop_of_mvpoly_poly_lem_138
      indep := hind
      artin_galois_eq_lem_1140 := h_step_hyp_22856
      ne := coeff_ne_zero_of_val_lem
      prop_fld_2086 := le_trans h_step_hyp_45600 (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_4008 d) hX)
      prop_fld_1834 := h_step_hyp_38594
      hθ := le_trans hθ (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_3918 d) hX)
      coord := fun x => by rw [matrix_linear_eq_lem_10524]; exact hc x
      prop_fld_682 := fun x a => by
        rw [matrix_linear_eq_lem_10524]
        exact h_eq_hyp_8192 F d θ f Δ hd h_step_hyp_18768 hfd witt_subspace_prop_of_mvpoly_poly_lem_138 hind hθ coeff_ne_zero_of_val_lem h_step_hyp_45600 x (c x) (hc x) a }

end Arithmetic2
