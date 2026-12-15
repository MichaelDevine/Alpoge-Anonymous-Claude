module
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEqPart3
public import Proofs.CoreArithmetic.CorollariesSumExpPrime

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open scoped Manifold Topology in
private theorem complex_analytic_eq_of_diff_cont_lem {D f g : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (hfg : ∀ τ, D τ ≠ 0 → f τ = g τ) : f = g := by
  obtain ⟨τ₀, h_step_hyp_15398⟩ := hD0
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ z in 𝓝 τ₀, (f - g) z = 0 :=
    (hD.continuous.continuousAt.eventually_ne h_step_hyp_15398).mono fun z hz =>
      sub_eq_zero.2 (hfg z hz)
  have h0 := UpperHalfPlane.eq_zero_of_frequently (hf.sub hg)
    (matrix_linear_eq_of_mvpoly_poly_lem_12.filter_mono nhdsWithin_le_nhds).frequently
  exact sub_eq_zero.1 h0

open scoped Manifold in
private theorem matrix_linear_eq_lem_7790 {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ => f (γ • τ) := by
  have h := hf.slash 0 (γ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ModularForm.SL_slash_def] at h
  simpa using h
theorem matrix_linear_exists_of_matrix_zmod_lem_10 (hL : IsMatrixPrimeSumExistsPred) (hW : IsPrimeZmodEqPred4) (hE : IsPrimeZmodExistsPred2) (hG : IsPrimeZmodNeZeroPred2) (hS : IsPrimeZmodExistsPred22) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (hR : IsPrimeZmodEqPred12) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (hO : IsAnalyticOrderEqZeroPred) (hp : 1000 ≤ p) {a : ℕ → ℤ} (ha : CoreArithmeticNs3652 1 1 discrMatrixDef (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (val_fld_4140 : ∀ P ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p, lam P = 0) :
    ∃ G, CoreArithmeticNs1922 G (matrixZmodDef_30 lam) := by
  obtain ⟨D, G, hD, hD0, h_le_hyp_5934, h_mem_hyp_3828, h_step_hyp_27566, h_step_hyp_45194, h_step_hyp_14776, h_step_hyp_18170, y₀, hy₀⟩ :=
    diff_matrix_zmod_iff_lem hL hW hE hG hS matrix_eq_zero_lem_168 h_mem_hyp_3164 ha ha0 lam val_fld_4140
  obtain ⟨G', hG', hGG'⟩ :=
    complex_analytic_prop_of_diff_matrix_lem hL hW hE hG hS matrix_eq_zero_lem_168 hR h_mem_hyp_3164 hO hp hD hD0 h_le_hyp_5934 h_mem_hyp_3828 h_step_hyp_27566 h_step_hyp_45194 h_step_hyp_14776 h_step_hyp_18170
  have hT : ∀ X τ, G' X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G' X τ := by
    intro X
    refine congrFun (complex_analytic_eq_of_diff_cont_lem (f := fun τ => G' X (ModularGroup.T • τ))
      (g := fun τ => ZMod.stdAddChar X.det * G' X τ) hD hD0
      (matrix_linear_eq_lem_7790 (hG' X) _) (mdifferentiable_const.mul (hG' X)) fun τ hτ => ?_)
    rw [hGG' X _ ((h_step_hyp_27566 τ).1 hτ), hGG' X τ hτ, h_step_hyp_14776 X τ hτ]
  have hper : ∀ X (τ : ℍ), G' X ((p : ℝ) +ᵥ τ) = G' X τ := by
    intro X τ
    have hn : ∀ n : ℕ, G' X ((n : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det ^ n * G' X τ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul, hT, ih, pow_succ]
        ring
    rw [hn p, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul]
  refine ⟨G', fun X => ?_, fun m X hm => ?_, fun X => ?_⟩
  · refine core_arithmetic_prop_of_has_sum_lem_8 (hG' X) (hper X) (y₀ := y₀) fun τ hτ => ?_
    obtain ⟨h_step_hyp_32778, hsum⟩ := hy₀ τ hτ
    rw [hGG' X τ h_step_hyp_32778]
    exact hsum X
  · have hmem : Finsupp.single (m, X) (1 : ℚ) ∈ IsSubmoduleMatrixAbsExistsPred4 p ⊔ IsSubmoduleMatrixDetExistsPred p :=
      Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))
    simp [matrixZmodDef_30, val_fld_4140 _ hmem]
  · open scoped Manifold in
    have hrhs : MDiff fun τ : ℍ => (τ : ℂ) ^ 2 *
        (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) * G' Y τ) := by
      refine (UpperHalfPlane.mdifferentiable_coe.pow 2).mul (mdifferentiable_const.mul ?_)
      have := MDifferentiable.sum (t := Finset.univ)
        (fun Y _ => mdifferentiable_const.mul (hG' Y) :
          ∀ Y ∈ Finset.univ, MDiff fun τ : ℍ => ZMod.stdAddChar (-matrixZmodMatrixDef_16 X Y) * G' Y τ)
      convert this using 1
      funext τ
      simp
    refine congrFun (complex_analytic_eq_of_diff_cont_lem hD hD0 (matrix_linear_eq_lem_7790 (hG' X) _) hrhs
      fun τ hτ => ?_)
    rw [hGG' X _ ((h_mem_hyp_3828 τ).1 hτ), h_step_hyp_45194 X τ hτ]
    congr 2
    exact Finset.sum_congr rfl fun Y _ => by rw [hGG' Y τ hτ]

end Corollaries
