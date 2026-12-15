import Proofs.ComplexAnalytic.PolynomialRingsNs1072MatrixLinearMatrix
import Proofs.MatrixLinear.PolynomialRingsNs1072
import Proofs.MatrixLinear.PolynomialRingsNs1072SubmoduleMatrixAbs
import Proofs.MatrixLinear.PolynomialRingsNs1000MatrixLinearEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix Filter Metric PureShimura.L PureShimura.H
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
variable {D : PolynomialRingsNs280} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}

open Polynomial in
theorem exp_le_lem_18 (mvpoly_poly_ne_zero_of_finrank_compact_lem : IsMvpolyPolyDerivExistsPred10) (artin_galois_le_lem_820 : IsAbsExistsPred70) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lo : Z.IsMatrixLinearLePred112) (matrix_det_prod_eq_lem_42 : IsExpNormExistsPred26) (linear_recurrence_eq_lem_798 : artinGaloisDef_426) (c : ComplexAnalyticNs30 D)
    (b : D.Base 3 θ 𝒯) : ∃ k : ℕ, ∀ P (c₀ : ℝ), 0 < c₀ → ∀ᶠ k₁ : ℕ in atTop, ∀ y V (B : ℕ) (X : ℝ), D.PolynomialRingsNs6 P c₀ y → D.ArtinGaloisNs1668 V y → D.SchemesCurvesNs30 V B →
      2 ≤ X → B ≤ X → Real.exp (-X) ≤ normSumProdDef D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ PolynomialRingsNs1072 θ V y (D.finrankDef_12 V y) (Real.exp (X ^ k₁) ^ k) Y := by
  obtain ⟨k, st⟩ := core_arithmetic_exists_lem_302 c
  obtain ⟨c₁, c₂, matrix_linear_eq_lem_2250⟩ := core_arithmetic_eq_lem_7248 (D := D) linear_recurrence_eq_lem_798
  obtain ⟨w, -, hw⟩ := b.full
  have polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 (w * 1) fun y => θ y i := fun i =>
    (hw 1 _).2 ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i, fun y _ => (MvPolynomial.eval_X i).symm⟩
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 _ (CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (D := D))
  refine ⟨k, fun P c₀ c0 => ?_⟩
  obtain ⟨𝒞, fin, polynomial_rings_iff_lem_290⟩ := mvpoly_poly_ne_zero_of_finrank_compact_lem D P c₀ c0
  obtain ⟨A, hA⟩ := artin_galois_le_lem_820 D P c₀ c0
  obtain ⟨K, hK⟩ := exists_nat_ge A
  refine ((eventually_all_finite fin (p := fun a (k₁ : ℕ) => ∀ y V (B : ℕ) (X : ℝ), y ∈ a.set → D.PolynomialRingsNs6 P c₀ y → D.ArtinGaloisNs1668 V y → D.SchemesCurvesNs30 V B →
    2 ≤ X → B ≤ X → Real.exp (-X) ≤ normSumProdDef D θ 𝒯 y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ PolynomialRingsNs1072 θ V y (D.finrankDef_12 V y) (Real.exp (X ^ k₁) ^ k) Y)).2
      fun a _ => ?_).mono fun k₁ h y V B X r => let ⟨a, ha, m⟩ := polynomial_rings_iff_lem_290 y r; h a ha y V B X m r
  obtain ⟨E₀, co⟩ := matrix_linear_prop_of_matrix_lem (fun i => (artin_galois_prop_lem_1672 _).1 (b.artin_galois_prop_lem_1672 i).1) lo Z.PolynomialRingsNs1000.matrix_det_eq_lem_218 (ComplexAnalyticNs6.ComplexAnalyticNs104.polynomial_rings_eq_lem_2490 matrix_linear_eq_lem_10916 submodule_eq_lem_448 finrankDef_12) cn b polynomial_rings_iff_lem_218 m1 a
  obtain ⟨C₂, C0, sqrtNormIntegralDef⟩ := matrix_det_prod_eq_lem_42 D κ θ 𝒯 b a
  obtain ⟨e, he⟩ := poly_abs_le_lem_8 (((C (K : ℝ) * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ + (C (K : ℝ) * X ^ 2 + 3) ^ c₁ + (1 + C |E₀|) * (1 + (X + C C₂) * C C₂))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at he
  filter_upwards [eventually_ge_atTop e] with k₁ hk y V B X m r o d PolynomialRingsNs1210 IsFinrankSubmoduleExistsPred4 dp
  replace he := (he X PolynomialRingsNs1210).trans (pow_le_pow_right₀ (by linarith) hk)
  generalize X ^ k₁ = Z at he ⊢
  obtain ⟨v, v1, v2⟩ := hA V y B r o d
  obtain ⟨n, t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := matrix_linear_eq_lem_2250 V y (K * B ^ 2) o (submodule_matrix_abs_exists_lem_2 o d.1 (fun i j => by
    exact_mod_cast (v1 i j).trans (mul_le_mul_of_nonneg_right hK (by positivity))) v2)
  have s1 : (((K * B ^ 2 + 3) ^ c₁ : ℕ) : ℝ) ≤ (K * X ^ 2 + 3) ^ c₁ := by push_cast; gcongr
  have s2 : ((((K * B ^ 2 + 3) ^ c₁ + 2) ^ c₂ : ℕ) : ℝ) ≤ ((K * X ^ 2 + 3) ^ c₁ + 2) ^ c₂ := by push_cast; gcongr
  generalize (K * B ^ 2 + 3) ^ c₁ = B₂ at s1 s2 t2
  generalize (B₂ + 2) ^ c₂ = Y at s2 t2
  have witt_subspace_eq_lem_2272 : ‖y‖ ≤ (X + C₂) * C₂ := by
    have a1 := (dp.trans (sqrtNormIntegralDef y m).2).trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C₂] : C₂ ≤ Real.exp C₂)
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp] at a1
    rw [← div_le_iff₀ C0]
    linarith
  have witt_subspace_eq_lem_3180 := mul_le_mul (le_abs_self E₀) (add_le_add le_rfl witt_subspace_eq_lem_2272 : 1 + ‖y‖ ≤ _) (by positivity) (abs_nonneg E₀)
  have witt_subspace_le_lem_560 : 0 ≤ |E₀| * (1 + (X + C₂) * C₂) := by positivity
  have core_arithmetic_eq_lem_5898 := norm_nonneg y
  have val_mem_lem_44 : (0 : ℝ) ≤ B₂ := B₂.cast_nonneg
  have h_eq_hyp_2210 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have h_eq_hyp_860 := Real.add_one_le_exp Z
  rw [add_mul 1, one_mul] at he
  refine ⟨Y, by linarith, st κ θ V y _ Y n t (by linarith) o (by linarith) (by linarith) t1 (fun l => ⟨(t2 l).1, fun i =>
    le_trans (by exact_mod_cast (t2 l).2.1 i) (by linarith : (B₂ : ℝ) ≤ _), (t2 l).2.2⟩) matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 fun g mvpoly_poly_tot_deg_exists_lem_18 hg => ?_⟩
  rw [← log_sum_prod_exists_lem] at hg
  obtain ⟨i₀, I, -, q⟩ := co g (Real.exp Z)⁻¹ (fun i v => MatrixLinearNs2372.F.linear_recurrence_le_lem θ i (g *ᵥ c.pt v)) mvpoly_poly_tot_deg_exists_lem_18 (by rwa [hg]) (by
    rw [hg, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)) fun _ _ _ => rfl
  exact ⟨i₀, I, q⟩

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
