import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212
import Proofs.WittSubspace.WittSubspaceNs1164WittSubspaceLe
import Proofs.MatrixLinear.WittSubspaceNs1164CoeffNatDeg
import Proofs.ArtinGalois.WittSubspaceNs1164DiscrFinrankSqrt

section

noncomputable section

namespace ExplicitBounds.MatrixLinearNs2016

open NumberField ExplicitBounds.WittSubspaceNs1164 Polynomial

variable {F : Type} [Field F] [NumberField F]

private theorem discr_abs_le_lem_24 : 1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6
  linarith [Real.log_nonneg h]

private theorem finrank_abs_le_lem_6 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  rw [← WittSubspaceNs1164.norm_abs_eq_of_prod_lem_2, ← WittSubspaceNs1164.finrank_card_abs_ne_zero_lem_2,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

private theorem mvpoly_poly_coeff_le_lem_82 {d : ℕ} (hd : Module.finrank ℚ F = d) (θ : F) (f : ℤ[X])
    (artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ max 1 (house θ) ^ d * 2 ^ d := by
  have hc := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  have e : ‖algebraMap ℤ ℚ (f.coeff i)‖ = |(f.coeff i : ℝ)| := by simp [Int.norm_eq_abs]
  rw [artin_galois_exists_of_submodule_matrix_lem, coeff_map, e, hd, max_comm] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_two_pow d (d / 2))
    (by positivity))

private theorem deriv_le_of_coeff_nat_deg_lem (θ : F) (f : ℤ[X]) {d : ℕ} (IsPolyCoeffNatDegLePred6 : f.natDegree = d)
    (hd : 0 < d) {M H : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (hH : 1 ≤ H) (hθ : house θ ≤ H) :
    house (aeval θ (derivative f)) ≤ d * (d * M * H ^ (d - 1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hc 0)
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aeval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hi
  rw [zsmul_eq_mul]
  refine (house_mul_le _ _).trans (mul_le_mul ?_ ?_ (house_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hM))
  · rw [house_intCast, coeff_derivative]
    push_cast
    rw [abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1)]
    exact mul_le_mul (by exact_mod_cast Nat.succ_le_of_lt hi) (hc _) (abs_nonneg _) (by positivity)
  · rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hθ _).trans (pow_le_pow_right₀ hH (by omega))

private theorem combinatorics_graph_le_of_log_abs_lem {d : ℕ} (hd : 0 < d) {N : ℤ} {H L : ℝ} (hH : 1 ≤ H)
    (hL : 1 ≤ L) (diff_on_diff_exists_lem_8 : Real.log H ≤ 2 * (d + 1) * L)
    (hN : |(N : ℝ)| ≤ (d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :
    Arithmetic2.artinGaloisDef N ≤ 4 * (d + 1) ^ 3 * L := by
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB : (1 : ℝ) ≤ d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1)) :=
    one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_3242 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_3242 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH)
        (one_le_pow₀ one_le_two))) (one_le_pow₀ hH))
  have h_log_le_hyp_1030 : Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) =
      d * (2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      Nat.cast_sub hd, Nat.cast_one]
    ring
  have h_diff_hyp_84 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_step_hyp_52066 : 2 * Real.log d + d * Real.log 2 + (2 * d - 1) * Real.log H ≤
      (4 * (d : ℝ) ^ 2 + 5 * d - 2) * L := by
    nlinarith [mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by linarith : (0 : ℝ) ≤ 2 * d - 1),
      mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 (by positivity : (0 : ℝ) ≤ d)]
  calc Arithmetic2.artinGaloisDef N ≤ Real.log ((d * (d * (H ^ d * 2 ^ d) * H ^ (d - 1))) ^ d) :=
        Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB) hN)
    _ ≤ d * ((4 * (d : ℝ) ^ 2 + 5 * d - 2) * L) := by
        rw [h_log_le_hyp_1030]
        exact mul_le_mul_of_nonneg_left h_step_hyp_52066 (by positivity)
    _ ≤ 4 * (d + 1) ^ 3 * L := by nlinarith

theorem mvpoly_poly_ne_zero_lem_194 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F)
    (f : Polynomial ℤ) (hd : Module.finrank ℚ F = d) (h_step_hyp_18768 : f.Monic) (IsPolyCoeffNatDegLePred6 : f.natDegree = d)
    (witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval θ f = 0) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (hθ : Real.log (max 1 (house (θ : F))) ≤ 2 * (d + 1) * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧
      (∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ) ∧
      Arithmetic2.artinGaloisDef Δ ≤ 4 * (d + 1) ^ 3 * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F ∧
      ∀ x : 𝓞 F, ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have core_arithmetic_prop_of_abs_lem_6 : 0 < d := hd ▸ Module.finrank_pos
  have h_eq_hyp_6332 := WittSubspaceNs1164.lin_indep_eq_lem_8 d θ hind
  have h_mem_hyp_1680 : aeval (θ : F) f = 0 := by rw [← WittSubspaceNs1164.mvpoly_poly_exists_lem_72, witt_subspace_prop_of_mvpoly_poly_lem_138]; rfl
  obtain ⟨N, hN, A, B, hAB⟩ :=
    WittSubspaceNs1164.deriv_eq_of_finrank_lin_indep_lem d (θ : F) h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6 f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_mem_hyp_1680
  have h_step_hyp_6262 : (((-1) ^ (d * (d - 1) / 2) * N : ℤ) : ℚ) =
      Algebra.discr ℚ (WittSubspaceNs1164.finrankLinIndepDef d (θ : F) h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6).basis := by
    rw [WittSubspaceNs1164.discr_deriv_eq_of_finrank_lin_indep_lem d (θ : F) h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6 f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_mem_hyp_1680, ← hN]
    push_cast
    rfl
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A,
    C ((-1) ^ (d * (d - 1) / 2)) * B, by rw [C_mul, ← hAB]; ring⟩, ?_,
    WittSubspaceNs1164.matrix_linear_prop_of_discr_finrank_lem_2 d θ h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6 f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 witt_subspace_prop_of_mvpoly_poly_lem_138 _ h_step_hyp_6262⟩
  · have := Algebra.discr_not_zero_of_basis ℚ
      (WittSubspaceNs1164.finrankLinIndepDef d (θ : F) h_eq_hyp_6332 hd core_arithmetic_prop_of_abs_lem_6).basis
    rw [← h_step_hyp_6262] at this
    exact_mod_cast this
  · have hH := le_max_left 1 (house (θ : F))
    have h_step_hyp_7268 := deriv_le_of_coeff_nat_deg_lem (θ : F) f IsPolyCoeffNatDegLePred6 core_arithmetic_prop_of_abs_lem_6
      (mvpoly_poly_coeff_le_lem_82 hd _ f (WittSubspaceNs1164.artin_galois_eq_lem_5032 d (θ : F) h_eq_hyp_6332 f h_step_hyp_18768 IsPolyCoeffNatDegLePred6 h_mem_hyp_1680)) hH
      (le_max_right _ _)
    have hnorm : ((Algebra.norm ℤ (aeval θ (derivative f)) : ℤ) : ℚ) = N := by
      rw [Algebra.coe_norm_int, WittSubspaceNs1164.mvpoly_poly_exists_lem_72, hN]
    have hN' := finrank_abs_le_lem_6 (aeval θ (derivative f))
    rw [Int.cast_injective hnorm, WittSubspaceNs1164.mvpoly_poly_exists_lem_72, hd] at hN'
    replace hN' := hN'.trans (pow_le_pow_left₀ (house_nonneg _) h_step_hyp_7268 _)
    have h_step_hyp_63322 : Arithmetic2.artinGaloisDef ((-1) ^ (d * (d - 1) / 2) * N) = Arithmetic2.artinGaloisDef N := by
      simp only [Arithmetic2.artinGaloisDef, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul]
    rw [h_step_hyp_63322]
    exact combinatorics_graph_le_of_log_abs_lem core_arithmetic_prop_of_abs_lem_6 hH discr_abs_le_lem_24 hθ hN'

end ExplicitBounds.MatrixLinearNs2016
