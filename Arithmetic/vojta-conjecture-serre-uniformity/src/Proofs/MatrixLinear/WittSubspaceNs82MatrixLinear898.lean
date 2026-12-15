import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open Polynomial NumberField Arithmetic2.WittSubspaceNs70

private def matrixLinearDef_898 {K : Type} [Field K] (σ : K →+* ℂ) : AbsoluteValue K ℝ where
  toFun x := ‖σ x‖
  map_mul' x y := by simp
  nonneg' x := norm_nonneg _
  eq_zero' x := by simp
  add_le' x y := by simpa using norm_add_le (σ x) (σ y)

private theorem matrix_linear_le_of_coeff_lem_2 {K : Type} [Field K] (abv : AbsoluteValue K ℝ) (f g : K[X]) (m n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hf : ∀ k, abv (f.coeff k) ≤ x) (hg : ∀ k, abv (g.coeff k) ≤ x) (i j : Fin (m + n)) :
    abv (sylvester f g m n i j) ≤ x := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg, hx]

private theorem witt_subspace_le_of_inf_place_lem_12 {K : Type} [Field K] [NumberField K] (α : K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ σ : K →+* ℂ, ‖σ α‖ ≤ r) : house α ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun σ => h σ

private theorem exp_le_lem_332 (q : ℕ) (B' : ℝ) (hq : 1 ≤ q) (hB : 0 ≤ B') :
    ((q + (q - 1)).factorial : ℝ) * (q * Real.exp B') ^ (q + (q - 1)) ≤
      Real.exp (8 * q ^ 2 * (B' + 1)) := by
  set N := q + (q - 1)
  have hN2 : (N : ℝ) ≤ 2 * q := by
    have : N ≤ 2 * q := by omega
    exact_mod_cast this
  have h_step_hyp_16228 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfac : (N.factorial : ℝ) ≤ (2 * q : ℝ) ^ N := by
    calc (N.factorial : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow N
      _ = (N : ℝ) ^ N := by push_cast; ring
      _ ≤ (2 * q : ℝ) ^ N := by gcongr
  have h_exp_le_hyp_150 : (2 * q : ℝ) ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q : ℝ)]
  have hq' : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  calc ((N.factorial : ℕ) : ℝ) * (q * Real.exp B') ^ N
      ≤ (2 * q : ℝ) ^ N * (q * Real.exp B') ^ N := by gcongr
    _ = (2 * q * q * Real.exp B') ^ N := by rw [← mul_pow]; ring
    _ ≤ (Real.exp (2 * q) * Real.exp q * Real.exp B') ^ N := by gcongr
    _ = Real.exp (N * (3 * q + B')) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (8 * q ^ 2 * (B' + 1)) := by
        apply Real.exp_le_exp.2
        have h3 : 0 ≤ 3 * (q : ℝ) + B' := by positivity
        calc (N : ℝ) * (3 * q + B') ≤ 2 * q * (3 * q + B') := by gcongr
          _ ≤ 8 * q ^ 2 * (B' + 1) := by
            nlinarith [mul_nonneg (mul_nonneg hB (by positivity : (0 : ℝ) ≤ q)) (by linarith : (0 : ℝ) ≤ 4 * q - 1)]

theorem matrix_linear_eq_lem_4130 : PolyDerivSeparableStruct := by
  intro F _ _ q f B' hq IsPolyCoeffNatDegLePred6 hsep hB h_step_hyp_40776
  set φ := algebraMap (𝓞 F) F
  have hφ : Function.Injective φ := RingOfIntegers.coe_injective
  set IsArtinGaloisExistsPred252 := f.map φ with h_mem_hyp_1680
  have h_nat_deg_hyp_76 : IsArtinGaloisExistsPred252.natDegree = q := by rw [h_mem_hyp_1680, natDegree_map_eq_of_injective hφ, IsPolyCoeffNatDegLePred6]
  have h_finrank_lt_hyp_14 : (derivative IsArtinGaloisExistsPred252).natDegree = q - 1 := by rw [natDegree_derivative, h_nat_deg_hyp_76]
  obtain ⟨u, w, -, -, coreArithmeticDef_2274⟩ := exists_mul_add_mul_eq_C_resultant (m := q) (n := q - 1) f (derivative f)
    IsPolyCoeffNatDegLePred6.le ((natDegree_derivative_le f).trans (by rw [IsPolyCoeffNatDegLePred6])) (Or.inl (by omega))
  have mvpoly_poly_coeff_eq_lem_106 : φ (resultant f (derivative f) q (q - 1)) = resultant IsArtinGaloisExistsPred252 (derivative IsArtinGaloisExistsPred252) q (q - 1) := by
    rw [h_mem_hyp_1680, derivative_map, resultant_map_map]
  refine ⟨resultant f (derivative f) q (q - 1), u, w, ?_, ?_, ?_⟩
  · intro h0
    have coeff_ne_zero_of_val_lem := resultant_ne_zero IsArtinGaloisExistsPred252 (derivative IsArtinGaloisExistsPred252) hsep
    rw [h_nat_deg_hyp_76, h_finrank_lt_hyp_14, ← mvpoly_poly_coeff_eq_lem_106, h0, map_zero] at coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem rfl
  · rw [← coreArithmeticDef_2274]; ring
  ·
    have hc : ∀ k, house (φ (f.coeff k)) ≤ Real.exp B' := by
      intro k
      have h1 := h_step_hyp_40776 k
      rw [logHeightFinrankDef_2, Real.log_le_iff_le_exp (by positivity)] at h1
      exact (le_max_right _ _).trans h1
    set x : ℝ := q * Real.exp B' with hx
    have h_step_hyp_16228 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le h_step_hyp_16228 (Real.one_le_exp hB)
    have hcf : ∀ k, house (IsArtinGaloisExistsPred252.coeff k) ≤ x := by
      intro k
      rw [h_mem_hyp_1680, coeff_map]
      calc house (φ (f.coeff k)) ≤ 1 * Real.exp B' := by rw [one_mul]; exact hc k
        _ ≤ x := mul_le_mul_of_nonneg_right h_step_hyp_16228 (Real.exp_pos _).le
    have hcd : ∀ k, house ((derivative IsArtinGaloisExistsPred252).coeff k) ≤ x := by
      intro k
      rw [coeff_derivative]
      by_cases hk : k + 1 ≤ q
      · have hcast : ((k : F) + 1) = ((k + 1 : ℕ) : F) := by push_cast; ring
        rw [hcast, mul_comm, house_nat_mul]
        have hk' : ((k + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hk
        calc ((k + 1 : ℕ) : ℝ) * house (IsArtinGaloisExistsPred252.coeff (k + 1)) ≤ q * Real.exp B' :=
              mul_le_mul hk' (by rw [h_mem_hyp_1680, coeff_map]; exact hc (k + 1)) (house_nonneg _) (by positivity)
          _ = x := rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        simp only [house, map_zero, norm_zero]
        linarith
    have h_step_hyp_7268 : house (φ (resultant f (derivative f) q (q - 1))) ≤
        ((q + (q - 1)).factorial : ℝ) * x ^ (q + (q - 1)) := by
      rw [mvpoly_poly_coeff_eq_lem_106]
      refine witt_subspace_le_of_inf_place_lem_12 _ (by positivity) fun σ => ?_
      have diff_det_eq_of_matrix_lem_6 := Matrix.det_le (abv := matrixLinearDef_898 σ) (A := sylvester IsArtinGaloisExistsPred252 (derivative IsArtinGaloisExistsPred252) q (q - 1)) (x := x)
        (matrix_linear_le_of_coeff_lem_2 _ _ _ _ _ (by positivity)
          (fun k => (norm_embedding_le_house _ σ).trans (hcf k))
          (fun k => (norm_embedding_le_house _ σ).trans (hcd k)))
      simpa [matrixLinearDef_898, resultant, nsmul_eq_mul] using diff_det_eq_of_matrix_lem_6
    have hpos : 0 < max 1 (house (φ (resultant f (derivative f) q (q - 1)))) := by positivity
    show Real.log (max 1 (house (φ _))) ≤ _
    rw [Real.log_le_iff_le_exp hpos]
    refine max_le ?_ ?_
    · exact Real.one_le_exp (by positivity)
    · exact h_step_hyp_7268.trans (exp_le_lem_332 q B' hq hB)

end Arithmetic2.WittSubspaceNs82
