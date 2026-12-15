module

public import Proofs.MatrixLinear.CorollariesMatrixLinear880

@[expose] public section

namespace Corollaries

open Real

private theorem witt_subspace_le_lem_172 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (normDef (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h_abs_le_hyp_96 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : normDef (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [normDef, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have h_eq_hyp_6070 : (864 : ℝ) ≤ normDef (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private theorem witt_subspace_le_of_card_lem (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ WittSubspaceStruct44 A B) (N : ℕ)
    (hN : ∀ s : Finset (WittSubspaceStruct44 A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    cardDef_30 W ≤ N := by
  unfold cardDef_30
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private theorem abelian_heights_eq_lem_130 (n : ℕ) :
    1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 1) / 2 := by
  push_cast
  field_simp
  ring

theorem abelian_heights_eq_lem_3180 : IsMatrixLinearEqPred976 := by
  intro C P R s t h_mem_hyp_4378 hCoeff h_step_hyp_43640 h_step_hyp_19830 h_step_hyp_5076 h_step_hyp_47336 h_step_hyp_54988 h_step_hyp_4060 r k n W L M f G θ
    h_mem_hyp_568 hG hθ Q hQ
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, -, hM, hf⟩ := h_mem_hyp_568
  have hE := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_60468 := h_step_hyp_19830 r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := h_step_hyp_43640 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := h_step_hyp_47336 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hT : cardDef_30 (W.baseChange ℚ) ≤ t := witt_subspace_le_of_card_lem _ e t (h_step_hyp_54988 A B hdisc)
  have h_step_hyp_61992 := (h_step_hyp_5076 (2 * n + 1) W hΔ artin_galois_exists_of_submodule_matrix_lem).1
  have hR := h_step_hyp_4060 k W hΔ artin_galois_exists_of_submodule_matrix_lem Q hQ
  have diff_on_diff_exists_lem_8 := witt_subspace_le_lem_172 W hΔ
  rw [abelian_heights_eq_lem_130] at h_step_hyp_60468 h_step_hyp_61992
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have prop_fld_1244 : 0 ≤ δ := by rw [hδ]; positivity
  have prop_fld_1538 : 0 < M := hM
  have h_lt_hyp_2154 : (0 : ℝ) < M := by exact_mod_cast prop_fld_1538
  have h_le_hyp_1950 : (0 : ℝ) < abelianHeightsDef_422 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd prop_fld_1538
  have hNM : (abelianHeightsDef_422 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd prop_fld_1538 hdvd
  have deriv_coeff_nat_deg_le_lem_6 : (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ (abelianHeightsDef_422 W : ℝ) ^ (-(1 / 2 + δ / 2)) :=
    Real.rpow_le_rpow_of_nonpos h_le_hyp_1950 hNM (by linarith)
  have hsplit :
      (M : ℝ) ^ (1 / 2 + θ + δ) = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) := by
    rw [← Real.rpow_add h_lt_hyp_2154]
    congr 1
    ring
  have hinv : (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) = 1 := by
    rw [← Real.rpow_add h_lt_hyp_2154, add_neg_cancel, Real.rpow_zero]
  have h_step_hyp_14296 : 1 ≤ (P (2 * n + 1) : ℝ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
      (M : ℝ) ^ (1 / 2 + δ / 2) := by
    calc (1 : ℝ) = (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) := hinv.symm
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 2) *
            ((P (2 * n + 1) : ℝ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ))) :=
          mul_le_mul_of_nonneg_left (deriv_coeff_nat_deg_le_lem_6.trans h_step_hyp_61992) (by positivity)
      _ = _ := by ring
  have hR1 : 1 ≤ (R k : ℝ) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) Q := (one_le_pow₀ diff_on_diff_exists_lem_8).trans hR
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤
      (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans h_step_hyp_60468
  have h2 : (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ / 2) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
            (M : ℝ) ^ (1 / 2 + δ / 2)) * ((R k : ℝ) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) Q)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le h_step_hyp_14296 hR1)
    _ = _ := by
        rw [hsplit]
        unfold matrixLinearDef_1322
        push_cast
        ring

end Corollaries
