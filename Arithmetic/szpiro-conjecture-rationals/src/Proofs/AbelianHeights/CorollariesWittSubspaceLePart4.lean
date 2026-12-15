module

public import Proofs.MatrixLinear.CorollariesLseriesDiffLt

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

theorem abelian_heights_eq_lem_1576 : IsMatrixLinearEqPred156 := by
  intro h_mem_hyp_4378 hCoeff h_step_hyp_43640 h_step_hyp_19830 h_step_hyp_5076 h_step_hyp_47336 h_step_hyp_54988 h_step_hyp_4060 r k δ hδ
  obtain ⟨C₁, hC₁⟩ := h_step_hyp_19830 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := h_step_hyp_5076 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, h_lt_hyp_1176⟩ := h_step_hyp_4060 k
  obtain ⟨N₀, hN₀⟩ := h_step_hyp_54988
  obtain ⟨_, _, hSM⟩ := h_step_hyp_47336
  have h_step_hyp_22746 : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro W L M f G θ h_mem_hyp_568 hG hθ P hP
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, -, hM, hf⟩ := h_mem_hyp_568
  have hE := h_mem_hyp_4378 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_60468 := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := h_step_hyp_43640 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hT : cardDef_30 (W.baseChange ℚ) ≤ N₀ := witt_subspace_le_of_card_lem _ e N₀ (hN₀ A B hdisc)
  have h_step_hyp_61992 := (hC₂ W hΔ artin_galois_exists_of_submodule_matrix_lem).1
  have hR := h_lt_hyp_1176 W hΔ artin_galois_exists_of_submodule_matrix_lem P hP
  have diff_on_diff_exists_lem_8 := witt_subspace_le_lem_172 W hΔ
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
  have hp1 : 0 < (M : ℝ) ^ (θ + δ / 2) := Real.rpow_pos_of_pos h_lt_hyp_2154 _
  have h_step_hyp_31450 : c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) :=
    (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hc₂.le).trans h_step_hyp_61992
  have hR' : c₃ ≤ core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (normDef (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ diff_on_diff_exists_lem_8
    nlinarith
  have hA : c₂ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) := by
    calc c₂ * (M : ℝ) ^ (θ + δ / 2)
        = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
            (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [show (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
              (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) = (M : ℝ) ^ (θ + δ / 2) * c₂ *
              ((M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2))) by ring, hinv]
          ring
      _ ≤ _ := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left h_step_hyp_31450 (by positivity)
  have h_eq_hyp_322 : c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) *
        core_arithmetic_eq_lem_88 (W.baseChange ℚ) P := by
    have h_le_hyp_2168 : 0 ≤ c₂ * (M : ℝ) ^ (θ + δ / 2) := by positivity
    calc c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) = (c₂ * (M : ℝ) ^ (θ + δ / 2)) * c₃ := by ring
      _ ≤ _ := mul_le_mul hA hR' hc₃.le (h_le_hyp_2168.trans hA)
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans
      (h_step_hyp_60468.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1.le))
  have h2 : (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have h_le_hyp_9020 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (cardDef_30 (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (mul_nonneg h_step_hyp_22746 hp1.le)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2)) := by
        rw [div_mul_eq_mul_div, eq_div_iff h_le_hyp_9020.ne']
        ring
    _ ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * ((M : ℝ) ^ (1 / 2 + θ + δ) *
          IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ)) * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P) :=
        mul_le_mul_of_nonneg_left h_eq_hyp_322 (div_nonneg (mul_nonneg h_step_hyp_22746 (sq_nonneg _)) h_le_hyp_9020.le)
    _ = _ := by ring

end Corollaries
