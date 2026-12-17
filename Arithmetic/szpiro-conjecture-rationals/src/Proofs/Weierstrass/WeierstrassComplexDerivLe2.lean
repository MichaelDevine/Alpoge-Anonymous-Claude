module

public import Proofs.Weierstrass.WeierstrassMatrixDet

@[expose] public section

namespace AuxNs3019

open Real

private theorem complex_log_le_of_weierstrass_lem (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (auxDef_564 (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h_step_16249 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : auxDef_564 (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [auxDef_564, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have h_step_34892 : (864 : ℝ) ≤ auxDef_564 (W.map (Int.castRingHom ℂ)) := by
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
private theorem le_of_weierstrass_finset_lem (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ auxDef_2138 A B) (N : ℕ)
    (hN : ∀ s : Finset (auxDef_2138 A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    weierstrassCardDef W ≤ N := by
  unfold weierstrassCardDef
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

theorem aux_lem_16034 : auxDef_1347 := by
  intro h_step_56114 hCoeff h_step_38537 h_step_17552 h_step_4470 h_step_41842 h_step_48679 h_step_3579 r k δ hδ
  obtain ⟨C₁, hC₁⟩ := h_step_17552 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := h_step_4470 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, h_step_28926⟩ := h_step_3579 k
  obtain ⟨N₀, hN₀⟩ := h_step_48679
  obtain ⟨_, _, hSM⟩ := h_step_41842
  have h_step_20122 : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro W L M f G θ h_step_6957 hG hθ P hP
  obtain ⟨hΔ, aux_sym_2099, -, hM, hf⟩ := h_step_6957
  have hE := h_step_56114 W hΔ aux_sym_2099
  have h_step_53513 := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := h_step_38537 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ aux_sym_2099
  have hT : weierstrassCardDef (W.baseChange ℚ) ≤ N₀ := le_of_weierstrass_finset_lem _ e N₀ (hN₀ A B hdisc)
  have h_step_54887 := (hC₂ W hΔ aux_sym_2099).1
  have hR := h_step_28926 W hΔ aux_sym_2099 P hP
  have aux_sym_5417 := complex_log_le_of_weierstrass_lem W hΔ
  have aux_sym_7333 : 0 < M := hM
  have h_step_52482 : (0 : ℝ) < M := by exact_mod_cast aux_sym_7333
  have h_step_7190 : (0 : ℝ) < aux_sym_5228 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd aux_sym_7333
  have hNM : (aux_sym_5228 W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd aux_sym_7333 hdvd
  have aux_sym_5406 : (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ (aux_sym_5228 W : ℝ) ^ (-(1 / 2 + δ / 2)) :=
    Real.rpow_le_rpow_of_nonpos h_step_7190 hNM (by linarith)
  have hsplit :
      (M : ℝ) ^ (1 / 2 + θ + δ) = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) := by
    rw [← Real.rpow_add h_step_52482]
    congr 1
    ring
  have hinv : (M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2)) = 1 := by
    rw [← Real.rpow_add h_step_52482, add_neg_cancel, Real.rpow_zero]
  have hp1 : 0 < (M : ℝ) ^ (θ + δ / 2) := Real.rpow_pos_of_pos h_step_52482 _
  have h_step_27742 : c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2)) ≤ integralWeierstrassDef (W.map (Int.castRingHom ℝ)) :=
    (mul_le_mul_of_nonneg_left aux_sym_5406 hc₂.le).trans h_step_54887
  have hR' : c₃ ≤ aux_decl_123 (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (auxDef_564 (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ aux_sym_5417
    nlinarith
  have hA : c₂ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) := by
    calc c₂ * (M : ℝ) ^ (θ + δ / 2)
        = (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
            (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [show (M : ℝ) ^ (θ + δ / 2) * (M : ℝ) ^ (1 / 2 + δ / 2) *
              (c₂ * (M : ℝ) ^ (-(1 / 2 + δ / 2))) = (M : ℝ) ^ (θ + δ / 2) * c₂ *
              ((M : ℝ) ^ (1 / 2 + δ / 2) * (M : ℝ) ^ (-(1 / 2 + δ / 2))) by ring, hinv]
          ring
      _ ≤ _ := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left h_step_27742 (by positivity)
  have h_step_2030 : c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) ≤
      (M : ℝ) ^ (1 / 2 + θ + δ) * integralWeierstrassDef (W.map (Int.castRingHom ℝ)) *
        aux_decl_123 (W.baseChange ℚ) P := by
    have h_step_7972 : 0 ≤ c₂ * (M : ℝ) ^ (θ + δ / 2) := by positivity
    calc c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2) = (c₂ * (M : ℝ) ^ (θ + δ / 2)) * c₃ := by ring
      _ ≤ _ := mul_le_mul hA hR' hc₃.le (h_step_7972.trans hA)
  have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h1 : ‖iteratedDeriv r G 1‖ / r.factorial ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) :=
    (div_le_self (norm_nonneg _) hfac).trans
      (h_step_53513.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp1.le))
  have h2 : (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have h_step_32226 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  calc ‖iteratedDeriv r G 1‖ / r.factorial * (weierstrassCardDef (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ / 2) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (mul_nonneg h_step_20122 hp1.le)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃ * (M : ℝ) ^ (θ + δ / 2)) := by
        rw [div_mul_eq_mul_div, eq_div_iff h_step_32226.ne']
        ring
    _ ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * ((M : ℝ) ^ (1 / 2 + θ + δ) *
          integralWeierstrassDef (W.map (Int.castRingHom ℝ)) * aux_decl_123 (W.baseChange ℚ) P) :=
        mul_le_mul_of_nonneg_left h_step_2030 (div_nonneg (mul_nonneg h_step_20122 (sq_nonneg _)) h_step_32226.le)
    _ = _ := by ring

end AuxNs3019
