module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

open AbcStatement Real Module MvPolynomial

namespace AbelianHeightsNs178

private theorem supp_coeff_mem_of_mvpoly_poly_lem_72 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ P.support, |(P.coeff m : ℝ)| = (computable_eq_lem_26 P : ℝ) := by
  simp [computable_eq_lem_26, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

private theorem log_height_log_le_lem_4 {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) :
    Real.log n ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using Real.log_nonneg hB
  · exact Real.log_le_log (by exact_mod_cast hpos) hn

private theorem deriv_zmod_exists_lem {p : ℕ} (Λ : PeriodPair) (i : mvpolyPolyDef_500 p) :
    derivAbsDef Λ i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      derivAbsDef Λ i = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) ∨
        derivAbsDef Λ i = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a) := by
  rcases i with _ | ⟨_ | _, h, a⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h, a, Or.inl rfl⟩
  · exact Or.inr ⟨h, a, Or.inr rfl⟩

end AbelianHeightsNs178

open AbelianHeightsNs178 in
theorem abelian_heights_eq_lem_1034 : AbelianHeightsNs178 := by
  intro h_step_hyp_4118 h_step_hyp_34162 h_step_hyp_38680 h_step_hyp_17684 h_step_hyp_20468 h_step_hyp_52294 p _ L _ j Λ A N T S b a k hp h_step_hyp_26672 h_step_hyp_49662 hN hT hS hb ha hk
  choose Q hQ using h_step_hyp_4118
  have h_eq_hyp_5496 := h_step_hyp_38680 p Λ Q N S b a k hp (fun r z hz => (hQ r).2.2 Λ z hz)
  obtain ⟨γ, hγ⟩ := h_step_hyp_20468 p L j Λ A Q N S b a k h_step_hyp_49662 hS
  rw [h_eq_hyp_5496, ← hγ]
  by_cases h_le_hyp_8336 : γ = 0
  · left
    simp [h_le_hyp_8336]
  right
  set l := tensorLiouvilleDef_6 (finrank ℚ L) (ht j) p with hl
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := (h_step_hyp_34162 p L j Λ A l hp h_step_hyp_26672 h_step_hyp_49662 rfl).2.2 (mvpolyPolyDef_500 p) (mvpolyPolyMvpolyDef_100 Q S b a k)
    (derivAbsDef Λ) γ (deriv_zmod_exists_lem Λ) hγ h_le_hyp_8336
  obtain ⟨IsPolyCoeffNatDegLePred6, hlen⟩ := h_step_hyp_17684 p Q N T S b a k (fun r => ⟨(hQ r).1, (hQ r).2.1⟩) hN hb ha hk
  have val_fld_5822 : 1 ≤ T := by omega
  have h_eq_hyp_7622 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hnum := h_step_hyp_52294 (finrank ℚ L) p T (ht j) (by omega) val_fld_5822 hT h_eq_hyp_7622
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h_ne_zero_hyp_608 : 0 ≤ l := by
    have := Real.log_nonneg hp1
    simp only [hl, tensorLiouvilleDef_6]
    positivity
  have hB : (1 : ℝ) ≤ 7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T := by
    have h_le_hyp_14072 : (1 : ℝ) ≤ T := by exact_mod_cast val_fld_5822
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 10 := one_le_pow₀ hp1
    have h2 : (1 : ℝ) ≤ (14 * (T : ℝ) ^ 2) ^ T := one_le_pow₀ (by nlinarith)
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (∑ m ∈ (mvpolyPolyMvpolyDef_100 Q S b a k).support,
      |((mvpolyPolyMvpolyDef_100 Q S b a k).coeff m : ℝ)|) ≤ Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) := by
    rw [supp_coeff_mem_of_mvpoly_poly_lem_72]
    exact log_height_log_le_lem_4 hB (by exact_mod_cast hlen)
  have h_finrank_le_hyp_42 : ((mvpolyPolyMvpolyDef_100 Q S b a k).totalDegree : ℝ) ≤ T + 3 := by exact_mod_cast IsPolyCoeffNatDegLePred6
  have hsum : (finrank ℚ L : ℝ) * Real.log (∑ m ∈ (mvpolyPolyMvpolyDef_100 Q S b a k).support,
      |((mvpolyPolyMvpolyDef_100 Q S b a k).coeff m : ℝ)|) + l / 10 * (mvpolyPolyMvpolyDef_100 Q S b a k).totalDegree ≤
      l ^ 2 * T / 10 := by
    have h1 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (Nat.cast_nonneg (finrank ℚ L) : (0 : ℝ) ≤ finrank ℚ L)
    have h2 := mul_le_mul_of_nonneg_left h_finrank_le_hyp_42 (by positivity : (0 : ℝ) ≤ l / 10)
    linarith
  have hpos : 0 < ‖((γ : Algebraic2) : ℂ)‖ := by
    rw [norm_pos_iff]
    exact_mod_cast h_le_hyp_8336
  calc Real.exp (-(l ^ 2 * T / 10)) ≤ Real.exp (Real.log ‖((γ : Algebraic2) : ℂ)‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ‖((γ : Algebraic2) : ℂ)‖ := Real.exp_log hpos

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
