module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField4

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3397

open aux_sym_4157 Real Module MvPolynomial

namespace AuxNs2058

private theorem coeff_sum_eq_of_mvpoly_lem_33 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ P.support, |(P.coeff m : ℝ)| = (aux_decl_250 P : ℝ) := by
  simp [aux_decl_250, Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]

private theorem log_le_lem_46 {n : ℕ} {B : ℝ} (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) :
    Real.log n ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simpa using Real.log_nonneg hB
  · exact Real.log_le_log (by exact_mod_cast hpos) hn

private theorem weierstrass_zmod_eq_lem {p : ℕ} (Λ : PeriodPair) (i : auxDef_4741 p) :
    weierstrassComplexDef_3 Λ i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      weierstrassComplexDef_3 Λ i = Λ.weierstrassP (aux_sym_8280 Λ h a) ∨
        weierstrassComplexDef_3 Λ i = Λ.derivWeierstrassP (aux_sym_8280 Λ h a) := by
  rcases i with _ | ⟨_ | _, h, a⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h, a, Or.inl rfl⟩
  · exact Or.inr ⟨h, a, Or.inr rfl⟩

end AuxNs2058

open AuxNs2058 in
theorem aux_lem_10530 : AuxNs2058 := by
  intro h_step_3627 h_step_30120 h_step_34158 h_step_15592 h_step_18107 h_step_46287 p _ L _ j Λ A N T S b a k hp h_step_23599 h_step_43967 hN hT hS hb ha hk
  choose Q hQ using h_step_3627
  have h_step_31635 := h_step_34158 p Λ Q N S b a k hp (fun r z hz => (hQ r).2.2 Λ z hz)
  obtain ⟨γ, hγ⟩ := h_step_18107 p L j Λ A Q N S b a k h_step_43967 hS
  rw [h_step_31635, ← hγ]
  by_cases h_step_29846 : γ = 0
  · left
    simp [h_step_29846]
  right
  set l := aux_sym_226 (finrank ℚ L) (ht j) p with hl
  have aux_sym_8976 := (h_step_30120 p L j Λ A l hp h_step_23599 h_step_43967 rfl).2.2 (auxDef_4741 p) (mvpolyMatrixZmodDef_3 Q S b a k)
    (weierstrassComplexDef_3 Λ) γ (weierstrass_zmod_eq_lem Λ) hγ h_step_29846
  obtain ⟨aux_sym_8921, hlen⟩ := h_step_15592 p Q N T S b a k (fun r => ⟨(hQ r).1, (hQ r).2.1⟩) hN hb ha hk
  have aux_sym_9572 : 1 ≤ T := by omega
  have h_step_43670 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hnum := h_step_46287 (finrank ℚ L) p T (ht j) (by omega) aux_sym_9572 hT h_step_43670
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h_step_17229 : 0 ≤ l := by
    have := Real.log_nonneg hp1
    simp only [hl, aux_sym_226]
    positivity
  have hB : (1 : ℝ) ≤ 7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T := by
    have h_step_50869 : (1 : ℝ) ≤ T := by exact_mod_cast aux_sym_9572
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ 10 := one_le_pow₀ hp1
    have h2 : (1 : ℝ) ≤ (14 * (T : ℝ) ^ 2) ^ T := one_le_pow₀ (by nlinarith)
    nlinarith
  have aux_sym_5417 : Real.log (∑ m ∈ (mvpolyMatrixZmodDef_3 Q S b a k).support,
      |((mvpolyMatrixZmodDef_3 Q S b a k).coeff m : ℝ)|) ≤ Real.log (7 * (p : ℝ) ^ 10 * (14 * (T : ℝ) ^ 2) ^ T) := by
    rw [coeff_sum_eq_of_mvpoly_lem_33]
    exact log_le_lem_46 hB (by exact_mod_cast hlen)
  have h_step_13311 : ((mvpolyMatrixZmodDef_3 Q S b a k).totalDegree : ℝ) ≤ T + 3 := by exact_mod_cast aux_sym_8921
  have hsum : (finrank ℚ L : ℝ) * Real.log (∑ m ∈ (mvpolyMatrixZmodDef_3 Q S b a k).support,
      |((mvpolyMatrixZmodDef_3 Q S b a k).coeff m : ℝ)|) + l / 10 * (mvpolyMatrixZmodDef_3 Q S b a k).totalDegree ≤
      l ^ 2 * T / 10 := by
    have h1 := mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg (finrank ℚ L) : (0 : ℝ) ≤ finrank ℚ L)
    have h2 := mul_le_mul_of_nonneg_left h_step_13311 (by positivity : (0 : ℝ) ≤ l / 10)
    linarith
  have hpos : 0 < ‖((γ : aux_sym_335) : ℂ)‖ := by
    rw [norm_pos_iff]
    exact_mod_cast h_step_29846
  calc Real.exp (-(l ^ 2 * T / 10)) ≤ Real.exp (Real.log ‖((γ : aux_sym_335) : ℂ)‖) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = ‖((γ : aux_sym_335) : ℂ)‖ := Real.exp_log hpos

end AuxNs3019.AuxNs6114.AuxNs3397
