module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs548
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_prop_of_inj_lem_2 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (val_fld_3224 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : CoreArithmeticNs226 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (matrix_linear_eq_lem_3834 : ℝ) (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834)
      (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω),
      ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W →
    w.ArtinGaloisNs846 sc.ω ∧ w.artinGaloisDef_1328 ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α => W α o) ∧ MatrixLinearNs1134 (fun o α => W α o) ∧
      Real.log (Fintype.card (κ → convexMeasureDef_696 w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g val_fld_3224 σ p κ _ _ K ν _ _ AlgebraicNumbers _ a matrix_linear_eq_lem_3834 Λ X pos ω _ W hG => ?_⟩
  obtain ⟨⟨_, h_eq_hyp_6304⟩, h_mem_hyp_660⟩ := K.exp_eventually_lem_18
  obtain ⟨_, h_step_hyp_55688, h_le_hyp_13716⟩ := h_mem_hyp_660
  obtain ⟨_, _, h_step_hyp_55652, h_le_hyp_10894, -⟩ := h_eq_hyp_6304
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_8404 : (100 : ℝ) ≤ val_fld_3224 := K.prop_fld_1224
  refine ⟨h_step_hyp_55688.artin_galois_le_lem_506, ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total w.artinGaloisDef_1328 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num)).trans h_le_hyp_13716
  · have hβ : (100 : ℝ) ≤ g.β :=
      hT.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.T) (by omega)).trans h_step_hyp_55652)
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    exact h1.trans_le ((le_self_pow₀ h1.le (by omega)).trans h_le_hyp_10894)
  · exact Loc.comp hG.val_fld_4476.1 Prod.snd
  · exact MatrixLinearNs1134.snd (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.val_fld_4476
  · have h_step_hyp_47444 : val_fld_3224 ^ 2 ≤ sc.G := by
      have h2 : val_fld_3224 ^ 2 ≤ val_fld_3224 ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := sc.polynomial_rings_le_lem_1844
      rw [K.T_eq] at h3
      linarith
    have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ sc.G := (sq_nonneg val_fld_3224).trans h_step_hyp_47444
    have hcard : (Fintype.card (κ → convexMeasureDef_696 w.D ω) : ℝ) =
        ((ω : ℝ) ^ Fintype.card w.D) ^ Fintype.card κ := by
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hcard, Real.log_pow, Real.log_pow]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α⟩⟩
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact h_ne_zero_hyp_1506
    · have h_eq_hyp_6882 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have h_log_le_hyp_26 : 0 ≤ Real.log ω :=  Real.log_nonneg h_eq_hyp_6882
      obtain ⟨h_ne_zero_hyp_604, -, h_log_le_hyp_894⟩ := hG.prop_fld_76.2 (pos α)
      have h_step_hyp_57970 := hG.side α
      have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
      have hτ1 : sc.τ ≤ 1 := by
        have he1 : sc.e / sc.T ≤ 1 :=   by
          have h4 : 1 / sc.T ≤ 1 :=     by rw [div_le_one val_fld_2864]; linarith
          rw [div_le_one val_fld_2864]
          have := sc.tot_deg_le_lem_36
          have h5 : 1 / sc.T ≤ sc.T     := h4.trans (by linarith)
          linarith
        calc sc.τ ≤ (sc.e / sc.T) ^     4 := sc.prop_fld_2020
          _ ≤ 1 := pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) he1
      have h_lt_hyp_742 : (0 : ℝ) < AlgebraicNumbers (pos α) := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_hyp_604
      have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdl : (Fintype.card w.D :    ℝ) * Real.log ω ≤ val_fld_3224 := by
        rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
        · rw [hd, Nat.cast_zero, zero_mul]
          linarith
        · have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
          have h_le_hyp_13434 : (ω : ℝ) ≤ AlgebraicNumbers (pos α) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hτ1) h_lt_hyp_742.le,
              mul_nonneg (sub_nonneg.2  core_arithmetic_eq_lem_3242) (by linarith : (0 : ℝ) ≤ ω)]
          calc (Fintype.card w.D : ℝ)   * Real.log ω
              ≤ Fintype.card w.D * Real.log (AlgebraicNumbers (pos α)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_le_hyp_13434) core_arithmetic_exists_lem_828
            _ ≤ val_fld_3224 := h_log_le_hyp_894
      calc (Fintype.card κ : ℝ) * ((Fintype.card w.D : ℝ) * Real.log ω) ≤ val_fld_3224 * val_fld_3224 :=
            mul_le_mul K.card hdl (mul_nonneg core_arithmetic_exists_lem_828 h_log_le_hyp_26) (by linarith)
        _ = val_fld_3224 ^ 2 := by ring
        _ ≤ sc.G := h_step_hyp_47444

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760.ArtinGaloisNs548
