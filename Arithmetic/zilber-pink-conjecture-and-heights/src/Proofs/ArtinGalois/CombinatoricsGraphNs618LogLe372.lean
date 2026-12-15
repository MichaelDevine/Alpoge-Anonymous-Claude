module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct284
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealNormIdeal
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2998

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem log_le_lem_372 (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) :
    sc.T ^ c ≤ (K.Γ : ℝ) ∧ 1 ≤ artinGaloisDef_1616 p ∧ artinGaloisDef_1616 p ≤ val_fld_3224 ∧ 2 * artinGaloisDef_1616 p ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p := by
  have h_card_lt_hyp := K.exp_eventually_lem_18
  have h_mem_hyp_1064 : sc.T ^ c ≤ g.β := h_card_lt_hyp.1.2.2.2.1
  have h_le_hyp_8404 : (1 : ℝ) ≤ val_fld_3224 := by linarith [K.prop_fld_1224]
  have hT : (1 : ℝ) ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ h_le_hyp_8404
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ hT).trans h_mem_hyp_1064
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * val_fld_3224 := one_le_mul_of_one_le_of_one_le hβ h_le_hyp_8404
  have h1 : g.β ≤ g.β * val_fld_3224 := le_mul_of_one_le_right (by linarith) h_le_hyp_8404
  have h2 : g.β * val_fld_3224 ≤ (g.β * val_fld_3224) ^ 3 := le_self_pow₀ h_mem_hyp_3552 (by norm_num)
  have hP2 : (2 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  have hP1 : (1 : ℝ) ≤ (artinGaloisDef_310 p : ℝ) := by linarith
  obtain ⟨-, hf1, hfd⟩ := ideal_norm_ideal_finrank_le_lem_8 p
  have h_le_hyp_1408 : 1 ≤ artinGaloisDef_1386 p := hf1
  have h_deriv_mem_hyp : artinGaloisDef_1386 p ≤ Fintype.card w.D := by rw [CombinatoricsGraphNs232.finrank_card_le_lem_2]; exact hfd
  have hQf : artinGaloisDef_1616 p ≤ (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p := pow_le_pow_right₀ hP1 (Nat.sub_le _ _)
  have h_nat_deg_hyp_6 : (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p ≤ (artinGaloisDef_310 p : ℝ) ^ Fintype.card w.D := pow_le_pow_right₀ hP1 h_deriv_mem_hyp
  refine ⟨h_mem_hyp_1064.trans (h1.trans (h2.trans K.val_fld_6442)), one_le_pow₀ hP1, hQf.trans (h_nat_deg_hyp_6.trans K.abs_eq_zero_lem_264), ?_⟩
  have hsplit : (artinGaloisDef_310 p : ℝ) ^ artinGaloisDef_1386 p = artinGaloisDef_1616 p * (artinGaloisDef_310 p : ℝ) := by
    unfold artinGaloisDef_1616
    rw [← pow_succ, Nat.sub_add_cancel h_le_hyp_1408]
  rw [hsplit, mul_comm]
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ artinGaloisDef_1616 p := by linarith [one_le_pow₀ (n := artinGaloisDef_1386 p - 1) hP1, show artinGaloisDef_1616 p = (artinGaloisDef_310 p : ℝ) ^ (artinGaloisDef_1386 p - 1) from rfl]
  exact mul_le_mul_of_nonneg_left hP2 h_ne_zero_hyp_604

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2998
