module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPred10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {convexMeasureDef_462 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → WittSubspaceNs8 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc convexMeasureDef_462 (q α) (S α).convex_measure_eq_lem_2594}
  {p : CoreArithmeticNs226 L} {s : σ → ℝ} {cS : ℕ}

theorem sum_prop_of_log_card_lem_2 (ST : ArtinGaloisNs2076 w sc g convexMeasureDef_462 S hi q J p s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (ST.D α * ST.h ^ 2)) (hY' : ∀ α, MatrixLinearNs1134 (Y' α))
    (W : towerBound → ∀ α, convexMeasureDef_696 w.D (ST.h * ST.D α)) (B : WittSubspaceNs122) (hB : B.Is W) :
    -(∑ α, s α * IsPrimeSumIntegralNeZeroPred sc.n (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.val_fld_3164.e * sc.T ^ 2)) ≤
      tensorLiouvilleDef_126 (w.IsZmodZmodEqPred12 ST.CoreArithmeticNs684 (fun α => (s α).toNNReal) Y') (B.mvpoly_poly_eq_lem_14 w.W) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.val_fld_5168.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hc : w.artinGaloisDef_1328 ≤ ST.val_fld_3164.T := by
    have h_step_hyp_48100 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T ^ 3 := ST.val_fld_5470.2.2.2.2 ▸ ST.prop_fld_1942.2.2.2
    rw [ST.val_fld_3396.2.2.2.2]
    by_contra hlt
    push_neg at hlt
    have h_step_hyp_50432 : (0 : ℝ) ≤ 2 * sc.T := by linarith
    have hlt' : (2 * sc.T) ^ 10 < w.artinGaloisDef_1328 ^ 10 := pow_lt_pow_left₀ hlt h_step_hyp_50432 (by norm_num)
    have h1 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : sc.T ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    linarith
  have hk : Setoid.ker W = B.polynomialRingsDef_42 := hB
  have htop : B.top w.W = IsMvpolyPolyIdealEqZeroPred12 w.W W := by
    rw [WittSubspaceNs122.top, IsMvpolyPolyIdealEqZeroPred12, hk]
  have val_fld_5822 : (1 : ℝ) ≤ sc.T ^ 3 * sc.T ^ 41 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hfac : ∀ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * (sc.T ^ 3 * sc.T ^ 41) := by gcongr
        _ = sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.prop_fld_600 α
    have diff_on_diff_exists_lem_8 := Real.log_le_log hpos hle
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hd).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, convexMeasureDef_696 w.D (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_prod, Nat.cast_pow, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log (((ST.h : ℝ) * ST.D α) ^ Fintype.card w.D)
            = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Real.log_pow]
        _ ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α)))
  have h_ne_hyp_104 : norm_integral_eq_of_measurable_lem (B.top w.W) ^ 2 ≤ ST.val_fld_3164.T ^ 2 := by
    rw [htop, convex_measure_eq_lem_5852 hB.core_arithmetic_eq_lem_236, ST.val_fld_3396.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, convexMeasureDef_696 w.D (ST.h * ST.D α))) := log_card_sum_le_lem_20 hB.core_arithmetic_eq_lem_236
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.card_sum_le_lem_88 ST.CoreArithmeticNs684 hc hs' Y' hY' B h_ne_hyp_104
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * IsPrimeSumIntegralNeZeroPred ST.val_fld_3164.n
        (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) =
      ∑ α, s α * IsPrimeSumIntegralNeZeroPred sc.n (sumDef_524 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.val_fld_3396.2.1]
  have matrix_linear_eq_lem_662 : (Fintype.card σ : ℝ) * s₀ * (100 * ST.val_fld_3164.e * ST.val_fld_3164.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.val_fld_3164.e * sc.T ^ 2) := by
    rw [ST.val_fld_3396.2.2.2.2]; ring
  rw [hsum, matrix_linear_eq_lem_662] at key
  linarith

end AnalyticZeroFree.Field.Quantitative
