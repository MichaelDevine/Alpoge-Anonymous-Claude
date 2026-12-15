module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart6
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618ZmodNe82
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegralEq52
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogPrimeCoprime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1232
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart23
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618ArtinGaloisCard
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe640
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe460
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe110
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLePart2
public import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

set_option maxHeartbeats 800000 in
theorem measurable_log_prime_ne_zero_lem_2 : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : towerBound → ZMod q₀) (Y : towerBound → ZMod q') (y : w.A.M.F)
    (f₀ : Nat.Primes → ℝ),
    ConvexMeasureNs2052 ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) → IsRat w.d y R₀ B → R₀ ≤ 100 * L ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : towerBound → ZMod ((P : ℕ) ^ 1), ConvexMeasureNs634 (tau_2 S) E (core_arithmetic_iff_lem_206 X) →
      dist (w.A.primeDef_126 P y) (w.zmod_eq_of_measurable_lem_2 P (fun μ => f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : towerBound → ZMod ((P : ℕ) ^ 1), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₀) ∧
      ∀ v : ℕ, v < k → ConvexMeasureNs634 (tau_2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun o => -(v : ℤ) * core_arithmetic_iff_lem_206 Y o))) →
    ∃ (u : w.A.M.F) (g : Nat.Primes → ℝ),
      IsRat w.d u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.ConvexMeasureNs2124 (S ^ 9)⁻¹ fun P => ∀ E E₀ : towerBound → ZMod ((P : ℕ) ^ 1), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₀) →
        (∀ v : ℕ, v < k → ConvexMeasureNs634 (tau_2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun o => -(v : ℤ) * core_arithmetic_iff_lem_206 Y o))) →
        dist (w.A.primeDef_126 P u) (w.zmod_eq_of_measurable_lem_2 P (fun μ => convex_measure_eq_lem_5644 k f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E) ⊞₂
          w.zmod_eq_of_measurable_lem_2 P (fun μ => (f μ - convex_measure_eq_lem_5644 k f μ) / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨40, ?_⟩
  intro w ω S G L l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hL2 hLc h_log_hyp_372 h_log_le_hyp_12 h_log_le_hyp_1126 polynomial_rings_mem_of_mvpoly_poly_lem_170 hfm hfl hfμ matrix_eq_lem_1888 hPl prop_fld_1940
    h_lt_hyp_880 h_step_hyp_9322 h_log_hyp_64 hB he hXY hy hR₀ hf₀ h_step_hyp_36178 h_step_hyp_33938 h_step_hyp_18170
  have hS : 100 ≤ S := hreg.1
  have h_step_hyp_57512 : S ^ 50 ≤ G := hreg.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hreg.2.2.2
  have coeff_ne_zero_of_val_lem : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := coeff_ne_zero_of_val_lem
  have val_fld_1682 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_log_le_hyp_1126
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have h_log_le_hyp_950 : Real.log l ≤ L := by
    have h1 := hPl P₀ hP₀
    have h2 := h_log_le_hyp_12 P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log h_ne_zero_hyp_608 h3
    linarith
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_le_hyp_14672 : (3 : ℝ) ≤ k := by exact_mod_cast prop_fld_1940
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_step_hyp_9322
  obtain ⟨z, N, h_step_hyp_51068, hzint, hN, h_step_hyp_19340, h_step_hyp_12788, h_diff_hyp_86⟩ := abs_exists_lem_426 w.witt_subspace_eq_of_mvpoly_poly_lem_350 hy val_fld_1682
  set R : ℕ := N + 1 with h_eq_hyp_7114
  have h_mem_hyp_2100 : ConvexMeasureNs2026.ConvexMeasureNs836 z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [h_eq_hyp_7114]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [h_eq_hyp_7114]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [h_eq_hyp_7114]
  have h_step_hyp_35234 : (R : ℝ) ≤ 100 * l * L ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [h_eq_hyp_7114]
    nlinarith
  choose g h_le_hyp_11190 h_step_hyp_6388 using fun v : Fin k => core_arithmetic_eq_of_zmod_lem_224 hXY ((v : ℕ) : ℤ)
  have hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (g v • z) := fun v => by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact h_step_hyp_51068.matrix_linear_eq_lem_120 _
  have hint : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (g v • z) R := fun v => by
    rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact PlacedTensorLiouville.Heights.CoreArithmeticNs1618.convex_measure_le_lem_210 h_mem_hyp_2100 _
  set E := ConvexMeasureNs64.convexMeasureDef_222 (fun v => g v • z) R hfin hint with h_step_hyp_46612
  have h_eq_hyp_752 : ∀ v, E.z v = g v • z := fun v => rfl
  have h_le_hyp_1616 : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  have h_le_hyp_1800 : ∀ v, E.R v = R := fun v => rfl
  have hH : E.H = k := rfl
  have h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) = k * R := by
    simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, h_le_hyp_1800]
  have hDz : ∀ v, w.d.D (E.z v) = w.d.D z := fun v => by
    rw [h_eq_hyp_752, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs62.convex_measure_eq_lem_2552 _ _ h_step_hyp_51068]
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B) + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with h_step_hyp_8892
  have hnb : ∀ p : ℤ × ℤ, ht p ≤ Real.log Q + Real.log k → w.d.logSumDef_4 2000 E p ≤ M₀ := by
    intro p hp
    unfold ConvexMeasureNs62.logSumDef_4
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, h_eq_hyp_1778, hH]
    have h1 : (k : ℝ) * w.d.D z ≤ k * (l * B) := mul_le_mul_of_nonneg_left h_step_hyp_12788 (by positivity)
    have h3 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2000 * ((k : ℝ) * R + 1) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h4
    have := mul_le_mul_of_nonneg_left (show Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ht p ≤
      Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k by linarith) h3
    linarith
  have h_log_le_hyp_1096 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_76 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have h_step_hyp_32346 : ht ((Q : ℤ), 1) ≤ Real.log Q + Real.log k := by
    have : ht ((Q : ℤ), 1) = Real.log Q := by
      simp [ht, Int.natAbs_natCast, max_eq_left h_step_hyp_9322]
    linarith
  have h_step_hyp_62666 : ∀ v : Fin k, ht (-((v : ℕ) : ℤ), 1) ≤ Real.log Q + Real.log k := by
    intro v
    have h1 : ht (-((v : ℕ) : ℤ), 1) = Real.log (max (v : ℕ) 1 : ℕ) := by simp [ht]
    have h2 : ((max (v : ℕ) 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast max_le v.2.le schemes_curves_mem_lem_272
    have h3 : (0 : ℝ) < (max (v : ℕ) 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log h3 h2
    linarith
  have h_step_hyp_58940 := artin_galois_prop_of_card_lem_62 w ω E Q (hnb _ h_step_hyp_32346) fun v => hnb _ (h_step_hyp_62666 v)
  have h_step_hyp_34028 : ((k : ℝ) + 1) * (4 * ((E.PolynomialRingsNs1248 : ℝ) + 1) * M₀ / ω.Λ) ≤ (S ^ 9)⁻¹ := by
    rw [h_eq_hyp_1778]
    exact log_le_lem_640 hS h_step_hyp_57512 hΛ hLc hL2 (by linarith) h_lt_hyp_880 hR1 h_step_hyp_35234 val_fld_1682 polynomial_rings_mem_of_mvpoly_poly_lem_170 hB hQR h_log_hyp_64
  have h_lt_hyp_38 : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) h_step_hyp_36178
  obtain ⟨P₁, hP₁, h_eq_hyp_470, h_step_hyp_7558⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.sum_exists_lem_116 ω h_step_hyp_58940 (by linarith) f₀ hf₀ h_step_hyp_36178
  have h_le_hyp_2574 : f₀ P₁ ≤ 2 * e := by
    refine le_trans h_step_hyp_7558 ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (convex_measure_iff_lem_102.1 hXY).1.1
  have hY : Loc Y := (convex_measure_iff_lem_102.1 hXY).2.1.1
  have h_step_hyp_29076 : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => log_le_lem_110 hS hL2 hLc h_log_le_hyp_1126 (hPl P hP) (h_log_le_hyp_12 P hP) h_le_hyp_14672 h_lt_hyp_880
  have hprime : ∀ P ∈ ω.S, (∀ E' : ConvexMeasureNs2026.Data2 (w.A.res P).M k, E.ArtinGaloisNs1788 P E' →
        dist (w.A.primeDef_126 P ((E.h w.A.mass).convex_measure_eq_lem_120 (primeDef ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((Q : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.primeDef_126 P ((E.h w.A.mass).convex_measure_eq_lem_120 (primeDef (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).convex_measure_eq_lem_120 (((-((v : ℕ) : ℤ) : ℤ) : PrimeZmodPrimeStruct P), ((1 : ℤ) : PrimeZmodPrimeStruct P))) ≤ 1) →
      ∀ {E₁ E₂ : towerBound → ZMod ((P : ℕ) ^ 1)}, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) →
      (∀ v : ℕ, v < k → ConvexMeasureNs634 (tau_2 S) (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
        (core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 X fun o => -(v : ℤ) * core_arithmetic_iff_lem_206 Y o))) →
      dist (w.A.primeDef_126 P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.convex_measure_eq_lem_120 (primeDef ((Q : ℤ), 1))).matrix_linear_eq_lem_3254))
          (w.zmod_eq_of_measurable_lem_2 P (fun μ => convex_measure_eq_lem_5644 k f μ / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₁) ⊞₂
            w.zmod_eq_of_measurable_lem_2 P (fun μ => (f μ - convex_measure_eq_lem_5644 k f μ) / l.toNNReal) (zmodZmodDef_58 (P : ℕ) 0 ∘ E₂)) ≤ f₀ P + 4 / l ∧
        ∑ v, tensorLiouvilleDef_126 (E.z v) (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef (-((v : ℕ) : ℤ), 1))) - norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 (primeDef ((Q : ℤ), 1))) ^ 2 ≤
          k * (2 * (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
            20 * (k : ℝ) ^ 2 * (l * f₀ P + 4) * (l + l * f₀ P + 4) := by
    intro P hP h_tot_deg_le_hyp_60 E₁ E₂ hE h_eq_hyp_4374
    have log_height_finrank_log_le_lem_8 := h_step_hyp_29076 P hP
    exact convex_measure_prop_of_measurable_log_lem_4 w prop_fld_1940 (by exact_mod_cast log_height_finrank_log_le_lem_8.1) hfm val_fld_1682 hfl hfμ matrix_eq_lem_1888 log_height_finrank_log_le_lem_8.2.1 log_height_finrank_log_le_lem_8.2.2.1 hX hY (hf₀ P)
      (h_step_hyp_33938 P hP) h_diff_hyp_86 g h_le_hyp_11190 E h_eq_hyp_752 h_le_hyp_1616 h_le_hyp_1800 h_step_hyp_9322 h_tot_deg_le_hyp_60 hE h_eq_hyp_4374
  set F := E.convex_measure_eq_lem_120 (primeDef ((Q : ℤ), 1)) with h_step_hyp_33128
  have hoff := ConvexMeasureNs64.convex_measure_prop_lem_1652 E h_le_hyp_1616 h_step_hyp_9322
  have h_step_hyp_35148 : w.A.ConvexMeasureReductionNs2 F := MatrixLinearNs110.witt_subspace_eq_lem_3204 E.toData2 E.fin _
  have h_step_hyp_46990 : ConvexMeasureExactNs F E.PolynomialRingsNs1248 := Lift.matrix_linear_le_lem_470 (WittSubspaceNs838.convex_measure_eq_lem_882 E hoff)
  have h_norm_sum_le_hyp_2 : ∀ v, (E.z v).integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem := fun v => by
    rw [h_eq_hyp_752, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_6816]
  have h_eq_hyp_1120 : |F.integrable_integral_eq_of_tendsto_lem| ≤ 2 * k := by
    rw [h_step_hyp_33128, WittSubspaceNs838.sum_eq_lem_2154 E hoff, Finset.sum_congr rfl (fun v _ => h_norm_sum_le_hyp_2 v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h_step_hyp_19340 (Nat.cast_nonneg _)
  have log_height_finrank_le_lem_62 := IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 (IsRat.matrix_linear_eq_lem_3254 w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_step_hyp_35148 h_step_hyp_46990) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← FilteredRingGrading.abs_eq_lem_792] at log_height_finrank_le_lem_62
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ h_ne_zero_hyp_608.le, one_div]
  rw [hc] at log_height_finrank_le_lem_62
  have artin_galois_exists_lem_838 : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, h_step_hyp_44968, h_step_hyp_28978⟩ := h_step_hyp_18170 P₁ hP₁
  have hp₁ := (hprime P₁ hP₁ h_eq_hyp_470 h_step_hyp_44968 h_step_hyp_28978).2
  have h_step_hyp_49114 := log_sum_le_lem_66 w.witt_subspace_eq_of_mvpoly_poly_lem_350 E schemes_curves_mem_lem_272 (by omega : 1 ≤ R) h_step_hyp_9322 h_le_hyp_1800 hH h_le_hyp_1616
  have h_sum_hyp_326 : ∑ v, w.d.D (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_step_hyp_12788 (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have h_sum_hyp_8 := log_le_lem_460 hS hL2 hLc h_log_le_hyp_1126 h_log_le_hyp_950 (hf₀ P₁) ha h_log_le_hyp_76 h_log_hyp_64 h_le_hyp_14672 h_lt_hyp_880 hR1 h_step_hyp_35234
  rw [div_le_iff₀ artin_galois_exists_lem_838] at h_sum_hyp_8
  have hsz₁ := h_step_hyp_29076 P₁ hP₁
  refine ⟨_, f₀, log_height_finrank_le_lem_62.mono ?_ ?_, hf₀, ?_, ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_step_hyp_58940 h_step_hyp_34028 fun P hP h_tot_deg_le_hyp_60 E₁ E₂ hE h_eq_hyp_4374 => ?_⟩
  · rw [h_eq_hyp_1778, div_mul_eq_mul_div, one_mul, div_le_iff₀ artin_galois_exists_lem_838]
    have h1 : (k : ℝ) * R + |F.integrable_integral_eq_of_tendsto_lem| ≤ k * (100 * l * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_35234 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * L ^ 2 + 6) ≤ k * l * (100 * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left val_fld_1682 (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * L ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 artin_galois_exists_lem_838.le
    linarith
  · generalize hI1 : (∫ μ, (convex_measure_eq_lem_5644 k f μ : ℝ)) = IsCoreArithmeticLePred400 at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = polynomialRingsDef_1182 at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ artin_galois_exists_lem_838]
    have hm := mul_le_mul_of_nonneg_left hp₁ h_log_le_hyp_76
    have hmid : Real.log Q * (2 * IsCoreArithmeticLePred400 / l - polynomialRingsDef_1182 / l) * (k * l) = Real.log Q * (k * (2 * IsCoreArithmeticLePred400 - polynomialRingsDef_1182)) := by
      field_simp
    have matrix_linear_eq_lem_5150 : (B + Real.log Q * (2 * IsCoreArithmeticLePred400 / l - polynomialRingsDef_1182 / l) + l * L ^ 40) * (k * l) =
        B * (k * l) + Real.log Q * (2 * IsCoreArithmeticLePred400 / l - polynomialRingsDef_1182 / l) * (k * l) + l * L ^ 40 * (k * l) := by ring
    rw [matrix_linear_eq_lem_5150, hmid]
    try rw [← h_step_hyp_33128] at h_step_hyp_49114
    try rw [← h_step_hyp_33128] at hm
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have := (hprime P hP h_tot_deg_le_hyp_60 hE h_eq_hyp_4374).1
    linarith [(h_step_hyp_29076 P hP).2.2.2.1]

end AnalyticZeroFree
