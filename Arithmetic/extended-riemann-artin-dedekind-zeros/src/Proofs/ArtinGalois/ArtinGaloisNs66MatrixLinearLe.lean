module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs750
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.CoreArithmetic.FieldMatrixDetLe
public import Proofs.CoreArithmetic.FieldPrimePrime4
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs750

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p} (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S)

variable {D}

theorem matrix_linear_le_lem_882 : D.polynomialRingsDef_44.matrix_linear_le_lem_12 ≤ (D.cur.k * D.MatrixLinearNs2022.D₁ + D.cur.err) / (D.cur.k * D.MatrixLinearNs2022.MatrixLinearNs298) := by
  have hA : 0 ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := le_trans g.val_fld_5168.le D.MatrixLinearNs2022.prop_fld_398
  have h1 := S.res.matrix_det_le_lem_22 D.cur.D.matrixLinearDef_38 D.cur.k D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.matrix_linear_le_lem_882 (by positivity))

variable (D) in
theorem artin_galois_le_lem_2822 (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254) (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    norm_integral_eq_of_measurable_lem D.polynomialRingsDef_44 ^ 2 ≤ norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) ^ 2 + (norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hξ : norm_integral_eq_of_measurable_lem D.polynomialRingsDef_44 = norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q) / ((D.cur.k : ℝ) * (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ)) := by
    rw [ArtinGaloisNs750.polynomialRingsDef_44, CoreArithmeticNs2216.core_arithmetic_eq_lem_3038, CoreArithmeticNs2216.core_arithmetic_eq_lem_15766 _ _ hq]
  have h_step_hyp_26672 : norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) = norm_integral_eq_of_measurable_lem x := (S.res.convex_measure_eq_lem_1674 x).2
  rw [hξ, h_step_hyp_26672]
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have hβ : 0 < g.β := g.val_fld_5168
  have h_measurable_hyp_14 : g.β ≤ D.MatrixLinearNs2022.MatrixLinearNs298 := D.MatrixLinearNs2022.prop_fld_398
  have h_ne_zero_hyp_1368 : 0 < D.MatrixLinearNs2022.MatrixLinearNs298 := lt_of_lt_of_le hβ h_measurable_hyp_14
  have h_step_hyp_34548 : ((D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal : ℝ)) = D.MatrixLinearNs2022.MatrixLinearNs298 := Real.coe_toNNReal _ h_ne_zero_hyp_1368.le
  have hk : (1 : ℝ) ≤ D.cur.k := by
    rw [D.cur.hk]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have val_fld_2864 : 0 < sc.T := by linarith
  have h1 : norm_integral_eq_of_measurable_lem (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254) ≤ norm_integral_eq_of_measurable_lem (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) + g.β / sc.T ^ 9 := by
    unfold norm_integral_eq_of_measurable_lem
    have h2 := dist_triangle (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254) (D.MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x) 0
    linarith
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_step_hyp_34548] at h1
  push_cast at h1
  have hsq : norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q) ≤ norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254 + |(D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).integrable_integral_eq_of_tendsto_lem| := by
    unfold norm_integral_eq_of_measurable_lem
    rw [← PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.abs_le_lem_2408 (W := w.W) (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q)]
    have := dist_triangle (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q) (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254 0
    rw [dist_comm (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q) (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254] at this
    linarith
  have hF0 : 0 ≤ norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q) := dist_nonneg
  have hm := D.cur.mean q hq
  rw [h_step_hyp_34548]
  have hc0 : 0 ≤ norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254 := dist_nonneg
  have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  generalize norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q) = F at hsq hF0 ⊢
  generalize norm_integral_eq_of_measurable_lem (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).matrix_linear_eq_lem_3254 = c at hsq h1 hc0
  generalize (D.cur.D.matrixLinearDef_38.convex_measure_eq_lem_120 q).integrable_integral_eq_of_tendsto_lem = μ at hsq hm
  generalize norm_integral_eq_of_measurable_lem x = n at h1 core_arithmetic_le_lem_1142 ⊢
  generalize (D.cur.k : ℝ) = K at hk h1 hm ⊢
  generalize D.MatrixLinearNs2022.MatrixLinearNs298 = A at h_measurable_hyp_14 h_ne_zero_hyp_1368 h1 ⊢
  have hK0 : 0 < K := by linarith
  have he0 : 0 < (sc.T ^ 9)⁻¹ := by positivity
  have h_le_hyp_10574 : sc.T ^ (-8 : ℤ) = sc.T * (sc.T ^ 9)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have he1 : (sc.T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_step_hyp_34044 : g.β / sc.T ^ 9 ≤ A * (sc.T ^ 9)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h_measurable_hyp_14 he0.le
  have h_le_hyp_14682 : g.β / sc.T ^ 100 ≤ A * (sc.T ^ 9)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left hβ.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) h_step_hyp_34044
  generalize (sc.T ^ 9)⁻¹ = e at he0 h_le_hyp_10574 he1 h_step_hyp_34044 h_le_hyp_14682
  have hc1 : c ≤ K * A * (n + e) := by
    have h3 : c = K * (K⁻¹ * c) := by field_simp
    rw [h3]
    have h4 : K⁻¹ * c ≤ A * (n + e) := by nlinarith
    calc K * (K⁻¹ * c) ≤ K * (A * (n + e)) := mul_le_mul_of_nonneg_left h4 hK0.le
      _ = K * A * (n + e) := by ring
  have hμ1 : |μ| ≤ K * A * e := by
    calc |μ| ≤ K * g.β / sc.T ^ 100 := hm
      _ = K * (g.β / sc.T ^ 100) := by ring
      _ ≤ K * (A * e) := mul_le_mul_of_nonneg_left h_le_hyp_14682 hK0.le
      _ = K * A * e := by ring
  have hS : 0 < K * A := by positivity
  rw [div_pow, div_le_iff₀ (by positivity), h_le_hyp_10574]
  have hu : F ^ 2 ≤ (K * A) ^ 2 * (n + 2 * e) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hF0 (by nlinarith) 2
  have h_eq_hyp_322 : (n + 2 * e) ^ 2 ≤ n ^ 2 + (n + 1) * (sc.T * e) := by
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ n * e),
      mul_le_mul_of_nonneg_right hT he0.le]
  nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_322 (by positivity : 0 ≤ (K * A) ^ 2)]

theorem artin_galois_le_of_log_lem_2 (u : 𝓞 L) (hu : ∀ v', D.MatrixLinearNs2022.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : towerBound → 𝓞 L) (h_step_hyp_53970 : Loc V₀)
    (hpr : card_abs_prod_le_lem (fun o => V₀ o ≠ D.MatrixLinearNs2022.V none o + u * D.MatrixLinearNs2022.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc D.MatrixLinearNs2022.a (fun α => α.elim V₀ fun γ => w.artinGaloisDef_1058 1 (D.MatrixLinearNs2022.U γ)) x) :
    norm_integral_eq_of_measurable_lem D.polynomialRingsDef_44 ^ 2 ≤ norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) ^ 2 + (norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((((D.MatrixLinearNs2022.τ • u : 𝓞 L)) : L), (1 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  exact D.artin_galois_le_lem_2822 _ hq x (D.cur.prop_fld_1014 u hu hh V₀ h_step_hyp_53970 hpr x hx)

theorem artin_galois_le_lem_62 (x : w.W.M.F)
    (hx : w.ArtinGaloisNs2986 sc (D.MatrixLinearNs2022.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.MatrixLinearNs2022.τ) (some (.inr ()), D.MatrixLinearNs2022.τ)) D.MatrixLinearNs2022.V x) :
    norm_integral_eq_of_measurable_lem D.polynomialRingsDef_44 ^ 2 ≤ norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) ^ 2 + (norm_integral_eq_of_measurable_lem (S.zmodZmodDef x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((1 : L), (0 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact D.artin_galois_le_lem_2822 _ hq x (D.cur.prop_fld_2254 x hx)

end ArtinGaloisNs750

end ArtinDedekindLSeries.ArtinGaloisNs66
