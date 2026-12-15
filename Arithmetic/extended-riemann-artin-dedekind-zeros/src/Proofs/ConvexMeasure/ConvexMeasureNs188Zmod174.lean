module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ConvexMeasureSitesPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs144Zmod158
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs144Zmod150

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def zmodDef_174 (U : Set ℝ) (a : AbsAbsStruct r) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → Node2) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then IsAbsZmodPropPred8 S n (convexMeasureDef_56 r n (artinGaloisDef_1432 U)) Z (ℓ v) else IsAbsZmodPropPred8 S n a Z (ℓ v)

open Classical in
theorem convex_measure_prop_of_zmod_lem_46 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0} (h_step_hyp_13304 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a)
    (haI : IsConvexMeasureLePred148 p a) (h_le_hyp_8424 : IsPrimeLePred16 p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) (s : OnePoint (ZMod p)) :
    zmodDef_6 p (insert v₁ (insert v₂ K)) (zmodDef_174 S U a Z v₁ v₂ ℓ) s =
      (K.card : ℝ≥0) • IsAbsZmodPropPred8 S n a Z (ℓ s) ⊞₂ zmodZmodDef_46 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z 0 := by
  set A := IsAbsZmodPropPred8 S n a Z (ℓ s) with hA
  set V := zmodZmodDef_46 S n (artinGaloisDef_1596 r n (artinGaloisDef_1432 U)) Z 0 with hV
  set κ : ℝ≥0 := (K.card : ℝ≥0) with hκ
  have h_finrank_le_hyp_86 : (κ : ℝ) = K.card := by simp [hκ]
  have h_step_hyp_16176 : ∀ u : Node2, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n a Z u) = norm_integral_eq_of_measurable_lem A := by
    intro u
    have h1 := convex_measure_eq_lem_1360 S ha ha IsConvexMeasureExistsPred82 u
    have h2 := convex_measure_eq_lem_1360 S ha ha IsConvexMeasureExistsPred82 (ℓ s)
    rw [convex_measure_eq_zero_lem_266] at h1 h2
    exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).mp (h1.trans h2.symm)
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hd : dist (zmodDef_6 p (insert v₁ (insert v₂ K)) (zmodDef_174 S U a Z v₁ v₂ ℓ) s) V ≤ (κ : ℝ) * norm_integral_eq_of_measurable_lem A := by
    have hP := ConvexMeasureNs144.convex_measure_eq_of_zmod_lem_266 S hW hn IsConvexMeasureExistsPred82 hUo hUI h_step_hyp_13304 h₁₂ h₁ h₂ ℓ hℓ s
    rw [← hV] at hP
    rw [← hP]
    refine (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs.sum_le_lem_1458 _ _).trans ?_
    rw [Finset.sum_insert hm₁, Finset.sum_insert h₂]
    have e1 : dist (zmodDef_174 S U a Z v₁ v₂ ℓ v₁) (ConvexMeasureNs144.zmodDef_158 S U Z v₁ v₂ ℓ v₁) = 0 := by
      simp [zmodDef_174, ConvexMeasureNs144.zmodDef_158]
    have e2 : dist (zmodDef_174 S U a Z v₁ v₂ ℓ v₂) (ConvexMeasureNs144.zmodDef_158 S U Z v₁ v₂ ℓ v₂) = 0 := by
      simp [zmodDef_174, ConvexMeasureNs144.zmodDef_158]
    have matrix_linear_eq_lem_9940 : ∑ v ∈ K, dist (zmodDef_174 S U a Z v₁ v₂ ℓ v) (ConvexMeasureNs144.zmodDef_158 S U Z v₁ v₂ ℓ v) =
        ∑ _v ∈ K, norm_integral_eq_of_measurable_lem A := by
      refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
      have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ core_arithmetic_eq_lem_15176)
      have matrix_linear_eq_lem_4296 : v ≠ v₂ := fun e => h₂ (e ▸ core_arithmetic_eq_lem_15176)
      simp only [zmodDef_174, ConvexMeasureNs144.zmodDef_158, hv1, matrix_linear_eq_lem_4296, or_self, if_false]
      exact h_step_hyp_16176 (ℓ v)
    rw [e1, e2, matrix_linear_eq_lem_9940, Finset.sum_const, nsmul_eq_mul, h_finrank_le_hyp_86]
    simp
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (K.card : ℝ) * norm_integral_eq_of_measurable_lem A ^ 2 + tensorLiouvilleDef_126 V A ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (insert v₁ (insert v₂ K)) (zmodDef_174 S U a Z v₁ v₂ ℓ) s) A :=
    ConvexMeasureNs144.convex_measure_prop_of_zmod_lem_216 S hW hn IsConvexMeasureExistsPred82 hUo hUI h_step_hyp_13304 ha haI h_le_hyp_8424 haU h₁₂ h₁ h₂ ℓ hℓ s
  set h := zmodDef_6 p (insert v₁ (insert v₂ K)) (zmodDef_174 S U a Z v₁ v₂ ℓ) s with hh
  have h_eq_hyp_7806 : (κ : ℝ) * tensorLiouvilleDef_126 h A + tensorLiouvilleDef_126 h V ≤ tensorLiouvilleDef_126 h (κ • A ⊞₂ V) := by
    have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 h (κ • A) V
    have e : tensorLiouvilleDef_126 h (κ • A) = κ * tensorLiouvilleDef_126 h A := by
      have h2 := CoreArithmeticNs3666.convex_measure_le_lem_1476 1 κ h A
      rwa [one_smul, NNReal.coe_one, one_mul] at h2
    linarith
  have h_step_hyp_1986 : tensorLiouvilleDef_126 (κ • A) V = κ * tensorLiouvilleDef_126 A V := by
    have h2 := CoreArithmeticNs3666.convex_measure_le_lem_1476 κ 1 A V
    rwa [one_smul, NNReal.coe_one, mul_one] at h2
  have h_le_hyp_13246 : dist h V ^ 2 ≤ ((κ : ℝ) * norm_integral_eq_of_measurable_lem A) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [CoreArithmeticNs3666.abs_le_lem_16] at h_le_hyp_13246
  have hc := CoreArithmeticNs3666.convex_measure_eq_lem_500 V A
  have h_le_hyp_5262 : (0 : ℝ) ≤ κ := κ.2
  have hmul := mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 h_le_hyp_5262
  have hsq : dist h (κ • A ⊞₂ V) ^ 2 ≤ 0 := by
    rw [CoreArithmeticNs3666.abs_le_lem_16, CoreArithmeticNs3666.convex_measure_le_lem_3988, CoreArithmeticNs3666.convex_measure_eq_lem_6884, h_step_hyp_1986]
    rw [h_finrank_le_hyp_86] at h_eq_hyp_7806 h_le_hyp_13246 hmul ⊢
    nlinarith
  have hle : dist h (κ • A ⊞₂ V) ≤ 0 := by nlinarith [dist_nonneg (x := h) (y := κ • A ⊞₂ V)]
  exact dist_le_zero.mp hle

end ArtinDedekindLSeries.ConvexMeasureNs188
