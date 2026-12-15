module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs1444AbsNeZero
public import Proofs.ConvexMeasure.ConvexMeasureNs542SqrtLe14
public import Proofs.ConvexMeasure.ConvexMeasureNs1488Zmod216
public import Proofs.ConvexMeasure.ConvexMeasureNs732ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem zmod_le_lem_122 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      ∃ u₀ : (towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F,
        Eqv u₀ ∧ ∀ E, MatrixLinearNs1134 E → ConvexMeasureConeNs14 (u₀ E) ∧ ConvexMeasureConeNs2 E (u₀ E) ∧
          dist (primeZmodDef_2 h η β r k₀ w sc.n i P E) (u₀ E) ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
  obtain ⟨c₁, h₁⟩ := ConvexMeasureNs1444.card_zmod_exists_lem_16
  obtain ⟨c₂, h₂⟩ := ConvexMeasureNs542.sqrt_le_lem_14
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc h_step_hyp_52294 h_step_hyp_6722 P hP i
  obtain ⟨h7, L, B, N, ℓ, s, hn, hrp, h_le_hyp_4490, hℓ, hB, h_step_hyp_26934⟩ :=
    h₁ h_step_hyp_52294 (ConvexMeasureNs326.mono (le_max_left _ _) h_step_hyp_6722) P hP i
  have h_sum_hyp_8 := h₂ h_step_hyp_52294 (ConvexMeasureNs326.mono (le_max_right _ _) h_step_hyp_6722) P hP
  haveI : (w.core P).W'.IsDense := (w.core P).dense
  obtain ⟨u, hu⟩ := ArtinDedekindLSeries.ConvexMeasureNs1488.zmod_le_of_card_lem_4 (w.sys P h7) w.matrix_linear_mem_lem_64 hn h7 hrp L h_le_hyp_4490 ℓ hℓ hB s
  have hT := ArtinDedekindLSeries.ConvexMeasureNs1488.zmod_eq_lem_1058 (w.sys P h7) w.matrix_linear_mem_lem_64 hn h7 hrp L hB s u
  let coreArithmeticDef_1016 : (Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
    Equiv.arrowCongr (Equiv.punitProd (Fin (convexMeasureDef_68 β r + 1))) (Equiv.refl _)
  set t : ℝ≥0 := (((3 : ℕ) : ℝ≥0) * convexMeasureDef_648 h β r)⁻¹ with ht
  refine ⟨fun E => t • ArtinDedekindLSeries.ConvexMeasureNs1488.zmodDef_216 (w.sys P h7) L B (fun o l => E o ((), l)) s u, ?_, fun E hE => ?_⟩
  · intro g E hE
    have h1 := Eqv.comp hT.2 (MatrixLinearNs370.convex_measure_eq_lem_4216 coreArithmeticDef_1016) g E hE
    rw [smul_comm]
    exact congrArg (t • ·) h1
  · have h_exp_le_hyp_114 : MatrixLinearNs1134 fun o l => E o ((), l) := MatrixLinearNs1134.comp hE (MatrixLinearNs370.convex_measure_eq_lem_4216 coreArithmeticDef_1016)
    obtain ⟨hIn, h_step_hyp_43650⟩ := hT.1 _ h_exp_le_hyp_114
    have hF : ConvexMeasureConeNs2 E (ArtinDedekindLSeries.ConvexMeasureNs1488.zmodDef_216 (w.sys P h7) L B (fun o l => E o ((), l)) s u) :=
      ConvexMeasureConeNs2.mono h_step_hyp_43650 fun ω ω' hω => by simp only [hω]
    refine ⟨hIn.smul t, fun g hg => ?_, ?_⟩
    · rw [smul_comm, hF g hg]
    · rw [h_step_hyp_26934 E hE, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      have hd : dist (ArtinDedekindLSeries.ConvexMeasureNs1488.zmodDef_202 (w.sys P h7) L (convexMeasureDef_68 β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s)
          (ArtinDedekindLSeries.ConvexMeasureNs1488.zmodDef_216 (w.sys P h7) L B (fun o l => E o ((), l)) s u) ≤
            Real.sqrt (ArtinDedekindLSeries.ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) := by
        have h2 := hu _ h_exp_le_hyp_114
        rw [ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662, convex_measure_eq_lem_2852] at h2
        exact Real.le_sqrt_of_sq_le h2
      calc (t : ℝ) * dist _ _ ≤ t * Real.sqrt (ArtinDedekindLSeries.ConvexMeasureNs1488.core_arithmetic_le_lem_5138 (P : ℕ) (convexMeasureDef_68 β r) sc.n) :=
            mul_le_mul_of_nonneg_left hd t.coe_nonneg
        _ ≤ ConvexMeasureNs1482.tendstoDef sc 1 := h_sum_hyp_8

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
