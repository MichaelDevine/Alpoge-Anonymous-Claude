module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
import Proofs.ConvexMeasure.FilterMono
import Proofs.ConvexMeasure.ConvexMeasureNs1818ConvexMeasure522
import Proofs.ConvexMeasure.ConvexMeasureNs1624LogAbsLe
import Proofs.ConvexMeasure.ConvexMeasureNs530ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs2158CoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs1406CoreArithmeticInj
import Proofs.ConvexMeasure.ConvexMeasureNs694LogCardLe
import Proofs.ConvexMeasure.ConvexMeasureNs1012SumExists120
import Proofs.ConvexMeasure.ConvexMeasureNs696LogAbsLe
import Proofs.ConvexMeasure.ConvexMeasureNs296AbelianHeightsLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1374

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem matrix_linear_eq_zero_lem_1342 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → (MatrixLinearNs1586 κ m → ZMod N₁)), MatrixLinearNs1134 (fun o => (X₀ o, D o)) →
    ∀ u : w.A.M.F, u.integrable_integral_eq_of_tendsto_lem = 0 → ConvexMeasureConeNs2 X₀ u →
      tensorLiouvilleDef_126 ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => zmodDef_64 (X₀ o) (D o)) u ≤
        ConvexMeasureNs1482.tendstoDef sc 4 * norm_integral_eq_of_measurable_lem u := by
  obtain ⟨LinearRecurrenceNs138, cs, hS2⟩ := ConvexMeasureNs1818.log_abs_le_of_inj_lem_20 hH
  obtain ⟨MatrixLinearNs730, cf, val_fld_2760⟩ := ConvexMeasureNs1624.log_abs_le_of_inj_lem_14 hH
  obtain ⟨CoreArithmeticNs782, cm, hM⟩ := ConvexMeasureNs1012.log_abs_le_of_inj_lem_22 hH
  obtain ⟨CoreArithmeticNs2664, artinGaloisDef_132, hX⟩ := ConvexMeasureNs696.log_abs_le_of_inj_lem_8 hH
  obtain ⟨ce, hE⟩ := ConvexMeasureNs694.artinGaloisDef_934
  refine ⟨LinearRecurrenceNs138 + MatrixLinearNs730 + CoreArithmeticNs782 + CoreArithmeticNs2664, cs + cf + cm + artinGaloisDef_132 + ce + 11, ?_⟩
  intro w sc g h_le_hyp_8786 ε Θ r κ m N val_fld_4070 ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q h_ne_zero_hyp_604 h_step_hyp_9322 h_le_hyp_5894 J N₁ h_ne_zero_hyp_1750 hN₁ hN₁' X₀ D
    hXD u hu0 hu
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨B', h_lt_hyp_20⟩ := ConvexMeasureNs2158.core_arithmetic_eq_lem_5888 (Q := Q) X₀ D hXD
  obtain ⟨hUX, h_step_hyp_38884, h_le_hyp_15032, h_step_hyp_17722, h_step_hyp_54392, hi₁, hi₂, hf₁, hf₂⟩ := ConvexMeasureNs1406.core_arithmetic_prop_of_inj_lem_2 X₀ D B' h_lt_hyp_20
  have hQ' : ∀ c' : ℕ, c' ≤ cs + cf + cm + artinGaloisDef_132 + ce + 11 → ∀ i, IsMatrixLinearNePred4 * sc.T ^ c' ≤ Q i :=
    fun c' hc' i => convex_measure_le_lem_1656 sc (Nat.cast_nonneg _) hc' (h_step_hyp_9322 i)
  have h_step_hyp_26376 : ((MatrixLinearNs730 : ℝ) / ε) ^ r * sc.T ^ cf ≤ N₁ := by
    have h1 := convex_measure_le_lem_526 (C := LinearRecurrenceNs138 + MatrixLinearNs730 + CoreArithmeticNs782 + CoreArithmeticNs2664) (C' := MatrixLinearNs730) (c := cs + cf + cm + artinGaloisDef_132 + ce + 11)
      (c' := cf + 11) (r := r) sc hS.ε_pos (by omega) (by omega)
    have h2 := hS.convex_measure_le_lem_1188
    set A : ℝ := ((MatrixLinearNs730 : ℝ) / ε) ^ r * sc.T ^ cf with hA
    have h_ne_zero_hyp_1368 : 0 ≤ A := by
      have := hS.ε_pos
      positivity
    have e : ((MatrixLinearNs730 : ℝ) / ε) ^ r * sc.T ^ (cf + 11) = A * sc.T ^ 10 * sc.T := by
      rw [hA]; ring
    rw [e] at h1
    have h3 : A * sc.T ^ 10 * sc.T ≤ 2 * N₁ * sc.T ^ 10 := by linarith
    have hp : 0 < sc.T ^ 10 := by positivity
    have h4 : (A * sc.T) * sc.T ^ 10 ≤ (2 * N₁) * sc.T ^ 10 := by linarith
    have h5 : A * sc.T ≤ 2 * N₁ := le_of_mul_le_mul_right h4 hp
    have h_le_hyp_6030 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    nlinarith
  have hst := hS2 w sc g (h_le_hyp_8786.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 hinj IsMatrixLinearNePred4
    h_mem_hyp_2278 h_step_hyp_37910 Q (hQ' cs (by omega)) h_le_hyp_5894 J B' (fun o => zmodDef_64 (X₀ o) (D o)) hUX
  have absDef_164 := hM w sc g (h_le_hyp_8786.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 hinj IsMatrixLinearNePred4
    h_mem_hyp_2278 h_step_hyp_37910 Q (hQ' cm (by omega)) h_le_hyp_5894 J N₁ hN₁ hN₁' X₀ D B' h_lt_hyp_20
  have h_step_hyp_22042 := (val_fld_2760 w sc g (h_le_hyp_8786.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono (by omega) (by omega)) 𝓔 hinj
    IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q (hQ' cf (by omega)) h_le_hyp_5894 J N₁ hN₁ h_step_hyp_26376 X₀ D B' h_lt_hyp_20).1
  obtain ⟨hx0, h_step_hyp_16150, hxF, core_arithmetic_eq_zero_lem_46, h_mem_hyp_1680⟩ := hX w sc g (h_le_hyp_8786.mono (by omega)) ε Θ r κ m N ϖ i₀ kl val_fld_1420
    (hS.mono (by omega) (by omega)) 𝓔 hinj IsMatrixLinearNePred4 h_mem_hyp_2278 h_step_hyp_37910 Q (hQ' artinGaloisDef_132 (by omega)) h_le_hyp_5894 J N₁ hN₁ hN₁' X₀ D B' h_lt_hyp_20
  obtain ⟨h_mem_hyp_4030, h_le_hyp_3870⟩ := hE (LinearRecurrenceNs138 + MatrixLinearNs730 + CoreArithmeticNs782 + CoreArithmeticNs2664) sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 (hS.mono le_rfl (by omega)) 𝓔 hinj IsMatrixLinearNePred4
    h_mem_hyp_2278 h_step_hyp_37910 Q h_le_hyp_5894
  have hd : dist (((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => zmodDef_64 (X₀ o) (D o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') (((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
            (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 2 := by
    have ht := dist_triangle (((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => zmodDef_64 (X₀ o) (D o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B' o) (zmodDef_64 (X₀ o) (D o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
      (((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
            (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    have h1 : dist (((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => zmodDef_64 (X₀ o) (D o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B' o) (zmodDef_64 (X₀ o) (D o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ ConvexMeasureNs1482.tendstoDef sc 2 := hst
    linarith
  have hΛ : (1 : ℝ) ≤ sc.T ^ (1 / 18 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have key := PolynomialRingsNs50.ConvexMeasureNs530.convex_measure_prop_lem_906 w.A h_step_hyp_38884 h_le_hyp_15032 h_step_hyp_17722 h_step_hyp_54392 hi₁ hi₂ hf₁ hf₂ (h_mem_hyp_4030 X₀ h_step_hyp_38884) (h_le_hyp_3870 B' h_step_hyp_17722)
    (h_le_hyp_3870 _ h_step_hyp_54392) hx0 h_step_hyp_16150 hxF core_arithmetic_eq_zero_lem_46 h_mem_hyp_1680 (by linarith [convex_measure_le_lem_1566 sc 2]) (convex_measure_le_lem_1566 sc 1) hΛ hd h_step_hyp_22042 u hu0 hu
  exact key.trans (mul_le_mul_of_nonneg_right (ConvexMeasureNs296.abelian_heights_le_lem_14 sc h_le_hyp_8786.polynomial_rings_exists_lem_300) (convex_measure_eq_zero_lem_728 u))

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1374
