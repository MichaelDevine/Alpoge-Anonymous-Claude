module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem log_exists_lem_26 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q]
    {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, IsTendstoEqPred20 sc → θ ≤ 1 → q' ∣ q → (q' : ℝ) * sc.T ^ c ≤ q →
    (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q a) → Nonempty (w.ConvexMeasureNs1206 sc Q fun m μ => min (a m μ) θ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q fun m μ => a m μ - θ) →
    (∃ ζ' : ZmodLogZmodStruct w sc q' (fun m μ => min (a m μ) θ), AbsZmodStruct2 ζ') →
    ∀ {Q₂ : ℕ} [NeZero Q₂], (Q : ℝ) * sc.T ^ 10 ≤ Q₂ → Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q₂ a) → Nonempty (w.ConvexMeasureNs1206 sc Q₂ fun m μ => min (a m μ) θ) →
    Nonempty (w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ))) →
    (∃ h_step_hyp_2982 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + fun m μ => min (a m μ) θ)), AbsZmodStruct2 h_step_hyp_2982) →
    Nonempty (w.ConvexMeasureNs1206 sc q fun m μ => min (a m μ) θ) →
    ∀ (J : w.ConvexMeasureNs1206 sc q a) (J' : w.ConvexMeasureNs1206 sc q fun m μ => a m μ - θ),
    MatrixLinearExpansionNs (card_prop_lem_8 θ J.toArtinGaloisNs814.toConvexMeasureNs1988) J'.toArtinGaloisNs814.toConvexMeasureNs1988 (tendstoDef sc 4) := by
  obtain ⟨c, hc⟩ := log_exists_lem_70
  refine ⟨c, ?_⟩
  intro w sc q q' Q _ _ _ a θ hT hθ hdvd hq hQ h_step_hyp_55370 h_eq_hyp_1068 h_step_hyp_51740 h_step_hyp_31638 hcell Q₂ _ hQ₂ h_log_le_hyp_482 h_step_hyp_54276 h_step_hyp_43068 h_step_hyp_25520 h_step_hyp_26596 h_step_hyp_40196 J J'
  have h_step_hyp_43328 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have val_fld_5822 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith [sc.artin_galois_le_lem_1846])
    have h_step_hyp_4534 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right polynomial_rings_eq_lem_1442.le val_fld_5822) hQ
    exact le_trans (Real.log_le_log polynomial_rings_eq_lem_1442 h_step_hyp_4534) h_step_hyp_55370
  obtain ⟨ζ, h_eq_hyp_6514, hζ⟩ := convex_measure_eq_of_log_lem_16 hT h_step_hyp_43328 J
  obtain ⟨h_step_hyp_50368, h_step_hyp_37184, h_step_hyp_28466⟩ := convex_measure_eq_of_log_lem_16 hT h_step_hyp_43328 J'
  obtain ⟨MatrixLinearNs1444⟩ := h_step_hyp_40196
  obtain ⟨h_step_hyp_9794, -, h_mem_hyp_2364⟩ := convex_measure_eq_of_log_lem_16 hT h_step_hyp_43328 MatrixLinearNs1444
  have h := hc hT hθ hdvd hq hQ h_step_hyp_55370 h_eq_hyp_1068 h_step_hyp_51740 h_step_hyp_31638 hcell hQ₂ h_log_le_hyp_482 h_step_hyp_54276 h_step_hyp_43068 h_step_hyp_25520 h_step_hyp_26596 hζ h_mem_hyp_2364 h_step_hyp_28466
  rw [h_eq_hyp_6514, h_step_hyp_37184] at h
  exact h

end ArtinDedekindLSeries.ConvexMeasureNs1482
