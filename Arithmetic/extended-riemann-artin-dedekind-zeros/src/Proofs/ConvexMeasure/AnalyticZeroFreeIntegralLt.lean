module

public import Proofs.ConvexMeasure.AnalyticZeroFreeLogSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegrableIff2
public import Proofs.ZetaLSeries.AnalyticZeroFreeRiemannZetaNe

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem integral_lt_lem : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> norm_num

theorem integral_eq_lem_248 {L : NNReal} (hL : LipschitzOnWith L integralDef_6 (Ici 0))
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Ioi (0 : ℝ), (convexMeasureDef_586 t : ℂ) * Complex.exp (-s * t) =
      12 * ((∫ t in Ioi (0 : ℝ), (integralDef_6 t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (integralDef_6 t : ℂ) * Complex.exp (-1 * t)) / (1 - s) -
        24 * ((∫ t in Ioi (0 : ℝ), (integralDef_6 t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (integralDef_6 t : ℂ) * Complex.exp (-2 * t)) / (2 - s) +
        12 * ((∫ t in Ioi (0 : ℝ), (integralDef_6 t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (integralDef_6 t : ℂ) * Complex.exp (-3 * t)) / (3 - s) := by
  have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
    intro k hk
    have h2 := congrArg Complex.re hk
    fin_cases k <;> simp at h2 <;> linarith
  have h1 := sum_integral_eq_lem_2 (a := ![12, -24, 12]) integral_lt_lem hL hs hsr
  simp only [Fin.sum_univ_three] at h1
  simp only [convexMeasureDef_586]
  rw [h1]
  simp
  ring

theorem convex_measure_eq_lem_1826 {a k s : ℂ} (hs : k - s ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => a / (k - z)) s :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) hs

end AnalyticZeroFree
