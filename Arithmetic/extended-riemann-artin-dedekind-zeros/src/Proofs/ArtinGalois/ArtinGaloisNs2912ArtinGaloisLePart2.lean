module
public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGalois568
public import Proofs.ArtinGalois.ArtinGaloisNs2912ArtinGaloisEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs2912
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3672 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      ∀ {m : ℕ} (C : towerBound → Fin m), MatrixLinearNs1134 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      IsConvexMeasureEqPred184 C (fun ω => (F.X.V ω, F.X.A ω)) →
      IsConvexMeasureEqPred184 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.nu_2 (artinGaloisDef_568 F)) + tensorLiouvilleDef_126 F.B (artinGaloisDef_1460 F C) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.nu_2 (artinGaloisDef_568 F ⊞₂ artinGaloisDef_1460 F C)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ m C hU hC h_le_hyp_4984 => ?_⟩
  have h_mem_hyp_3566 := AnalyticZeroFree.core_arithmetic_le_lem_4506 E.S.norm_iff_lem (artin_galois_eq_zero_lem_280 F) (artin_galois_eq_zero_lem_632 F) (artin_galois_eq_zero_lem_46 F C (hU.1.convex_measure_eq_lem_7476 fun ω ω' e => congrArg Prod.snd e))
  rw [artin_galois_eq_zero_lem_214 F C hU hC h_le_hyp_4984, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h_mem_hyp_3566
  have IsConvexMeasureExistsPred82 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have hε : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.val_fld_5168.le (inv_nonneg.2 (pow_nonneg IsConvexMeasureExistsPred82.le k))
  exact le_trans (sub_le_self _ hε) h_mem_hyp_3566

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2948.ArtinGaloisNs2912

end
