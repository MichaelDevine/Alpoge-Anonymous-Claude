module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart3
public import Proofs.ArtinGalois.ArtinDedekindLSeriesSqrtLe94
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLePart3

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772

theorem artin_galois_prop_lem_2836 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
    ∃ y : ArtinGaloisNs846.w.W.M.F, ArtinGaloisNs846.w.IsRat y R.Z ArtinGaloisNs846.D ∧
      dist y (artinGaloisDef_942 R X) ≤ 2 * ArtinGaloisNs846.x ^ (-12 : ℝ) * Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2412.artin_galois_le_lem_2770 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs2412.sqrt_le_lem_94 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, k₁⟩ := h₁ h_le_hyp_6298 (le_trans (le_max_left _ _) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, k₂⟩ := h₂ h_le_hyp_6298 (le_trans (le_max_right _ _) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max x₁ x₂, fun ArtinGaloisNs846 R hx X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  have hU : MatrixLinearNs1134 fun o (ν : Fin ArtinGaloisNs846.N) => X (.inl ν) o :=
    ArtinGaloisNs2412.artin_galois_eq_lem_7286 (fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o)) h_ideal_le_hyp_2
  obtain ⟨y, hy, hdy⟩ := ArtinGaloisNs846.prop_fld_2356 (fun ν => X (.inl ν)) hU
  obtain ⟨IsConvexMeasureExistsPred82, hnum⟩ := k₂ ArtinGaloisNs846 R (le_trans (le_max_right _ _) hx)
  have h_step_hyp_47996 := k₁ ArtinGaloisNs846 R (le_trans (le_max_left _ _) hx) (fun ν => X (.inl ν)) hU
  refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono IsConvexMeasureExistsPred82, hy.ht⟩, ?_⟩
  have prod_prop_lem : dist (ArtinGaloisNs846.w.artinGaloisDef_958 ArtinGaloisNs846.J fun ν => X (.inl ν)) (artinGaloisDef_942 R X) ≤
      ArtinGaloisNs846.N * (R.sc'.e * R.sc'.T ^ 2) := by
    calc dist (ArtinGaloisNs846.w.artinGaloisDef_958 ArtinGaloisNs846.J fun ν => X (.inl ν)) (artinGaloisDef_942 R X)
        ≤ ∑ ν : Fin ArtinGaloisNs846.N, dist (ArtinGaloisNs846.w.mvpoly_poly_matrix_eq_lem_62 (ArtinGaloisNs846.J ν) (X (.inl ν)))
            (R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inl ν))) ArtinGaloisNs846.q (X (.inl ν))) :=
          ArtinGaloisNs2412.sum_le_lem_600 _ _ _
      _ ≤ ∑ h_step_hyp_17498 : Fin ArtinGaloisNs846.N, R.sc'.e * R.sc'.T ^ 2 := Finset.sum_le_sum fun ν _ => h_step_hyp_47996 ν
      _ = ArtinGaloisNs846.N * (R.sc'.e * R.sc'.T ^ 2) := by simp
  have hcard : Real.sqrt (Fintype.card (Fin ArtinGaloisNs846.N)) = Real.sqrt ArtinGaloisNs846.N := by simp
  calc dist y (artinGaloisDef_942 R X)
      ≤ dist y (ArtinGaloisNs846.w.artinGaloisDef_958 ArtinGaloisNs846.J fun ν => X (.inl ν)) + dist (ArtinGaloisNs846.w.artinGaloisDef_958 ArtinGaloisNs846.J fun ν => X (.inl ν)) (artinGaloisDef_942 R X) :=
        dist_triangle _ _ _
    _ ≤ ArtinGaloisNs846.x ^ (-A) * Real.sqrt ArtinGaloisNs846.N + ArtinGaloisNs846.N * (R.sc'.e * R.sc'.T ^ 2) :=
        add_le_add (by rw [← hcard]; exact hdy) prod_prop_lem
    _ ≤ 2 * ArtinGaloisNs846.x ^ (-12 : ℝ) * Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) := hnum

end ArtinGaloisNs1772

end ArtinDedekindLSeries
