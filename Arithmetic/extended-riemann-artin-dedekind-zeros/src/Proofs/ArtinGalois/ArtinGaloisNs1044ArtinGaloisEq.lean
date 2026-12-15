module

public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs750
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1044
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ArtinGaloisStruct10 w.toExt} {p : CoreArithmeticNs226 L}
  {S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p}

theorem artin_galois_eq_lem_1420 (D : ArtinGaloisNs750 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C S) :
    ∃ B : WittSubspaceNs122, B.Is (fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o, D.Y o)) ∧
      FilteredRingGrading.ConvexMeasureShiftNs (S.zmodZmodDef (B.top w.W)) (S.zmodZmodDef (B.mvpoly_poly_eq_lem_14 w.W)) ∧
      ∀ v, D.CoreArithmeticNs2796 D.Y ⊞₂ D.CoreArithmeticNs2796 (fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o)) = S.zmodZmodDef (B.top w.W) := by
  classical
  have h_le_hyp_470 := D.MatrixLinearNs2022.deriv_norm_eventually_lem
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o)) D.MatrixLinearNs2022.T₁) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_le_hyp_470 (Equiv.prodAssoc (convexMeasureDef_696 w.D N) h_step_hyp_47426 h_step_hyp_44734).symm
  obtain ⟨h_step_hyp_4904, -, hind⟩ := convex_measure_iff_lem_102.1 hE
  have h_mem_hyp_1758 : MatrixLinearNs1134 D.Y := D.MatrixLinearNs2022.prop_fld_380 (.inr ())
  have h_step_hyp_20960 : PlacedTensorLiouville.MatrixLinearNs370.Indep (fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o)) D.Y :=
    hind.mono (fun _ _ h => h) (D.MatrixLinearNs2022.prop_fld_922 ())
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o)) D.Y) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_4904, h_mem_hyp_1758, h_step_hyp_20960⟩
  have hT : MatrixLinearNs1134 fun o => (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o, D.Y o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hP (Equiv.prodAssoc (convexMeasureDef_696 w.D N) h_step_hyp_47426 (convexMeasureDef_696 w.D (AlgebraicNumbers (.inr ()))))
  obtain ⟨B, hB, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hT (ConvexMeasureNs72.convex_measure_eq_lem_6748 hT.1)
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [one_smul] using ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_prop_lem_448 S B 1
  · intro v
    let e : convexMeasureDef_696 w.D (AlgebraicNumbers (.inr ())) → (convexMeasureDef_696 w.D N × h_step_hyp_47426) ≃ (convexMeasureDef_696 w.D N × h_step_hyp_47426) := fun y =>
      (Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (D.ul v * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) y))).prodCongr (Equiv.refl h_step_hyp_47426)
    obtain ⟨h_le_hyp_6386, h_witt_ne_hyp⟩ := Indep.wittSubspaceDef_454 h_step_hyp_4904 h_step_hyp_20960 e
    have hV : (fun o => e (D.Y o) (D.MatrixLinearNs2022.X o, D.MatrixLinearNs2022.T₀ o)) = fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o) := by
      funext o
      simp [e, ArtinGaloisNs750.zmodDef_102, CombinatoricsGraphNs232.zmodDef_188, coreArithmeticDef_818]
    rw [hV] at h_le_hyp_6386 h_witt_ne_hyp
    have h_step_hyp_16184 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D.Y fun o => (D.zmodDef_102 v o, D.MatrixLinearNs2022.T₀ o)) := convex_measure_iff_lem_102.2 ⟨h_mem_hyp_1758, h_le_hyp_6386, h_witt_ne_hyp.symm⟩
    rw [← (ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_eq_zero_lem_452 S h_step_hyp_16184).1]
    show S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 w.toConvexMeasureReductionNs.W _) = S.zmodZmodDef (B.top w.W)
    rw [WittSubspaceNs122.Is.top hB]
    congr 1
    apply convex_measure_eq_lem_5488
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hX, h0, hY⟩ := h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
      refine ⟨hY, ?_, h0⟩
      simp only [ArtinGaloisNs750.zmodDef_102, CombinatoricsGraphNs232.zmodDef_188, CombinatoricsGraphNs232.artinGaloisDef_1058, coreArithmeticDef_818, hX, hY]
    · intro o o' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      obtain ⟨hY, hX, h0⟩ := h
      refine Prod.ext ?_ (Prod.ext h0 hY)
      simp only [ArtinGaloisNs750.zmodDef_102, CombinatoricsGraphNs232.zmodDef_188, CombinatoricsGraphNs232.artinGaloisDef_1058, coreArithmeticDef_818, hY] at hX
      exact (add_right_cancel hX : D.MatrixLinearNs2022.X o = D.MatrixLinearNs2022.X o')

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1044
