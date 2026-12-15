module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs1672ArtinGaloisEq

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

theorem artin_galois_le_lem_3704 (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q)
    (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') (hX : R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172)
    (hT : ∀ k, ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k))) (hA : ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q) :
    R.IsZmodZmodExistsPred8 X = artinGaloisDef_942 R X ⊞₂ artinGaloisDef_1562 R X ∧ ConvexMeasureConeNs14 (R.IsZmodZmodExistsPred8 X) ∧ 0 ≤ matrixLinearDef_20 R.prop_fld_288 R.supp := by
  haveI := ArtinGaloisNs846.val_fld_724
  have hU : MatrixLinearNs1134 fun o k => X k o := by
    have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o k => X k o) (fun o b => artinGaloisDef_1172 b o)) := hX
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h1
  have hN : ∀ k, ConvexMeasureConeNs14 (R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) ArtinGaloisNs846.q (X k)) := fun k =>
    R.ℛ.coreArithmeticDef_824 (X k) (hT k) hA (R.artin_galois_prop_lem_736 hX k)
  have hF : ∀ k, ConvexMeasureConeNs2 (X k) (R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) ArtinGaloisNs846.q (X k)) := fun k =>
    R.ℛ.fix (X k) (hT k) hA (R.artin_galois_prop_lem_736 hX k)
  refine ⟨?_, ?_, ?_⟩
  · exact ArtinGaloisNs36.artin_galois_eq_lem_5210 (Γ := fun _ => convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) hU _ hN hF
  · exact ArtinGaloisNs1672.artin_galois_prop_lem_456 ArtinGaloisNs846.w _ _ fun k _ => hN k
  · refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.prop_fld_288 p).artin_galois_le_lem_98
    simp only [Ext.galoisLogCardDef]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

end ArtinGaloisNs1772

end ArtinDedekindLSeries
