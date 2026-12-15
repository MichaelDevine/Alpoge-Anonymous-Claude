module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : SchemesCurvesNs564 L}

def u₀ (F : E.ArtinGaloisNs662) : E.w.W.M.F :=
  E.artinGaloisDef_332 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def IsClosedAbsExistsPred2 (F : E.ArtinGaloisNs662) : E.w.W.M.F := (E.A)⁻¹ • artinGaloisDef_930 F

theorem convex_measure_eq_lem_28 (F : E.ArtinGaloisNs662) : F.u = E.A • u₀ F := rfl

theorem artin_galois_ne_zero_lem_96 (E : SchemesCurvesNs564 L) : E.A ≠ 0 := by
  have hb : 0 < E.g.β := E.g.val_fld_5168
  have IsConvexMeasureExistsPred82 : (0 : ℝ) < E.Z := by linarith [E.prop_fld_1142]
  intro h
  have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  simp only [SchemesCurvesNs564.A, NNReal.coe_zero, Real.coe_toNNReal _ (mul_pos hb IsConvexMeasureExistsPred82).le] at h'
  exact (mul_pos hb IsConvexMeasureExistsPred82).ne' h'

theorem artin_galois_eq_lem_3616 (F : E.ArtinGaloisNs662) : E.A • (u₀ F ⊞₂ IsClosedAbsExistsPred2 F) = F.u ⊞₂ artinGaloisDef_930 F := by
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054, IsClosedAbsExistsPred2, smul_smul, mul_inv_cancel₀ (artin_galois_ne_zero_lem_96 E), one_smul, convex_measure_eq_lem_28]

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2008

end
