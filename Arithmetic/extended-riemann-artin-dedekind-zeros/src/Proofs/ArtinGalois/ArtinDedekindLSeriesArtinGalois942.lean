module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B} {K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant : ℕ}

namespace ArtinGaloisNs1772

variable (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant)

def artinGaloisDef_942 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) : ArtinGaloisNs846.w.W.M.F :=
  haveI := ArtinGaloisNs846.val_fld_724
  core_arithmetic_prop_lem_1546 Finset.univ fun ν : Fin ArtinGaloisNs846.N => R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inl ν))) ArtinGaloisNs846.q (X (.inl ν))

def artinGaloisDef_1562 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) : ArtinGaloisNs846.w.W.M.F :=
  haveI := ArtinGaloisNs846.val_fld_724
  core_arithmetic_prop_lem_1546 Finset.univ fun bi : Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem => R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inr bi))) ArtinGaloisNs846.q (X (.inr bi))

def CombinatoricsGraphStruct34 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') :
    towerBound → (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) :=
  fun o k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o

def MatrixLinearNs1474 (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q') :
    towerBound → (Fin ArtinGaloisNs846.I → convexMeasureDef_696 ArtinGaloisNs846.w.D (Q ^ R.r')) × (R.ArtinGaloisNs1844 → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) :=
  fun o => ((fun b => zmodDef_370 (ArtinGaloisNs846.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Q ^ R.r') (ArtinGaloisNs846.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)), fun k => R.artinGaloisDef_902 X artinGaloisDef_1172 k o)

def matrixLinearDef_622 : ℝ := (ArtinGaloisNs846.x * (1 + matrixLinearDef_20 R.prop_fld_288 R.supp))⁻¹

def derivDef_48 : ℝ := min (matrixLinearDef_622 R) (ArtinGaloisNs846.x ^ (-14 : ℝ))

end ArtinGaloisNs1772


end ArtinDedekindLSeries
