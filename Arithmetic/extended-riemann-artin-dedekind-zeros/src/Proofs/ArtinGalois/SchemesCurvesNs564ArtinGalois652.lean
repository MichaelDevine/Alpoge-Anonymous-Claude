module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.SchemesCurvesNs564

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : SchemesCurvesNs564 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def artinGaloisDef_652 (core_arithmetic_eq_lem_17920 : κ → ι) {q q' : ℕ} (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') :
    κ → towerBound → convexMeasureDef_696 E.w.D q :=
  fun k => E.w.zmodDef_188 1 (X k) fun o => -E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) o

def artinGaloisDef_1362 (core_arithmetic_eq_lem_17920 : κ → ι) {q q' : ℕ} (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') :
    E.w.W.M.F :=
  IsMvpolyPolyIdealEqZeroPred12 E.w.W fun o => fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o

def artinGaloisDef_602 (core_arithmetic_eq_lem_17920 : κ → ι) (N : ℕ) {q q' : ℕ} (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') :
    E.w.W.M.F :=
  IsMvpolyPolyIdealEqZeroPred12 E.w.W fun o => ((fun b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o)), fun k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o)

def logCardDef_2 (κ : Type) [Fintype κ] (q : ℕ) : ℝ := Fintype.card κ * Fintype.card E.w.D * Real.log q

def artinGaloisDef_1304 (core_arithmetic_eq_lem_17920 : κ → ι) (Θ : ι → ConvexMeasureNs884 L) (s : ℝ) {q q' : ℕ} [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q)
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ (fun b => E.A • E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂ s.toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172

def IsArtinGaloisPropPred136 (inf_place_fld_8 : ℕ) (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q)
    (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q') : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ MatrixLinearNs1134 (fun o => ((fun k => X k o), fun b => artinGaloisDef_1172 b o)) ∧
    (Fintype.card ι : ℝ) ≤ E.Z ^ inf_place_fld_8 ∧ (Fintype.card κ : ℝ) ≤ E.Z ^ inf_place_fld_8 ∧
    E.logCardDef_2 κ q ≤ E.Z ^ inf_place_fld_8 ∧ E.logCardDef_2 ι q' ≤ E.Z ^ inf_place_fld_8 ∧ ConvexMeasureNs1540 E.w E.sc m q ∧ ConvexMeasureNs1540 E.w E.sc m q' ∧
    (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 32 ∧ q * E.Υ ≤ E.top ∧ q' * E.Υ ≤ E.top

end ArtinDedekindLSeries.SchemesCurvesNs564

end
