module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074

def artinGaloisDef_1584 (E : SchemesCurvesNs564 L) (j : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - j * E.υ)

instance h_step_hyp_60626 (E : SchemesCurvesNs564 L) (j : ℕ) : NeZero (artinGaloisDef_1584 E j) :=
  ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def computable_eq_lem_108 {D : Type} {q q' : ℕ} (X : towerBound → convexMeasureDef_696 D q) (Y : towerBound → convexMeasureDef_696 D q') : towerBound → convexMeasureDef_696 D q :=
  fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)

def matrixDef_102 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ}
    (D : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (H : ι → towerBound → convexMeasureDef_696 E.w.D (E.artinGaloisDef_740 r)) : ι → towerBound → convexMeasureDef_696 E.w.D E.top :=
  fun i ω j => (((E.matrixDef_884 G r D i ω j).val + E.P ^ r * (H i ω j).val : ℕ) : ZMod E.top)

def matrixDef_486 (E : SchemesCurvesNs564 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {q : ι → ℕ}
    (Y : ι → towerBound → convexMeasureDef_696 E.w.D E.top) (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) : ι → towerBound → convexMeasureDef_696 E.w.D E.top :=
  fun i ω j => Y i ω j + ∑ l, (G i l : ZMod E.top) * (((X l ω j).val : ℕ) : ZMod E.top)

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
