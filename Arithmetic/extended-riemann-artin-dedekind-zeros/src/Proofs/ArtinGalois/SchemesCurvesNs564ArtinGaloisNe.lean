module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ArtinGalois.ArtinGaloisNs590ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs2864ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs3198ArtinGalois686
public import Proofs.ArtinGalois.ArtinGaloisDefsNs2DefsArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs2482CombinatoricsGraphLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs3050

variable {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050)

open Classical in
def IsArtinGaloisNePred20 : ArtinGaloisNs950 L := fun τ' j => if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def artinGaloisDef_1350 : ArtinGaloisNs950 L := artinGaloisDef_1080 F.τ F.i F.f + artinGaloisDef_1080 F.V.1 F.V.2 F.r

theorem core_arithmetic_dvd_lem_176 : F.s = E.IsSubmoduleIffPred F.artinGaloisDef_1350 := rfl

def artinGaloisDef_686 (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance h_step_hyp_14328 (i : Option (Fin F.M)) : NeZero (F.artinGaloisDef_686 i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def IsAbsLePred26 : ∀ i : Option (Fin F.M), towerBound → convexMeasureDef_696 E.w.D (F.artinGaloisDef_686 i)
  | none => F.X
  | some k => F.CombinatoricsGraphNs270 k

end ArtinGaloisNs3050

theorem artin_galois_le_lem_2484 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (∀ a ∈ [F.y, F.s, F.mvpolyPolyDef_720, F.deriv_coeff_abs_mem_lem, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.ArtinGaloisNs1154 F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.SchemesCurvesNs40 F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top :=
  ArtinGaloisNs968.ArtinGaloisNs2864.artin_galois_le_lem_482

theorem matrix_linear_eq_lem_1930 {E : SchemesCurvesNs564 L} {m : ℕ} {a : ConvexMeasureNs884 L} (h : ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (t • a) :=
  ArtinGaloisNs968.ArtinGaloisNs2864.artin_galois_prop_lem_1468 h ht

theorem artin_galois_prop_lem_638 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) :
    MatrixLinearNs1134 F.X ∧ E.IsArtinGaloisPropPred54 F.CombinatoricsGraphNs270 ∧ (∀ k, MatrixLinearNs1134 (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 k))) ∧ E.IsArtinGaloisPropPred54 F.IsAbsLePred26 :=
  ArtinGaloisNs968.ArtinGaloisNs3198.artin_galois_prop_lem_1988 F

theorem artin_galois_le_lem_1318 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.mvpolyPolyDef_720 τ j μ ≤ F.s τ j μ) ∧ F.deriv_coeff_abs_mem_lem = F.mvpolyPolyDef_720 + F.c :=
  ArtinGaloisNs968.ArtinGaloisNs590.order F

theorem artin_galois_le_lem_1000 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (∀ τ j μ, F.c τ j μ ≤ E.IsSubmoduleIffPred F.IsArtinGaloisNePred20 τ j μ) ∧ E.IsArtinGaloisNeZeroPred16 F.artinGaloisDef_1350 F.IsArtinGaloisNePred20 ∧
      (∀ V, E.sumDef_312 F.artinGaloisDef_1350 V ≤ 2 * F.r) ∧ (∀ V, E.sumDef_312 F.IsArtinGaloisNePred20 V ≤ 2 * F.r) ∧
      ((E.matrix_linear_eq_lem_60 F.artinGaloisDef_1350 + E.matrix_linear_eq_lem_60 F.IsArtinGaloisNePred20 : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, F.artinGaloisDef_1350 τ j ≤ F.m) ∧
      ∀ τ j, F.IsArtinGaloisNePred20 τ j ≤ F.m :=
  ArtinGaloisNs968.ArtinGaloisDefsNs2.coreArithmeticDef_80

theorem artin_galois_exists_lem_694 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, ∀ j, norm_integral_eq_of_measurable_lem (F.coreArithmeticDef_926 j) = F.combinatoricsGraphDef_36 :=
  ArtinGaloisNs968.ArtinGaloisNs3198.artin_galois_eq_lem_6850

theorem artin_galois_eq_zero_lem_204 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.CoreArithmeticNs236 (F.CoreArithmeticNs1612 w) ∧ (F.CoreArithmeticNs1612 w).integrable_integral_eq_of_tendsto_lem = 0 ∧ norm_integral_eq_of_measurable_lem (F.CoreArithmeticNs1612 w) ≤ E.Z ^ (κ + 1) :=
  ArtinGaloisNs968.ArtinGaloisNs2482.mvpolyPolyDef_574

theorem artin_galois_prop_lem_808 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    E.ArtinGaloisNs1166 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.ArtinGaloisNs1166 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y :=
  ArtinGaloisNs968.ArtinGaloisDefsNs2.core_arithmetic_eq_lem_110 hH

end ArtinDedekindLSeries.SchemesCurvesNs564

end
