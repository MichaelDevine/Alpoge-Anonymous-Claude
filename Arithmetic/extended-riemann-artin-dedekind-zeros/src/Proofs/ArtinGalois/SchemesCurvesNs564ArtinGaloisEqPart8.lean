module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.CoreArithmetic.CoreArithmeticNs1982IntegrableIntegralEq
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_10098 {D : Type} [Fintype D] [DecidableEq D] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (X : towerBound → convexMeasureDef_696 D q) (hX : MatrixLinearNs1134 X) (M : ℕ) :
    ∃ CombinatoricsGraphNs270 : Fin M → towerBound → convexMeasureDef_696 D q₁, MatrixLinearNs1134 fun ω => (X ω, fun k => CombinatoricsGraphNs270 k ω) := by
  obtain ⟨E, hE, hind⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (Fin M → convexMeasureDef_696 D q₁) hX.1
  exact ⟨fun k ω => E ω k, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨hX, hE, hind.symm⟩⟩

open Classical

variable (E : SchemesCurvesNs564 L)

instance h_nonempty_hyp_48 : Nonempty E.S.X := ⟨E.S.nu_2 0⟩

def artinGaloisDef_548 (u : E.w.W.M.F) : E.S.X := E.S.nu_2 (E.A • u)

structure ArtinGaloisNs3050 where
  m : ℕ
  r : ℕ
  q : ℕ
  [hq : NeZero q]
  q₁ : ℕ
  [hq₁ : NeZero q₁]
  M : ℕ
  σ : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  f : ℕ
  X : towerBound → convexMeasureDef_696 E.w.D q
  CombinatoricsGraphNs270 : Fin M → towerBound → convexMeasureDef_696 E.w.D q₁
  q₁_eq : q₁ = q / E.Υ
  convex_measure_le_lem_1730 : 1 ≤ M
  prop_fld_1336 : 1 ≤ m
  r_le : r ≤ m
  prop_fld_72 : (m : ℝ) ≤ E.Z
  m_le_n : m ≤ E.sc.n
  val_fld_1466 : Antitone σ
  prop_fld_866 : ∀ j, σ j ≤ E.A
  prop_fld_2094 : ∀ j, r ≤ j → σ j = 0
  prop_fld_1204 : ∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)
  prop_fld_1526 : ∀ j, σ j - σ (j + 1) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁)
  finrank_lt_of_prime_lem_2 : i + E.m₁ < E.CoreArithmeticNs2718
  val_le_lem_24 : f ≤ r
  adm : ConvexMeasureNs1540 E.w E.sc m q
  side : E.IsArtinGaloisLePred72 m (2 * r) q
  core_arithmetic_eq_lem_5852 : (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2)
  deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω => (X ω, fun k => CombinatoricsGraphNs270 k ω)

namespace ArtinGaloisNs3050

attribute [instance] ArtinGaloisNs3050.hq ArtinGaloisNs3050.hq₁

variable {E} (F : E.ArtinGaloisNs3050)

def V : (L ≃ₐ[ℚ] L) × ℕ := E.IsLogExpLePred8 (F.τ, F.i)

def y : ConvexMeasureNs884 L := E.IsSubmoduleIffPred (artinGaloisDef_1080 F.τ F.i F.f)

def s : ConvexMeasureNs884 L := E.IsSubmoduleIffPred (artinGaloisDef_1080 F.τ F.i F.f + artinGaloisDef_1080 F.V.1 F.V.2 F.r)

def mvpolyPolyDef_720 : ConvexMeasureNs884 L := E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 F.σ F.r F.V)

def deriv_coeff_abs_mem_lem : ConvexMeasureNs884 L := E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => F.σ) F.r)

def c : ConvexMeasureNs884 L :=
  E.convex_measure_ne_zero_lem_166 fun τ' j k => if (τ', j) = F.V then 0 else E.IsArtinGaloisLtPred38 (fun _ => F.σ) F.r τ' j k

def artinGaloisDef_632 : E.w.W.M.F := E.ℛ.matrix_linear_exists_lem_470 F.y F.q F.X

def artinGaloisDef_1116 : E.w.W.M.F := core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.y F.q₁ (F.CombinatoricsGraphNs270 k)

def Y : E.w.W.M.F := F.artinGaloisDef_632 ⊞₂ F.artinGaloisDef_1116

def p : E.w.W.M.F := E.ℛ.matrix_linear_exists_lem_470 F.mvpolyPolyDef_720 F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 F.s F.q₁ (F.CombinatoricsGraphNs270 k)

def coreArithmeticDef_926 (k : Fin F.M) : E.w.W.M.F := E.ℛ.matrix_linear_exists_lem_470 F.c F.q (E.mvpoly_poly_deriv_exists_lem_52 F.X (F.CombinatoricsGraphNs270 k))

def C : E.w.W.M.F := core_arithmetic_prop_lem_1546 Finset.univ F.coreArithmeticDef_926

def CoreArithmeticNs782 : E.w.W.M.F := (F.M : ℝ≥0)⁻¹ • F.C

def combinatoricsGraphDef_36 : ℝ := norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 F.c F.q F.X)

def artinGaloisDef_302 : ℝ := F.combinatoricsGraphDef_36 ^ 2 * (1 - (F.M : ℝ)⁻¹)

def artinGaloisDef_1474 (k : Fin F.M) : E.S.X := E.artinGaloisDef_548 (F.p ⊞₂ F.coreArithmeticDef_926 k)

def x' : E.S.X := E.artinGaloisDef_548 (F.p ⊞₂ F.CoreArithmeticNs782)

def IsPolynomialRingsExistsPred102 : E.S.X := Local2.CoreArithmeticNs1982.integrable_integral_eq_of_tendsto_lem Finset.univ F.artinGaloisDef_1474

end ArtinGaloisNs3050

end ArtinDedekindLSeries.SchemesCurvesNs564

end
