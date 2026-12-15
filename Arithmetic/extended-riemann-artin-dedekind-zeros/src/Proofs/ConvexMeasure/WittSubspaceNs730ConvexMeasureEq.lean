module

public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.ConvexMeasure.ConvexMeasureNs1396MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2
import Proofs.MatrixLinear.MatrixLinearNs1650PolynomialRingsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.WittSubspaceNs730
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

namespace ConvexMeasureNs2220

variable {p : ℕ} [Fact p.Prime] [NeZero p] {m r : ℕ} (ι : ℕ ↪ ℕ)

theorem convex_measure_eq_of_zmod_lem_488 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
  have h := matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
      fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [IsCardAbsSumLePred2]
    rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rwa [e] at h

end ConvexMeasureNs2220

open ConvexMeasureNs2220

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem polynomial_rings_exists_lem (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c)
    {η : CurveReduction p W.M} (hη : WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η) :
    ∀ s, ConvexMeasureConeNs2 (fun (ω : towerBound) (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω) (η.convex_measure_eq_lem_120 s) := by
  intro s g hg
  have hunif := convex_measure_eq_of_zmod_lem_488 (p := p) (m := m) (r := r) ι
  set η' := ConvexMeasureNs1422.hom (W.act.hom g) (W.prop_fld_1460 g Unit) η with val_fld_128
  have h_step_hyp_26934 : ∀ t, η'.convex_measure_eq_lem_120 t = g • η.convex_measure_eq_lem_120 t := fun t => by
    rw [val_fld_128, ConvexMeasureNs1422.matrix_eq_lem_2718]
    rfl
  have key : ∀ u : AlgClosureLoc6 p, u ≠ 0 → u ≠ 1 →
      η'.convex_measure_eq_lem_120 (u : OnePoint (AlgClosureLoc6 p)) = η.convex_measure_eq_lem_120 (u : OnePoint (AlgClosureLoc6 p)) := by
    intro u h0 h1
    rw [h_step_hyp_26934]
    have e1 := hη.fib (Units.mk0 u h0) h1
    simp only [Units.val_mk0] at e1
    rw [e1]
    exact convex_measure_eq_lem_282 S (Z := IsCardAbsSumLePred2 (p := p) (m := m) ι r) hU hUI ok hξ hc hunif _ g hg
  haveI : Infinite (OnePoint (AlgClosureLoc6 p)) := Infinite.of_injective _ OnePoint.coe_injective
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ t in Filter.cofinite, η'.convex_measure_eq_lem_120 t = η.convex_measure_eq_lem_120 t := by
    rw [Filter.eventually_cofinite]
    refine (Set.toFinite ({OnePoint.infty, ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)),
      ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))} : Set (OnePoint (AlgClosureLoc6 p)))).subset ?_
    intro t ht
    induction t using OnePoint.rec with
    | infty => simp
    | coe u =>
      by_contra hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨-, n0, n1⟩ := hmem
      exact ht (key u (fun h => n0 (by rw [h])) (fun h => n1 (by rw [h])))
  have h_step_hyp_13094 : tensorLiouvilleDef_126 η' η = tensorLiouvilleDef_126 η' η' :=
    tendsto_nhds_unique (ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := η') (η := η))
      ((ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := η') (η := η')).congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun t ht => by
        show tensorLiouvilleDef_126 (η'.convex_measure_eq_lem_120 t) (η'.convex_measure_eq_lem_120 t) = tensorLiouvilleDef_126 (η'.convex_measure_eq_lem_120 t) (η.convex_measure_eq_lem_120 t)
        rw [ht]))
  have h_step_hyp_13280 : tensorLiouvilleDef_126 η' η = tensorLiouvilleDef_126 η η :=
    tendsto_nhds_unique (ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := η') (η := η))
      ((ConvexMeasureNs1422.tendsto_eq_lem_522 (ξ := η) (η := η)).congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun t ht => by
        show tensorLiouvilleDef_126 (η.convex_measure_eq_lem_120 t) (η.convex_measure_eq_lem_120 t) = tensorLiouvilleDef_126 (η'.convex_measure_eq_lem_120 t) (η.convex_measure_eq_lem_120 t)
        rw [ht]))
  have hd : dist η' η ^ 2 = 0 := by
    rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266]
    linarith
  have h0 : dist η' η = 0 := (pow_eq_zero_iff two_ne_zero).1 hd
  have hs := ConvexMeasureNs1422.core_arithmetic_le_lem_2512 (ξ := η') (η := η) (s := s)
  rw [h0] at hs
  rw [← h_step_hyp_26934]
  exact dist_le_zero.1 hs

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs904.WittSubspaceNs730
