module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureExists
public import Proofs.WittSubspace.ConvexMeasureNs904MatrixDet14
public import Proofs.ConvexMeasure.ConvexMeasureNs892MatrixNe16
public import Proofs.ConvexMeasure.ConvexMeasureNs904CoreArithmeticEq
public import Proofs.WittSubspace.ConvexMeasureNs904WittSubspaceEq
public import Proofs.ConvexMeasure.ConvexMeasureNs904ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs774ConvexMeasureEq
public import Proofs.WittSubspace.ConvexMeasureNs904ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs904ConvexMeasureLe
public import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
public import Proofs.CoreArithmetic.WittSubspaceNs408CoreArithmeticExists
public import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic368Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

namespace ConvexMeasureNs394

omit [W.IsDense] in
theorem core_arithmetic_eq_lem_14764 (ι : ℕ ↪ ℕ) (m r : ℕ) :
    MatrixLinearNs1134 (fun ω (α : Fin (r + 1)) => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω) := by
  have h := matrix_linear_eq_of_zmod_lem_106 (p := p) (ι := ι) (1 : MatrixLinearNs806 p m) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p m) l) ω) =
      fun ω α => IsCardAbsSumLePred2 (p := p) (m := m) ι r α ω := by
    funext ω l
    simp only [IsCardAbsSumLePred2]
    rw [MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rwa [e] at h

theorem convex_measure_prop_lem_1538 [NeZero p] {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0} (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    {m : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
    {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ) {ξ : MatrixZmodStruct10 W (m + 1)} (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) {η : CurveReduction p W.M}
    (hη : ConvexMeasureNs904.WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η) :
    ZmodStruct46 S (m + 1) U (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) 0 c η := by
  obtain ⟨hcon, h_step_hyp_26934, h_step_hyp_16176, hfix, hpos, hneg⟩ := ConvexMeasureNs904.convex_measure_prop_lem_440 S ι hφ hU hUI ok hξ hX hc hη
  have hinf := ConvexMeasureNs904.witt_subspace_prop_lem_362 S ι hφ hU hUI ok hξ hX hc hη
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs904.convex_measure_prop_lem_1480 S ι hφ hU hUI ok hξ hX hc hη
  have h0 : Node2.IsConvexMeasureExistsPred2 p (some (0 : ℤ)) = ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by
    simp [Node2.IsConvexMeasureExistsPred2, Node2.IsSubmoduleIffPred, linear_recurrence_le_lem]
  refine ⟨hη.convex_measure_eq_lem_2858, hfix, hpos, hneg, h_step_hyp_16176, fun y hy hg => ?_, fun hg => ?_, fun hf => (hinf hf).1,
    fun hf => (hinf hf).2.1, fun hf => (hinf hf).2.2.1, fun hf => (hinf hf).2.2.2, fun hi => (core_arithmetic_eq_lem_7230 hi).1,
    fun hi => (core_arithmetic_eq_lem_7230 hi).2⟩
  · rw [h0]
    exact hcon y hy hg
  · rw [h0]
    exact h_step_hyp_26934 hg

end ConvexMeasureNs394

theorem log_lt_lem_50 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lam : ℝ≥0}
    (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hn : 1 ≤ n) :
    ∃ η : ℤ → (Fin (r + 1) → ℕ → ℝ≥0) → CurveReduction p W.M,
      (∀ v₀ c, IsConvexMeasureEqZeroPred4 n c → ZmodStruct46 S n U Z v₀ c (η v₀ c)) ∧
      ∀ v₀ c h_step_hyp_40932 c', IsConvexMeasureEqZeroPred4 n c → IsConvexMeasureEqZeroPred4 n c' → IsConvexMeasureLePred148 p (convexMeasureDef_830 c' U) →
        tensorLiouvilleDef_126 (η v₀ c) (η h_step_hyp_40932 c') = primeSumPrimeDef p n (convexMeasureDef_830 c U) (convexMeasureDef_830 c' U) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ι⟩ : Nonempty (ℕ ↪ ℕ) := ⟨Function.Embedding.refl ℕ⟩
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.matrix_linear_prop_lem_788 hU hUI ok m ι
  obtain ⟨ξ, hξ⟩ := ArtinDedekindLSeries.WittSubspaceNs408.core_arithmetic_exists_lem_342 p W D S U lam m hU hUI ok
  have hN : ∀ c : Fin (r + 1) → ℕ → ℝ≥0, ∃ η : CurveReduction p W.M,
      IsConvexMeasureEqZeroPred4 (m + 1) c → ConvexMeasureNs904.WittTeichmullerStruct S ι hφ (X := X) (U := U) ξ c η := by
    intro c
    by_cases hc : IsConvexMeasureEqZeroPred4 (m + 1) c
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · obtain ⟨η, h⟩ := ConvexMeasureNs892.convex_measure_prop_lem_1326 S ι hφ hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
      · obtain ⟨η, h⟩ := ConvexMeasureNs904.witt_subspace_prop_lem_496 S ι hφ hr hU hUI ok hξ hX hc
        exact ⟨η, fun _ => h⟩
    · exact ⟨ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ 0, fun h => absurd h hc⟩
  choose h_eq_hyp_66 val_fld_4128 using hN
  have hL := ConvexMeasureNs394.core_arithmetic_eq_lem_14764 (p := p) ι m r
  have hG : ∀ v₀ : ℤ, ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g (fun ω α => IsCardAbsSumLePred2 (m := m) ι r α ω) =
      fun ω => sumDef_528 (v₀ : ZMod (p ^ (m + 1))) (Z ω) :=
    fun v₀ => MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_lem_6604 hL (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)
  choose g hg using hG
  refine ⟨fun v₀ c => ConvexMeasureNs1422.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (ConvexMeasureNs904.matrixDetDef_14 (-(v₀ : AlgClosureLoc6 p)))
      (ConvexMeasureNs1422.hom (W.act.hom (g v₀)) (W.prop_fld_1460 (g v₀) Unit) (h_eq_hyp_66 c)), fun v₀ c hc => ?_,
    fun v₀ c h_step_hyp_40932 c' hc hc' hi => ?_⟩
  · exact ConvexMeasureNs904.convex_measure_prop_of_zmod_lem_70 S hW hU hUI IsConvexMeasureExistsPred82 hc
      (ConvexMeasureNs904.convex_measure_prop_of_measurable_zmod_lem_8 S hU.measurableSet hUI hL (hg v₀) hc (ConvexMeasureNs394.convex_measure_prop_lem_1538 S hU hUI ok ι hφ hξ hX hc (val_fld_4128 c hc)))
  · exact ConvexMeasureNs904.witt_subspace_prop_lem_424 S ι hφ hU hUI ok hξ hX hc hc' hi (val_fld_4128 c hc) (val_fld_4128 c' hc') IsConvexMeasureExistsPred82 (hg v₀) (hg h_step_hyp_40932)

end ArtinDedekindLSeries.ConvexMeasureNs188
