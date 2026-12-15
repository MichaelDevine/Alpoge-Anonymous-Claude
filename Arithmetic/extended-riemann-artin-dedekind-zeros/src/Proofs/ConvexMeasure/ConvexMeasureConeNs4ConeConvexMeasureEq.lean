module

public import Proofs.ConvexMeasure.ConePrimeZmodLt
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticLePart2
import Proofs.CoreArithmetic.IsSaturatedCoreArithmeticEq
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated.ConvexMeasureConeNs4
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

private theorem convex_measure_eq_lem_6340 (x : X) : norm_integral_eq_of_measurable_lem x ^ 2 = tensorLiouvilleDef_126 x x := by
  unfold tensorLiouvilleDef_126; rw [dist_self]; ring

private theorem convex_measure_le_lem_2462 (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := by
  unfold tensorLiouvilleDef_126; rw [dist_comm]; ring

private theorem convex_measure_le_lem_2806 (u v w : X) : dist (u ⊞₂ w) (v ⊞₂ w) ≤ dist u v := by
  have := convex_measure_eq_lem_7224 u w v w; rw [dist_self] at this; linarith

private theorem convex_measure_le_lem_2114 (u v w : X) : dist (w ⊞₂ u) (w ⊞₂ v) ≤ dist u v := by
  have := convex_measure_eq_lem_7224 w u w v; rw [dist_self] at this; linarith

private theorem convex_measure_le_lem_2790 (a : ℝ≥0) (x : X) : norm_integral_eq_of_measurable_lem (a • x) ^ 2 = (a : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem x ^ 2 := by
  rw [convex_measure_eq_lem_6340, convex_measure_eq_lem_6340, convex_measure_le_lem_1476]; ring

private theorem convex_measure_le_lem_2036 (a : ℝ≥0) (x : X) : norm_integral_eq_of_measurable_lem (a • x) ≤ a * norm_integral_eq_of_measurable_lem x := by
  have h := convex_measure_le_lem_2790 a x
  have h1 := convex_measure_eq_zero_lem_728 (a • x)
  have h2 : 0 ≤ (a : ℝ) * norm_integral_eq_of_measurable_lem x := mul_nonneg a.2 (convex_measure_eq_zero_lem_728 x)
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem (a • x) - a * norm_integral_eq_of_measurable_lem x), sq_nonneg (norm_integral_eq_of_measurable_lem (a • x) + a * norm_integral_eq_of_measurable_lem x)]

private theorem convex_measure_le_lem_1488 (x y : X) : dist x y ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  unfold norm_integral_eq_of_measurable_lem; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]

end Cone

section ArtinGaloisNs2458
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ : Type}

private theorem convex_measure_eq_lem_4192 {B : WittSubspaceNs122} {Z : towerBound → Γ} {α β : W.M.F} (hα : CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) α)
    (hβ : CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) β) (hαβ : CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) (α ⊞₂ β)) :
    tensorLiouvilleDef_126 (α ⊞₂ β) (IsMvpolyPolyIdealEqZeroPred12 W Z) = tensorLiouvilleDef_126 α (IsMvpolyPolyIdealEqZeroPred12 W Z) + tensorLiouvilleDef_126 β (IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  have h1 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W Z) α β
  have h2 := convex_measure_le_lem_3684 (B.mvpoly_poly_eq_lem_14 W) α β
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hα hβ hαβ
  rw [convex_measure_le_lem_2462 (IsMvpolyPolyIdealEqZeroPred12 W Z) α, convex_measure_le_lem_2462 (IsMvpolyPolyIdealEqZeroPred12 W Z) β, convex_measure_le_lem_2462 (IsMvpolyPolyIdealEqZeroPred12 W Z) (α ⊞₂ β)] at h1
  rw [convex_measure_le_lem_2462 (B.mvpoly_poly_eq_lem_14 W) α, convex_measure_le_lem_2462 (B.mvpoly_poly_eq_lem_14 W) β, convex_measure_le_lem_2462 (B.mvpoly_poly_eq_lem_14 W) (α ⊞₂ β)] at h2
  linarith

private theorem convex_measure_eq_lem_7566 {Z : towerBound → Γ} {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) (t : ℝ≥0) : ConvexMeasureConeNs2 Z (t • y) :=
  fun g hg => by rw [smul_comm, hy g hg]

private theorem convex_measure_eq_lem_5602 {B : WittSubspaceNs122} {Z : towerBound → Γ} (hB : B.Is Z) (IsConvexMeasureExistsPred82 : Loc Z) {α β : W.M.F}
    (hα : CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) α) (hβ : CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) β) (t : ℝ≥0) :
    (α ⊞₂ β) ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W Z = α ⊞₂ (β ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  set F := IsMvpolyPolyIdealEqZeroPred12 W Z
  have hF : CoreArithmeticNs3666.ConvexMeasureNs1122 F (B.mvpoly_poly_eq_lem_14 W) F := IsSaturated.core_arithmetic_prop_lem_3170 hB (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82)
  have hαβ := IsSaturated.core_arithmetic_le_lem_3628 hB IsConvexMeasureExistsPred82 hα hβ
  have h_eq_hyp_298 : CoreArithmeticNs3666.ConvexMeasureNs1122 F (B.mvpoly_poly_eq_lem_14 W) (β ⊞₂ t • F) := IsSaturated.core_arithmetic_le_lem_3628 hB IsConvexMeasureExistsPred82 hβ (IsSaturated.core_arithmetic_prop_lem_3170 hB (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82) t))
  have e1 := convex_measure_eq_lem_4192 hα hβ hαβ
  have idealDef_218 : norm_integral_eq_of_measurable_lem ((α ⊞₂ β) ⊞₂ t • F) ^ 2 = norm_integral_eq_of_measurable_lem α ^ 2 + norm_integral_eq_of_measurable_lem β ^ 2 + 2 * tensorLiouvilleDef_126 α β + (t : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem F ^ 2 +
      2 * t * (tensorLiouvilleDef_126 α F + tensorLiouvilleDef_126 β F) := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_2790, convex_measure_eq_lem_5064, e1]; ring
  have nR : norm_integral_eq_of_measurable_lem (α ⊞₂ (β ⊞₂ t • F)) ^ 2 = norm_integral_eq_of_measurable_lem α ^ 2 + norm_integral_eq_of_measurable_lem β ^ 2 + 2 * tensorLiouvilleDef_126 α β + (t : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem F ^ 2 +
      2 * t * (tensorLiouvilleDef_126 α F + tensorLiouvilleDef_126 β F) := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_2790, convex_measure_eq_lem_5064, IsSaturated.core_arithmetic_eq_lem_22804 hB IsConvexMeasureExistsPred82 hα hβ t]; ring
  have p1 : tensorLiouvilleDef_126 ((α ⊞₂ β) ⊞₂ t • F) α = norm_integral_eq_of_measurable_lem α ^ 2 + tensorLiouvilleDef_126 α β + t * tensorLiouvilleDef_126 α F := by
    rw [convex_measure_le_lem_2462, IsSaturated.core_arithmetic_eq_lem_22804 hB IsConvexMeasureExistsPred82 hα hαβ t, CoreArithmeticNs2318.convex_measure_eq_lem_2582]
  have p2 : tensorLiouvilleDef_126 ((α ⊞₂ β) ⊞₂ t • F) (β ⊞₂ t • F) =
      norm_integral_eq_of_measurable_lem β ^ 2 + tensorLiouvilleDef_126 α β + t * (tensorLiouvilleDef_126 α F + tensorLiouvilleDef_126 β F) + t * (tensorLiouvilleDef_126 β F + t * norm_integral_eq_of_measurable_lem F ^ 2) := by
    have polynomial_rings_le_lem_1128 : tensorLiouvilleDef_126 (α ⊞₂ β) β = norm_integral_eq_of_measurable_lem β ^ 2 + tensorLiouvilleDef_126 α β := by
      rw [convex_measure_le_lem_2462, convex_measure_eq_lem_5090, CoreArithmeticNs2318.convex_measure_eq_lem_2582, convex_measure_le_lem_2462 β α]
    rw [convex_measure_le_lem_2462, IsSaturated.core_arithmetic_eq_lem_22804 hB IsConvexMeasureExistsPred82 h_eq_hyp_298 hαβ t, convex_measure_le_lem_2462 (β ⊞₂ t • F) (α ⊞₂ β), IsSaturated.core_arithmetic_eq_lem_22804 hB IsConvexMeasureExistsPred82 hαβ hβ t,
      polynomial_rings_le_lem_1128, e1, convex_measure_le_lem_2462 (β ⊞₂ t • F) F, IsSaturated.core_arithmetic_eq_lem_22804 hB IsConvexMeasureExistsPred82 hF hβ t, convex_measure_le_lem_2462 F β, ← convex_measure_eq_lem_6340 F]
  exact CoreArithmeticNs2318.core_arithmetic_eq_lem_3116 (le_of_eq (by rw [idealDef_218, nR])) (le_of_eq (by rw [nR, p1, p2]; ring))

end ArtinGaloisNs2458

section Vars

private theorem core_arithmetic_eq_of_surj_lem_8 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) (f : Γ → Δ) (g : Δ → Γ)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : MatrixLinearNs1134 fun ω => f (E ω) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h ⟨f, g, hgf, hfg⟩

end Vars

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_mem_lem_478 (g : convexMeasureDef_312) (x : W.M.F) : norm_integral_eq_of_measurable_lem (g • x) = norm_integral_eq_of_measurable_lem x := by
  unfold norm_integral_eq_of_measurable_lem
  calc dist (g • x) 0 = dist (g • x) (g • (0 : W.M.F)) := by rw [convex_measure_eq_zero_lem_972]
    _ = dist x 0 := _root_.dist_smul g x 0

theorem convex_measure_prop_of_zmod_lem_284 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (b α))
    {K : ℝ≥0} (h_step_hyp_50392 : ∀ α i, ∀ μ ∈ matrix_linear_eq_lem_80 p, b α i μ ≤ K) {h : (towerBound → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : IsConvexMeasureLePred118 δ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b) h) (hl₂ : IsConvexMeasureLePred118 δ h fun E => K • IsMvpolyPolyIdealEqZeroPred12 W E)
    (h₀ : ∀ E : towerBound → σ → ZMod (p ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (h E)) ≤ δ)
    {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    norm_integral_eq_of_measurable_lem (h E) ^ 2 - tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) (h E) ≤
      K * (tensorLiouvilleDef_126 (h E) (IsMvpolyPolyIdealEqZeroPred12 W E) - tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) (IsMvpolyPolyIdealEqZeroPred12 W E)) +
        9 * δ * (K * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) + norm_integral_eq_of_measurable_lem (h E) + norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b E) + δ) := by
  set q := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b
  have hq : ConvexMeasureStruct116 q := AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S hb
  obtain ⟨Z, -, -, IsConvexMeasureExistsPred82, -⟩ := disjoint_exists_lem_62 ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) ∅
  set A : towerBound → σ → ZMod (p ^ n) := fun ω => (Z ω).1
  set X : towerBound → σ → ZMod (p ^ n) := fun ω => (Z ω).2
  set L : towerBound → σ → ZMod (p ^ n) := fun ω => A ω + X ω
  set A' : towerBound → σ → ZMod (p ^ n) := fun ω => -A ω with h_step_hyp_33168
  have h_log_hyp_334 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) := IsConvexMeasureExistsPred82
  have h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A) :=
    core_arithmetic_eq_of_surj_lem_8 h_log_hyp_334 (fun c => (c.2, c.1)) (fun c => (c.2, c.1)) (fun _ => rfl) (fun _ => rfl)
  have h_le_hyp_13994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L X) :=
    core_arithmetic_eq_of_surj_lem_8 h_log_hyp_334 (fun c => (c.1 + c.2, c.2)) (fun c => (c.1 - c.2, c.2)) (fun c => by simp) (fun c => by simp)
  have h_step_hyp_32002 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A' L) :=
    core_arithmetic_eq_of_surj_lem_8 h_log_hyp_334 (fun c => (-c.1, c.1 + c.2)) (fun c => (-c.1, c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have h_le_hyp_11758 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A L) :=
    core_arithmetic_eq_of_surj_lem_8 h_log_hyp_334 (fun c => (c.1, c.1 + c.2)) (fun c => (c.1, -c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have core_arithmetic_mem_lem_1174 : MatrixLinearNs1134 A := (convex_measure_iff_lem_102.mp h_log_hyp_334).1
  have h_step_hyp_17554 : MatrixLinearNs1134 X := (convex_measure_iff_lem_102.mp h_log_hyp_334).2.1
  have h_step_hyp_62058 : MatrixLinearNs1134 L := (convex_measure_iff_lem_102.mp h_le_hyp_13994).1
  have h_eq_hyp_3112 : MatrixLinearNs1134 A' := (convex_measure_iff_lem_102.mp h_step_hyp_32002).1
  have h_step_hyp_37066 : Indep L X := (convex_measure_iff_lem_102.mp h_le_hyp_13994).2.2
  have h_step_hyp_26370 : Indep L A' := (convex_measure_iff_lem_102.mp h_step_hyp_32002).2.2.symm
  have h_step_hyp_1506 : Indep A L := (convex_measure_iff_lem_102.mp h_le_hyp_11758).2.2
  have h_step_hyp_756 : IsConvexMeasureEqPred184 A' A := fun ω ω' e => by simp only [h_step_hyp_33168, e]
  have h_step_hyp_63130 : IsConvexMeasureEqPred184 A A' := fun ω ω' e => by simpa [h_step_hyp_33168] using e
  have h_mem_hyp_3406 : IsMvpolyPolyIdealEqZeroPred12 W A = IsMvpolyPolyIdealEqZeroPred12 W A' := convex_measure_eq_lem_5488 h_step_hyp_63130 h_step_hyp_756
  have h_step_hyp_29044 : ConvexMeasureConeNs2 L (q L) := hq.eqv.polynomial_rings_exists_lem h_step_hyp_62058
  have h_step_hyp_34074 : ConvexMeasureConeNs14 (q L) := hq.coreArithmeticDef_824 L h_step_hyp_62058
  have h_step_hyp_63436 : ConvexMeasureConeNs2 L (h L) := hh.polynomial_rings_exists_lem h_step_hyp_62058
  have h_step_hyp_45428 : ConvexMeasureConeNs2 X (h X) := hh.polynomial_rings_exists_lem h_step_hyp_17554
  have h_step_hyp_47424 : ConvexMeasureConeNs2 A' (h A') := hh.polynomial_rings_exists_lem h_eq_hyp_3112
  have h_step_hyp_6544 : ConvexMeasureConeNs2 A' (K • IsMvpolyPolyIdealEqZeroPred12 W A) := convex_measure_eq_lem_7566 (h_mem_hyp_3406 ▸ convex_measure_eq_lem_6708 h_eq_hyp_3112.1) K
  obtain ⟨cont_mem_lem_4, hgA⟩ := ConvexMeasureNs878.convex_measure_eq_lem_6604 hE core_arithmetic_mem_lem_1174
  obtain ⟨contDef_50, h_ideal_mem_hyp_64⟩ := ConvexMeasureNs878.convex_measure_eq_lem_6604 hE h_step_hyp_62058
  obtain ⟨h_step_hyp_17902, h_exp_lt_hyp_12⟩ := ConvexMeasureNs878.convex_measure_eq_lem_6604 hE h_eq_hyp_3112
  have polynomialRingsDef_1212 : ∀ (g : convexMeasureDef_312) (E' : towerBound → σ → ZMod (p ^ n)), convex_measure_eq_lem_1760 g E = E' → q E' = g • q E :=
    fun g E' e => by rw [← e]; exact (hq.eqv g E hE).symm
  have polynomialRingsDef_930 : ∀ (g : convexMeasureDef_312) (E' : towerBound → σ → ZMod (p ^ n)), convex_measure_eq_lem_1760 g E = E' → h E' = g • h E :=
    fun g E' e => by rw [← e]; exact (hh g E hE).symm
  have zmodDef_286 : ∀ (g : convexMeasureDef_312) (E' : towerBound → σ → ZMod (p ^ n)), convex_measure_eq_lem_1760 g E = E' → IsMvpolyPolyIdealEqZeroPred12 W E' = g • IsMvpolyPolyIdealEqZeroPred12 W E :=
    fun g E' e => by rw [← e]; exact (convex_measure_eq_lem_5350 g hE.1).symm
  set complexAnalyticDef_62 := dist (q E) (K • IsMvpolyPolyIdealEqZeroPred12 W E) with h_le_hyp_4568
  have hD : dist (q A) (K • IsMvpolyPolyIdealEqZeroPred12 W A) = complexAnalyticDef_62 := by
    rw [polynomialRingsDef_1212 cont_mem_lem_4 A hgA, zmodDef_286 cont_mem_lem_4 A hgA, ← smul_comm, _root_.dist_smul]
  obtain ⟨B₁, hB₁, h_step_hyp_26656⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_step_hyp_62058 h_step_hyp_37066
  obtain ⟨B₂, hB₂, h_step_hyp_9562⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_step_hyp_62058 h_step_hyp_26370
  obtain ⟨B₃, h_not_hyp_12, h_step_hyp_38752⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 core_arithmetic_mem_lem_1174 h_step_hyp_1506
  have h_eq_hyp_3344 := IsSaturated.core_arithmetic_prop_lem_3170 hB₁ h_step_hyp_29044
  have h_eq_hyp_2974 := IsSaturated.core_arithmetic_prop_lem_594 hB₁ (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred h_step_hyp_45428 h_step_hyp_26656)
  have h_eq_hyp_6432 := IsSaturated.core_arithmetic_prop_lem_3170 hB₂ h_step_hyp_29044
  have h_deg_nat_deg_le_hyp_4 := IsSaturated.core_arithmetic_prop_lem_594 hB₂ (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred h_step_hyp_47424 h_step_hyp_9562)
  have h_eq_hyp_5900 := IsSaturated.core_arithmetic_prop_lem_3170 hB₂ h_step_hyp_63436
  have h_eq_hyp_6608 := IsSaturated.core_arithmetic_prop_lem_594 hB₂ (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred h_step_hyp_6544 h_step_hyp_9562)
  have h_eq_hyp_866 := IsSaturated.core_arithmetic_le_lem_3628 hB₂ h_step_hyp_62058.1 h_eq_hyp_6432 h_deg_nat_deg_le_hyp_4
  have h_eq_hyp_5776 := IsSaturated.core_arithmetic_le_lem_3628 hB₂ h_step_hyp_62058.1 h_eq_hyp_5900 h_eq_hyp_6608
  have h_eq_hyp_1840 := IsSaturated.core_arithmetic_prop_lem_594 h_not_hyp_12 (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred h_step_hyp_29044 h_step_hyp_38752)
  have h_eq_hyp_7614 := IsSaturated.core_arithmetic_prop_lem_3170 h_not_hyp_12 (h_step_hyp_47424.mono h_step_hyp_756)
  have h_eq_hyp_6370 := IsSaturated.core_arithmetic_prop_lem_594 h_not_hyp_12 (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred h_step_hyp_63436 h_step_hyp_38752)
  have h_eq_hyp_8522 := IsSaturated.core_arithmetic_le_lem_3628 h_not_hyp_12 core_arithmetic_mem_lem_1174.1 h_eq_hyp_1840 h_eq_hyp_7614
  have a1 : (q L ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L = q L ⊞₂ (h X ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) := convex_measure_eq_lem_5602 hB₁ h_step_hyp_62058.1 h_eq_hyp_3344 h_eq_hyp_2974 K
  have a2 : (q L ⊞₂ h A') ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L = q L ⊞₂ (h A' ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) := convex_measure_eq_lem_5602 hB₂ h_step_hyp_62058.1 h_eq_hyp_6432 h_deg_nat_deg_le_hyp_4 K
  have t1 : dist (h A' ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) (h X ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ≤ δ := by
    have e : (fun ω => A' ω + L ω) = X := funext fun ω => neg_add_cancel_left _ _
    have := hl₂ A' L h_step_hyp_32002
    rw [e] at this
    rw [dist_comm]; exact this
  have t2 : dist (q L ⊞₂ h X) (q A ⊞₂ h X) ≤ δ := hl₁ A X h_log_hyp_334
  have matrix_linear_lt_lem_352 : dist (h X ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W A) (h L ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W A) ≤ δ := by
    have e : (fun ω => X ω + A ω) = L := funext fun ω => add_comm _ _
    have := hl₂ X A h_step_hyp_31534
    rw [e] at this
    rw [dist_comm]; exact this
  set x := q L ⊞₂ h A' with hx
  set x' := h L ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W A with hx'
  have hxx' : dist x x' ≤ complexAnalyticDef_62 + 3 * δ := by
    rw [← IsSaturated.core_arithmetic_eq_lem_11208 hB₂ h_step_hyp_62058.1 h_eq_hyp_866 h_eq_hyp_5776 K]
    have s1 : dist (x ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ((q L ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ≤ δ := by
      rw [hx, a2, a1]; exact (convex_measure_le_lem_2114 _ _ _).trans t1
    have s2 : dist ((q L ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ((q A ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ≤ δ :=
      (convex_measure_le_lem_2806 _ _ _).trans t2
    have witt_subspace_eq_lem_2272 : dist ((q A ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ((K • IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ≤ complexAnalyticDef_62 :=
      (convex_measure_le_lem_2806 _ _ _).trans ((convex_measure_le_lem_2806 _ _ _).trans hD.le)
    have witt_subspace_eq_lem_3180 : dist ((K • IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) (x' ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ≤ δ := by
      rw [convex_measure_eq_lem_5090 (K • IsMvpolyPolyIdealEqZeroPred12 W A) (h X)]; exact (convex_measure_le_lem_2806 _ _ _).trans matrix_linear_lt_lem_352
    linarith [dist_triangle4 (x ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ((q L ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L)
      ((q A ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ((K • IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L),
      dist_triangle (x ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) ((K • IsMvpolyPolyIdealEqZeroPred12 W A ⊞₂ h X) ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L) (x' ⊞₂ K • IsMvpolyPolyIdealEqZeroPred12 W L)]
  have IsCombinatoricsGraphLePred60 : norm_integral_eq_of_measurable_lem x ^ 2 = norm_integral_eq_of_measurable_lem (q E) ^ 2 + norm_integral_eq_of_measurable_lem (h E) ^ 2 := by
    have := (CombinatoricsGraphVarNs.convex_measure_eq_lem_2958 h_step_hyp_26370 h_step_hyp_34074 h_step_hyp_29044 h_step_hyp_47424 h_step_hyp_47424 1 1).1
    rw [one_smul] at this
    rw [convex_measure_eq_lem_6340, this, ← convex_measure_eq_lem_6340 (h A'), polynomialRingsDef_1212 contDef_50 L h_ideal_mem_hyp_64, polynomialRingsDef_930 h_step_hyp_17902 A' h_exp_lt_hyp_12, convex_measure_mem_lem_478, convex_measure_mem_lem_478]; push_cast; ring
  have h_step_hyp_55462 : norm_integral_eq_of_measurable_lem x' ^ 2 = norm_integral_eq_of_measurable_lem (h E) ^ 2 + (K : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) ^ 2 := by
    have z : tensorLiouvilleDef_126 (h L) (IsMvpolyPolyIdealEqZeroPred12 W A) = 0 := (convex_measure_eq_zero_lem_106 h_step_hyp_1506.symm h_step_hyp_63436).2
    rw [hx', convex_measure_le_lem_3988, convex_measure_le_lem_2790, convex_measure_eq_lem_5064, z, polynomialRingsDef_930 contDef_50 L h_ideal_mem_hyp_64, zmodDef_286 cont_mem_lem_4 A hgA, convex_measure_mem_lem_478, convex_measure_mem_lem_478]; ring
  have IsMatrixLinearLePred76 : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W A) = tensorLiouvilleDef_126 (h E) (IsMvpolyPolyIdealEqZeroPred12 W E) := by
    rw [hx, CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_step_hyp_26370 h_step_hyp_34074 h_step_hyp_29044 h_step_hyp_47424 (h_mem_hyp_3406 ▸ convex_measure_eq_lem_6708 h_eq_hyp_3112.1), polynomialRingsDef_930 h_step_hyp_17902 A' h_exp_lt_hyp_12, h_mem_hyp_3406,
      zmodDef_286 h_step_hyp_17902 A' h_exp_lt_hyp_12, convex_measure_eq_lem_3466]
  have h_step_hyp_32712 : tensorLiouvilleDef_126 x x' = tensorLiouvilleDef_126 x (h L) + K * tensorLiouvilleDef_126 (h E) (IsMvpolyPolyIdealEqZeroPred12 W E) := by
    rw [hx', IsSaturated.core_arithmetic_eq_lem_22804 h_not_hyp_12 core_arithmetic_mem_lem_1174.1 h_eq_hyp_8522 h_eq_hyp_6370 K, IsMatrixLinearLePred76]
  have pr : tensorLiouvilleDef_126 x (h L) ≤ tensorLiouvilleDef_126 (absDef_484 L x) (h L) :=
    (convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 (X := W.M.F) L).1 (closed_abs_eq_lem_2 L).2 x).2.2.1 (h L) h_step_hyp_63436
  have sum_mem_of_prime_lem_40 : absDef_484 L x = q L ⊞₂ absDef_564 (h A') := by
    rw [convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 L (fun _ : towerBound => ())) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 L _)
      (fun ω ω' e => by show (L ω, ()) = (L ω', ()); rw [e]),
      hx, convex_measure_eq_lem_5218 h_step_hyp_26370 (fun _ _ _ => rfl) h_step_hyp_34074 h_step_hyp_29044 h_step_hyp_47424, convex_measure_iff_lem_194]
  have hp0 : norm_integral_eq_of_measurable_lem (absDef_564 (h A')) ≤ δ := h₀ A' h_eq_hyp_3112
  have h_step_hyp_16894 : tensorLiouvilleDef_126 x (h L) ≤ tensorLiouvilleDef_126 (q E) (h E) + δ * norm_integral_eq_of_measurable_lem (h E) := by
    have s := convex_measure_le_lem_66 (h L) (q L ⊞₂ absDef_564 (h A')) (q L)
    rw [dist_comm, convex_measure_le_lem_3588] at s
    rw [sum_mem_of_prime_lem_40] at pr
    have e1 : tensorLiouvilleDef_126 (q L) (h L) = tensorLiouvilleDef_126 (q E) (h E) := by
      rw [polynomialRingsDef_1212 contDef_50 L h_ideal_mem_hyp_64, polynomialRingsDef_930 contDef_50 L h_ideal_mem_hyp_64, convex_measure_eq_lem_3466]
    have e2 : norm_integral_eq_of_measurable_lem (h L) = norm_integral_eq_of_measurable_lem (h E) := by rw [polynomialRingsDef_930 contDef_50 L h_ideal_mem_hyp_64, convex_measure_mem_lem_478]
    rw [convex_measure_le_lem_2462 (h L), convex_measure_le_lem_2462 (h L), e1, e2] at s
    nlinarith [convex_measure_eq_zero_lem_728 (h E)]
  have val_fld_5152 : complexAnalyticDef_62 ^ 2 = norm_integral_eq_of_measurable_lem (q E) ^ 2 + (K : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) ^ 2 - 2 * (K * tensorLiouvilleDef_126 (q E) (IsMvpolyPolyIdealEqZeroPred12 W E)) := by
    rw [h_le_hyp_4568, abs_le_lem_16, convex_measure_le_lem_2790, convex_measure_eq_lem_5064]
  have h_prod_le_hyp_10 : complexAnalyticDef_62 ≤ norm_integral_eq_of_measurable_lem (q E) + K * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) :=
    (convex_measure_le_lem_1488 _ _).trans (by linarith [convex_measure_le_lem_2036 K (IsMvpolyPolyIdealEqZeroPred12 W E)])
  have hD0 : 0 ≤ complexAnalyticDef_62 := dist_nonneg
  have h_diff_on_diff_hyp_6 : dist x x' ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem x' ^ 2 - 2 * tensorLiouvilleDef_126 x x' := abs_le_lem_16 x x'
  have hsq : dist x x' ^ 2 ≤ (complexAnalyticDef_62 + 3 * δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hxx' 2
  have h1 := convex_measure_eq_zero_lem_728 (q E)
  have h2 := convex_measure_eq_zero_lem_728 (h E)
  have h3 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W E)
  have hK : (0 : ℝ) ≤ K := K.2
  have h_norm_le_hyp_60 : δ * complexAnalyticDef_62 ≤ δ * (norm_integral_eq_of_measurable_lem (q E) + K * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E)) := mul_le_mul_of_nonneg_left h_prod_le_hyp_10 hδ
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end ArtinDedekindLSeries.IsSaturated.ConvexMeasureConeNs4
