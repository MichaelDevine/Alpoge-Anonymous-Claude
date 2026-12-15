module

public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime]

abbrev primeZmodDef_40 (p : ℕ) [Fact p.Prime] := ConvexMeasureNs210 (AlgebraicClosure (ZMod p))

namespace ConvexMeasureNs524
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem zmod_mem_lem_34 (v : OnePoint (ZMod p)) : Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem p v) = v :=
  Function.leftInverse_invFun (linear_recurrence_le_lem p).injective v

theorem sum_le_of_zmod_lem_40 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (zmodDef_6 p N z s) (zmodDef_6 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [zmodDef_6, Finset.sum_map, zmod_mem_lem_34] using sum_eq_zero_lem_60 p (N.map (linear_recurrence_le_lem p))
    (fun v => z (Function.invFun (linear_recurrence_le_lem p) v)) (fun v => z' (Function.invFun (linear_recurrence_le_lem p) v)) (linear_recurrence_le_lem p s)

theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ N, z v = z' v) (s) : zmodDef_6 p N z s = zmodDef_6 p N z' s :=
  dist_le_zero.1 ((sum_le_of_zmod_lem_40 N z z' s).trans_eq (Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => by rw [h v core_arithmetic_eq_lem_15176, dist_self]))

theorem core_arithmetic_eq_of_sum_zmod_lem {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v)) (c : ℝ≥0) (s) :
    zmodDef_6 p N (fun v => z v ⊞₂ c • n) s = zmodDef_6 p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have polynomial_rings_prop_lem_2038 : ∀ v ∈ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p), FilteredRingGrading.WittSubspacePointsNs4 n n' (z (Function.invFun (linear_recurrence_le_lem p) v)) := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [zmod_mem_lem_34]
    exact hk u hu
  simpa only [zmodDef_6, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    sum_mem_lem_820 p _ _ (linear_recurrence_le_lem p s) hn polynomial_rings_prop_lem_2038 fun _ => c
end ConvexMeasureNs524
open ConvexMeasureNs524

variable {W : primeZmodDef_40 p}
theorem abs_mem_of_zmod_lem_2 (g : convexMeasureDef_312) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • zmodDef_6 p N z s = zmodDef_6 p N (fun v => g • z v) s :=
  (convex_measure_prop_lem_1358 p _ _ _ (W.act.hom g) (W.prop_fld_1460 g Unit)).symm
theorem abs_mem_lem_334 (S : Set convexMeasureDef_312) : ConvexMeasureNs426 {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(closed_abs_mem_lem_4 S).1, (closed_abs_mem_lem_4 S).2, fun N z s hz g hg => by
    rw [abs_mem_of_zmod_lem_2]
    exact convex_measure_eq_lem_7684 N (fun v core_arithmetic_eq_lem_15176 => hz v core_arithmetic_eq_lem_15176 g hg) s⟩
theorem card_abs_zmod_mem_lem {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureNs426 {y : W.M.F | ConvexMeasureConeNs2 Z y} := abs_mem_lem_334 {g | convex_measure_eq_lem_1760 g Z = Z}
theorem card_eq_of_zmod_lem_28 [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : towerBound → Γ} {Z : towerBound → Δ} (hT : MatrixLinearNs1134 T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (c : ℝ≥0) (s) :
    zmodDef_6 p N (fun v => y v ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W T) s = zmodDef_6 p N y s ⊞₂ ((N.card : ℝ≥0) * c) • IsMvpolyPolyIdealEqZeroPred12 W T := by
  obtain ⟨B, hB, IsConvexMeasureExistsPred82⟩ := hT.core_arithmetic_ne_zero_lem_424 h
  rw [← hB.top]
  exact core_arithmetic_eq_of_sum_zmod_lem N B.matrix_linear_eq_lem_3368 (fun v core_arithmetic_eq_lem_15176 => WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 ((hy v core_arithmetic_eq_lem_15176).IsTensorLiouvilleLtPred IsConvexMeasureExistsPred82)) c s

theorem ConvexMeasureNs524.tendsto_abs_eq_lem_8 (g : ℕ → convexMeasureDef_312) :
    ConvexMeasureNs372 {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, convex_measure_eq_zero_lem_972] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, convex_measure_eq_lem_3814, Function.comp_def] using
      (convex_measure_le_of_cont_lem_2.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, sum_ne_zero_of_abs_lem⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 => tendsto_iff_dist_tendsto_zero.1 (h v core_arithmetic_eq_lem_15176)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [abs_mem_of_zmod_lem_2]
    exact sum_le_of_zmod_lem_40 N _ _ s

namespace ConvexMeasureNs198
variable (B : ConvexMeasureNs198 p W.M) (g : convexMeasureDef_312)
theorem convex_measure_prop_lem_842 (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S := (W.prop_fld_1460 g ι _).trans (B.matrixLinearDef_900 ι S)
def move : ConvexMeasureNs198 p W.M := { B with φ := (W.act.hom g).comp B.φ, matrixLinearDef_900 := B.convex_measure_prop_lem_842 g }
theorem convex_measure_eq_lem_6484 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (convex_measure_eq_zero_lem_972 g).symm]
theorem convex_measure_eq_lem_2322 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (convex_measure_eq_zero_lem_972 g).symm]
end ConvexMeasureNs198

end PlacedTensorLiouville.MatrixLinearNs370
