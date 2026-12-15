module

public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198 (F H matrixLinearDef_900 φ)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (WittSubspaceNs122 IsMvpolyPolyIdealEqZeroPred12 ConvexMeasureNs426 ConvexMeasureNs372 ConvexMeasureConeNs2 Indep)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (towerBound convexMeasureDef_312 MatrixLinearNs1134 closed_abs_mem_lem_4 convex_measure_eq_lem_3814 convex_measure_eq_zero_lem_972)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_zero_lem_892 convex_measure_prop_lem_1358 sum_mem_lem_820 sum_eq_zero_lem_60 linear_recurrence_le_lem convex_measure_eq_lem_1760)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (convex_measure_prop_of_zmod_lem_20 matrix_linear_eq_lem_3368)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime]

abbrev primeZmodDef_40 (p : ℕ) [Fact p.Prime] := ConvexMeasureNs210 (AlgebraicClosure (ZMod p))

namespace ConvexMeasureNs524

variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

theorem sum_le_of_zmod_lem_40 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (zmodDef_6 p N z s) (zmodDef_6 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (sum_eq_zero_lem_60 p _ _ _ _).trans (le_of_eq ?_)
  rw [Finset.sum_map]
  simp only [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective _]

theorem convex_measure_eq_lem_7684 (h : ∀ v ∈ N, z v = z' v) (s) : zmodDef_6 p N z s = zmodDef_6 p N z' s := by
  refine convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  simp only [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective w, h w hw]

theorem core_arithmetic_eq_of_sum_zmod_lem {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hk : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 n n' (z v))
    (c : ℝ≥0) (s) :
    zmodDef_6 p N (fun v => z v ⊞₂ c • n) s = zmodDef_6 p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hk' : ∀ v ∈ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p),
      FilteredRingGrading.WittSubspacePointsNs4 n n' (z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) := by
    rintro _ core_arithmetic_eq_lem_15176; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    simpa [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective w] using hk w hw
  unfold zmodDef_6
  rw [sum_mem_lem_820 p _ _ _ hn hk' fun _ => c]
  simp [Finset.sum_const, Finset.card_map, nsmul_eq_mul]

end ConvexMeasureNs524

open ConvexMeasureNs524

variable {W : primeZmodDef_40 p}

theorem abs_mem_of_zmod_lem_2 (g : convexMeasureDef_312) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • zmodDef_6 p N z s = zmodDef_6 p N (fun v => g • z v) s :=
  (convex_measure_prop_lem_1358 _ _ _ _ (W.act.hom g) (W.prop_fld_1460 g Unit)).symm

theorem abs_mem_lem_334 (S : Set convexMeasureDef_312) : ConvexMeasureNs426 {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(closed_abs_mem_lem_4 S).1, (closed_abs_mem_lem_4 S).2, fun N z s hz g hg => by
    rw [abs_mem_of_zmod_lem_2]; exact ConvexMeasureNs524.convex_measure_eq_lem_7684 N (fun v core_arithmetic_eq_lem_15176 => hz v core_arithmetic_eq_lem_15176 g hg) s⟩

theorem card_abs_zmod_mem_lem {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureNs426 {y : W.M.F | ConvexMeasureConeNs2 Z y} :=
  abs_mem_lem_334 {g | convex_measure_eq_lem_1760 g Z = Z}

theorem card_eq_of_zmod_lem_28 [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : towerBound → Γ} {Z : towerBound → Δ} (hT : MatrixLinearNs1134 T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (c : ℝ≥0) (s) :
    zmodDef_6 p N (fun v => y v ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W T) s = zmodDef_6 p N y s ⊞₂ ((N.card : ℝ≥0) * c) • IsMvpolyPolyIdealEqZeroPred12 W T := by
  obtain ⟨B, hB, hoff⟩ := hT.core_arithmetic_ne_zero_lem_424 h
  rw [← hB.top (W := W)]
  exact ConvexMeasureNs524.core_arithmetic_eq_of_sum_zmod_lem N (WittSubspaceNs122.matrix_linear_eq_lem_3368 B) (fun v core_arithmetic_eq_lem_15176 => WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 ((hy v core_arithmetic_eq_lem_15176).IsTensorLiouvilleLtPred hoff)) c s

theorem ConvexMeasureNs524.tendsto_abs_eq_lem_8 (g : ℕ → convexMeasureDef_312) :
    ConvexMeasureNs372 {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h => ?_, fun x x' y y' hx hy => ?_, ?_, fun N z z' s h => ?_⟩
  · simpa only [Set.mem_ofPred_eq, convex_measure_eq_zero_lem_972] using tendsto_const_nhds
  · simp only [Set.mem_ofPred_eq, smul_comm _ c x] at h ⊢
    exact ((CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [Set.mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hx.add hy)
    rw [convex_measure_eq_lem_3814]; exact CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _
  · refine isClosed_of_closure_subset fun q hq => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨q', hq', hd⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    linarith [hd.1, hd.2, hK n hn]
  · simp only [Set.mem_ofPred_eq] at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_finsetSum N fun v core_arithmetic_eq_lem_15176 => tendsto_iff_dist_tendsto_zero.1 (h v core_arithmetic_eq_lem_15176))
    rw [abs_mem_of_zmod_lem_2]; exact ConvexMeasureNs524.sum_le_of_zmod_lem_40 N _ _ s

namespace ConvexMeasureNs198
open _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198

variable (B : ConvexMeasureNs198 p W.M) (g : convexMeasureDef_312)

theorem convex_measure_prop_lem_842 (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S :=
  (W.prop_fld_1460 g ι _).trans (B.matrixLinearDef_900 ι S)

def move : ConvexMeasureNs198 p W.M := { B with φ := (W.act.hom g).comp B.φ, matrixLinearDef_900 := B.convex_measure_prop_lem_842 g }

theorem convex_measure_eq_lem_6484 (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold ConvexMeasureNs198.F; split_ifs; exacts [rfl, (convex_measure_eq_zero_lem_972 g).symm]

theorem convex_measure_eq_lem_2322 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold ConvexMeasureNs198.H; split_ifs; exacts [rfl, (convex_measure_eq_zero_lem_972 g).symm]

end ConvexMeasureNs198

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
