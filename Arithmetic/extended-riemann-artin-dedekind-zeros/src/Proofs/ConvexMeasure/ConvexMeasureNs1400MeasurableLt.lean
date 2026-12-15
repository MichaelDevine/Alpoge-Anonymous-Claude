module

public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2
import Proofs.ConvexMeasure.ConvexMeasureNs450ZmodMem34
import Proofs.ConvexMeasure.MatrixLinearNs370PrimeZmod40Part2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs1400
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.IsSaturated

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem measurable_lt_lem (hf : CoreArithmeticNs2290 p n ϖ f) : AnalyticZeroFree.ConvexMeasureNs1910 n (propIndicator f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold propIndicator
    exact Measurable.ite (measurableSet_lt measurable_const hf.measurable) measurable_const measurable_const
  · unfold propIndicator
    split_ifs <;> simp
  · unfold propIndicator
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := hf.le μ
    simp only [propIndicator, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem combinatorics_graph_eq_lem_3096 {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem convex_measure_eq_lem_5368 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • zmodDef_272 c f) i = (t * (c i : ℝ≥0)) • propIndicator f := by
  funext j μ
  simp [zmodDef_272, nsmul_eq_mul, mul_assoc]

private theorem convex_measure_prop_lem_1000 (hf : CoreArithmeticNs2290 p n ϖ f) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    IsConvexMeasureEqPred56 n (t • zmodDef_272 c f) := fun i => by
  rw [convex_measure_eq_lem_5368]
  exact combinatorics_graph_eq_lem_3096 (measurable_lt_lem hf) _

private theorem convex_measure_le_lem_2798 {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • zmodDef_272 c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [convex_measure_eq_lem_5368]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold propIndicator
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private theorem convex_measure_eq_lem_444 (t : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    AnalyticZeroFree.Cone.mass_2 p n (t • a) = t * AnalyticZeroFree.Cone.mass_2 p n a := by
  unfold AnalyticZeroFree.Cone.mass_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold primeIntegralPrimeDef_2 AnalyticZeroFree.core_arithmetic_prop_lem_2
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p <;> simp [h]

private theorem sum_eq_lem_1760 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    sumPrimeDef_8 p n (t • zmodDef_272 c f) = t * (∑ i, (c i : ℝ)) * AnalyticZeroFree.Cone.mass_2 p n (propIndicator f) := by
  unfold sumPrimeDef_8
  simp only [convex_measure_eq_lem_5368, convex_measure_eq_lem_444, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem sum_mem_lem_1878 (q : ℕ) : (∑ i : Fin (q + 1), ((q - (i : ℕ) : ℕ) : ℝ)) * 2 = q * (q + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((q - i : ℕ) : ℝ)) (q + 1)]
  have h₁ : ∑ i ∈ Finset.range (q + 1), (q - i : ℕ) = ∑ i ∈ Finset.range (q + 1), i := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    omega
  have h₂ := Finset.sum_range_id_mul_two (q + 1)
  rw [Nat.add_sub_cancel] at h₂
  rw [← Nat.cast_sum, h₁]
  exact_mod_cast (h₂.trans (Nat.mul_comm _ _))

private def zmodZmodDef_234 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := sumDef_528 s x
  invFun x := sumDef_528 (-s) x
  left_inv x := by simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, neg_add_cancel, matrix_ne_lem_16, Matrix.one_mulVec]
  right_inv x := by simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, add_neg_cancel, matrix_ne_lem_16, Matrix.one_mulVec]

private theorem sum_eq_of_zmod_lem_30 {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 n (A α)) {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A E) (IsMvpolyPolyIdealEqZeroPred12 W E) = ∑ α, AnalyticZeroFree.Cone.mass_2 p n (A α) := by
  classical
  have h_eq_hyp_4118 : ∀ α, MatrixLinearNs1134 fun ω => E ω α := fun α => ((convex_measure_iff_lem_316 (E := fun α ω => E ω α)).1 hE).1 α
  have h_step_hyp_46074 : ∀ α, IsConvexMeasureEqPred184 (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have h_sum_hyp_258 : ∀ α, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α) = AnalyticZeroFree.Cone.mass_2 p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := AnalyticZeroFree.Cone.core_arithmetic_exists_lem_244 hE (h_eq_hyp_4118 α) (h_step_hyp_46074 α)
    rw [convex_measure_eq_lem_5488 h₂ h₁]
    exact AnalyticZeroFree.Cone.convex_measure_eq_lem_1614 S (hA α) (h_eq_hyp_4118 α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, ConvexMeasureConeNs2 E (AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α) :=
    fun α _ => ((AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (hA α)).eqv.polynomial_rings_exists_lem (h_eq_hyp_4118 α)).mono (h_step_hyp_46074 α)
  have h := (AnalyticZeroFree.Cone.convex_measure_eq_lem_894 hE (fun α => AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α) _ hfix).2
  rw [convex_measure_eq_lem_500]
  show tensorLiouvilleDef_126 _ (core_arithmetic_prop_lem_1546 Finset.univ fun α => AnalyticZeroFree.primeZmodDef_20 S n (A α) fun ω => E ω α) = _
  rw [core_arithmetic_prop_lem_1546, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => h_sum_hyp_258 α

private theorem convex_measure_prop_of_zmod_lem_230 {q : ℕ} {a : AbsAbsStruct q} (ha : IsConvexMeasureEqPred56 n a) {Z : towerBound → Fin (q + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (u : Node2) : ConvexMeasureConeNs2 Z (IsAbsZmodPropPred8 S n a Z u) := by
  cases u with
  | none => exact AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S (fun i => ha _) IsConvexMeasureExistsPred82
  | some w =>
    exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S ha (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)).mono fun ω ω' h => by simp only [h]

private theorem convex_measure_eq_of_zmod_lem_566 {q : ℕ} {a : AbsAbsStruct q} (ha : IsConvexMeasureEqPred56 n a) {Z : towerBound → Fin (q + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (u : Node2) : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n a Z u) (IsMvpolyPolyIdealEqZeroPred12 W Z) = sumPrimeDef_8 p n a := by
  cases u with
  | none =>
    show tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (a ∘ Fin.rev) Z) (IsMvpolyPolyIdealEqZeroPred12 W Z) = _
    rw [sum_eq_of_zmod_lem_30 S (A := a ∘ Fin.rev) (fun i => ha _) IsConvexMeasureExistsPred82, sumPrimeDef_8]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
  | some w =>
    show tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a fun ω => sumDef_528 (w : ZMod (p ^ n)) (Z ω)) (IsMvpolyPolyIdealEqZeroPred12 W Z) = _
    have hF : IsMvpolyPolyIdealEqZeroPred12 W Z = IsMvpolyPolyIdealEqZeroPred12 W fun ω => sumDef_528 (w : ZMod (p ^ n)) (Z ω) :=
      convex_measure_eq_lem_5488 (fun ω ω' h => (zmodZmodDef_234 (q := q) (w : ZMod (p ^ n))).injective h) fun ω ω' h => by simp only [h]
    rw [hF, sum_eq_of_zmod_lem_30 S ha (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _), sumPrimeDef_8]

private theorem sum_mem_of_zmod_lem_50 {Γ : Type} [Fintype Γ] {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) (hz : ∀ v ∈ N, ConvexMeasureConeNs2 Z (z v)) (s : OnePoint (ZMod p)) :
    tensorLiouvilleDef_126 (zmodDef_6 p N z s) (IsMvpolyPolyIdealEqZeroPred12 W Z) = ∑ v ∈ N, tensorLiouvilleDef_126 (z v) (IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 IsConvexMeasureExistsPred82
  have complex_analytic_eq_lem_858 : FilteredRingGrading.ConvexMeasureShiftNs (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) := by
    rw [← hB.top]
    exact WittSubspaceNs122.matrix_linear_eq_lem_3368 B
  have h_witt_le_hyp : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) (z v) := fun v core_arithmetic_eq_lem_15176 => by
    rw [← hB.top]
    exact WittSubspaceNs122.convex_measure_eq_lem_4804 ((hz v core_arithmetic_eq_lem_15176).on (le_of_eq hB.symm))
  have coreArithmeticDef_1500 : ∀ v ∈ N, ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) (z v) := fun v core_arithmetic_eq_lem_15176 =>
    (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 complex_analytic_eq_lem_858).1 (h_witt_le_hyp v core_arithmetic_eq_lem_15176)
  have h_step_hyp_26934 : ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W Z) (B.mvpoly_poly_eq_lem_14 W) (zmodDef_6 p N z s) := ConvexMeasureNs450.convex_measure_prop_lem_1720 N s complex_analytic_eq_lem_858 coreArithmeticDef_1500
  have e₀ := (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 complex_analytic_eq_lem_858 _).1 ((FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_44 complex_analytic_eq_lem_858).2 h_step_hyp_26934)
  have e₁ : ∀ v ∈ N, tensorLiouvilleDef_126 (z v) (IsMvpolyPolyIdealEqZeroPred12 W Z) + tensorLiouvilleDef_126 (z v) (B.mvpoly_poly_eq_lem_14 W) = 0 := fun v core_arithmetic_eq_lem_15176 =>
    (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 complex_analytic_eq_lem_858 _).1 (h_witt_le_hyp v core_arithmetic_eq_lem_15176)
  have h₁ := ConvexMeasureNs450.sum_eq_zero_lem_144 N (z := z) s (IsMvpolyPolyIdealEqZeroPred12 W Z)
  have h₂ := ConvexMeasureNs450.sum_eq_zero_lem_144 N (z := z) s (B.mvpoly_poly_eq_lem_14 W)
  have hs : ∑ v ∈ N, tensorLiouvilleDef_126 (z v) (B.mvpoly_poly_eq_lem_14 W) = -∑ v ∈ N, tensorLiouvilleDef_126 (z v) (IsMvpolyPolyIdealEqZeroPred12 W Z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by linarith [e₁ v core_arithmetic_eq_lem_15176]
  linarith

private theorem sum_mem_of_zmod_lem_20 {Γ Δ : Type} [Fintype Δ] {T : towerBound → Δ} (hT : MatrixLinearNs1134 T) {X : towerBound → Γ} (hi : Indep T X)
    (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, ConvexMeasureConeNs2 X (y v))
    (a : OnePoint (ZMod p) → ℝ≥0) (s : OnePoint (ZMod p)) :
    zmodDef_6 p N (fun v => y v ⊞₂ a v • IsMvpolyPolyIdealEqZeroPred12 W T) s = zmodDef_6 p N y s ⊞₂ (∑ v ∈ N, a v) • IsMvpolyPolyIdealEqZeroPred12 W T := by
  obtain ⟨B, hB, hoff⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hT hi
  rw [← hB.top]
  have hk : ∀ v ∈ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p), FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) (y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective w]
    exact WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 ((hy w hw).IsTensorLiouvilleLtPred hoff)
  have h := sum_mem_lem_820 p (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (WittSubspaceNs122.matrix_linear_eq_lem_3368 B) hk
    (fun v => a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
  have hsum : ∑ v ∈ N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p), a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) = ∑ v ∈ N, a v := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun w _ => by rw [Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective w]
  rw [hsum] at h
  exact h

private theorem convex_measure_eq_of_zmod_lem_224 {q : ℕ} {a : AbsAbsStruct q} (ha : IsConvexMeasureEqPred56 n a) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, a i 0 μ ≤ ϱ)
    {E E' : towerBound → Fin (q + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (u : Node2) :
    IsAbsZmodPropPred8 S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' = IsAbsZmodPropPred8 S n a E u ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' := by
  cases u with
  | none => exact AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 S (fun i => ha _) (fun i μ hμ => h_lt_hyp_82 _ μ hμ) E E' hE
  | some w =>
    have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω)) fun ω => sumDef_528 (w : ZMod (p ^ n)) (E' ω)) :=
      CombinatoricsGraphVarNs.combinatorics_graph_prop_lem_866 hE (convex_measure_eq_lem_4216 (zmodZmodDef_234 (q := q) (w : ZMod (p ^ n))))
        (convex_measure_eq_lem_4216 (zmodZmodDef_234 (q := q) (w : ZMod (p ^ n))))
    have hL := AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 S ha h_lt_hyp_82 _ _ hU
    have hF : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E' ω)) = IsMvpolyPolyIdealEqZeroPred12 W E' :=
      convex_measure_eq_lem_5488 (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (zmodZmodDef_234 (q := q) (w : ZMod (p ^ n))).injective h
    have matrix_linear_le_lem_250 : (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω) + sumDef_528 (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E'
    rw [matrix_linear_le_lem_250, ← hF]
    exact hL

private theorem convex_measure_eq_of_zmod_lem_294 {q : ℕ} {a : AbsAbsStruct q} (ha : IsConvexMeasureEqPred56 n a) (g : convexMeasureDef_312) {E : towerBound → Fin (q + 1) → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 E) (u : Node2) : g • IsAbsZmodPropPred8 S n a E u = IsAbsZmodPropPred8 S n a (convex_measure_eq_lem_1760 g E) u := by
  cases u with
  | none => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S (fun i => ha _)).eqv g E hE
  | some w => exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S ha).eqv g _ (MatrixLinearNs532.zmod_eq_lem_1144 hE _)

private theorem convex_measure_ne_lem_102 : Node2.IsSubmoduleIffPred p (some (-1)) ≠ Node2.IsSubmoduleIffPred p (some (-2)) ∧
    Node2.IsSubmoduleIffPred p (some (-1)) ≠ Node2.IsSubmoduleIffPred p none ∧ Node2.IsSubmoduleIffPred p (some (-2)) ≠ Node2.IsSubmoduleIffPred p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sum_mem_lem_578 {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ primeDef_168 p, φ v = φ (Node2.IsSubmoduleIffPred p (some (-1))) + φ (Node2.IsSubmoduleIffPred p (some (-2))) + φ (Node2.IsSubmoduleIffPred p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := convex_measure_ne_lem_102 (p := p)
  unfold primeDef_168
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem convex_measure_eq_of_zmod_lem_556 {q : ℕ} (t₁ t₂ t₃ : AbsAbsStruct q) (Z : towerBound → Fin (q + 1) → ZMod (p ^ n)) :
    primeDef_210 S n t₁ t₂ t₃ Z (Node2.IsSubmoduleIffPred p (some (-1))) = IsAbsZmodPropPred8 S n t₁ Z (some (-1)) ∧
    primeDef_210 S n t₁ t₂ t₃ Z (Node2.IsSubmoduleIffPred p (some (-2))) = IsAbsZmodPropPred8 S n t₂ Z (some (-2)) ∧
    primeDef_210 S n t₁ t₂ t₃ Z (Node2.IsSubmoduleIffPred p none) = IsAbsZmodPropPred8 S n t₃ Z none := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := convex_measure_ne_lem_102 (p := p)
  refine ⟨?_, ?_, ?_⟩ <;> unfold primeDef_210
  · simp [h₁₂, h₁₃]
  · simp [h₂₃]
  · simp

private theorem convex_measure_prop_of_zmod_lem_12 {q : ℕ} {t₁ t₂ t₃ : AbsAbsStruct q} (h₁ : IsConvexMeasureEqPred56 n t₁) (h₂ : IsConvexMeasureEqPred56 n t₂) (h₃ : IsConvexMeasureEqPred56 n t₃)
    {Z : towerBound → Fin (q + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : OnePoint (ZMod p)) :
    ConvexMeasureConeNs2 Z (primeDef_210 S n t₁ t₂ t₃ Z v) := by
  unfold primeDef_210
  split_ifs
  · exact convex_measure_prop_of_zmod_lem_230 S h₃ IsConvexMeasureExistsPred82 _
  · exact convex_measure_prop_of_zmod_lem_230 S h₂ IsConvexMeasureExistsPred82 _
  · exact convex_measure_prop_of_zmod_lem_230 S h₁ IsConvexMeasureExistsPred82 _

theorem convex_measure_eq_of_zmod_lem_596 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : CoreArithmeticNs2290 p n ϖ f)
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    tensorLiouvilleDef_126 (core_arithmetic_eq_lem_134 S n ϖ r 0 f Z) (IsMvpolyPolyIdealEqZeroPred12 W Z) = 5 * r * (r + 1) * AnalyticZeroFree.Cone.mass_2 p n (propIndicator f) := by
  have hT₁ := convex_measure_prop_lem_1000 hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := convex_measure_prop_lem_1000 hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  unfold core_arithmetic_eq_lem_134
  rw [convex_measure_eq_lem_1146, sum_mem_of_zmod_lem_50 IsConvexMeasureExistsPred82 _ _ (fun v _ => convex_measure_prop_of_zmod_lem_12 S hT₁ hT₁ hT₃ IsConvexMeasureExistsPred82 v), sum_mem_lem_578]
  obtain ⟨e₁, e₂, e₃⟩ := convex_measure_eq_of_zmod_lem_556 S (ϖ • zmodDef_272 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • zmodDef_272 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • zmodDef_272 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) Z
  rw [e₁, e₂, e₃, convex_measure_eq_of_zmod_lem_566 S hT₁ IsConvexMeasureExistsPred82, convex_measure_eq_of_zmod_lem_566 S hT₁ IsConvexMeasureExistsPred82, convex_measure_eq_of_zmod_lem_566 S hT₃ IsConvexMeasureExistsPred82, sum_eq_lem_1760, sum_eq_lem_1760]
  have hs := sum_mem_lem_1878 r
  have hinv : (ϖ : ℝ)⁻¹ * (ϖ : ℝ) = 1 := inv_mul_cancel₀ (by exact_mod_cast hϖ.ne')
  simp only [NNReal.coe_inv, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, add_zero,
    ← Finset.mul_sum]
  linear_combination (5 * AnalyticZeroFree.Cone.mass_2 p n (propIndicator f)) * hs +
    (10 * (∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ)) * AnalyticZeroFree.Cone.mass_2 p n (propIndicator f)) * hinv

theorem convex_measure_prop_lem_1542 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : CoreArithmeticNs2290 p n ϖ f) :
    Eqv (core_arithmetic_eq_lem_134 S n ϖ m k f) := by
  intro g E hE
  have hT₁ := convex_measure_prop_lem_1000 hf (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := convex_measure_prop_lem_1000 hf (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold core_arithmetic_eq_lem_134
  rw [smul_comm g ϖ⁻¹, abs_mem_of_zmod_lem_2]
  refine congrArg (fun z => ϖ⁻¹ • zmodDef_6 p (primeDef_168 p) z (Node2.IsSubmoduleIffPred p (some 0))) (funext fun v => ?_)
  unfold primeDef_210
  split_ifs
  · exact convex_measure_eq_of_zmod_lem_294 S hT₃ g hE _
  · exact convex_measure_eq_of_zmod_lem_294 S hT₁ g hE _
  · exact convex_measure_eq_of_zmod_lem_294 S hT₁ g hE _

theorem convex_measure_eq_lem_4438 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : CoreArithmeticNs2290 p n ϖ f) :
    IsConvexMeasureLePred118 0 (core_arithmetic_eq_lem_134 S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W Z := by
  classical
  intro E E' hE
  have hT₁ := convex_measure_prop_lem_1000 hf (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) ϖ
  have hT₃ := convex_measure_prop_lem_1000 hf (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (ϖ • zmodDef_272 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((3 * r : ℕ) : ℝ≥0) := fun i μ _ => convex_measure_le_lem_2798 _ _ (fun i => by omega) ϖ i μ
  have h_ideal_exists_hyp : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (ϖ • zmodDef_272 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => convex_measure_le_lem_2798 _ _ (fun i => by omega) ϖ i μ
  have hS : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') := CombinatoricsGraphVarNs.convex_measure_eq_lem_792 hE
  have hT : MatrixLinearNs1134 E' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (ConvexMeasureNs344.convex_measure_eq_lem_6820 hS).symm
  have hi₀ : Indep E' E := (ConvexMeasureNs344.convex_measure_eq_lem_6820 hE).symm
  have hu₁ : MatrixLinearNs1134 fun ω => E ω + E' ω := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hS
  have h_ne_zero_hyp_810 : MatrixLinearNs1134 E := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := convex_measure_ne_lem_102 (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = Node2.IsSubmoduleIffPred p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((3 * r : ℕ) : ℝ≥0)
  let L := primeDef_210 S n (ϖ • zmodDef_272 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • zmodDef_272 (fun i : Fin (r + 1) => 3 * (r - (i : ℕ))) f)
    (ϖ • zmodDef_272 (fun i : Fin (r + 1) => 4 * (r - (i : ℕ) + 0)) f)
  have val_fld_5684 : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • IsMvpolyPolyIdealEqZeroPred12 W E' = L E v ⊞₂ c v • IsMvpolyPolyIdealEqZeroPred12 W E' := by
    intro v
    dsimp only [L, c]
    unfold primeDef_210
    split_ifs
    · exact convex_measure_eq_of_zmod_lem_224 S hT₃ h_ideal_exists_hyp hE _
    · exact convex_measure_eq_of_zmod_lem_224 S hT₁ hb₁ hE _
    · exact convex_measure_eq_of_zmod_lem_224 S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ primeDef_168 p, c v = ϖ * ((10 * r : ℕ) : ℝ≥0) := by
    rw [sum_mem_lem_578]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := sum_mem_of_zmod_lem_20 hT hi₁ (primeDef_168 p) (L fun ω => E ω + E' ω)
    (fun v _ => convex_measure_prop_of_zmod_lem_12 S hT₁ hT₁ hT₃ hu₁ v) c (Node2.IsSubmoduleIffPred p (some 0))
  have k₀ := sum_mem_of_zmod_lem_20 hT hi₀ (primeDef_168 p) (L E) (fun v _ => convex_measure_prop_of_zmod_lem_12 S hT₁ hT₁ hT₃ h_ne_zero_hyp_810 v) c
    (Node2.IsSubmoduleIffPred p (some 0))
  rw [hsum] at k₁ k₀
  have key : zmodDef_6 p (primeDef_168 p) (L fun ω => E ω + E' ω) (Node2.IsSubmoduleIffPred p (some 0)) ⊞₂
      (ϖ * ((10 * r : ℕ) : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 W E' =
      zmodDef_6 p (primeDef_168 p) (L E) (Node2.IsSubmoduleIffPred p (some 0)) ⊞₂ (ϖ * ((10 * r : ℕ) : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => zmodDef_6 p (primeDef_168 p) z (Node2.IsSubmoduleIffPred p (some 0))) (funext val_fld_5684)
  have hF : ((10 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E' = ϖ⁻¹ • ((ϖ * ((10 * r : ℕ) : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • zmodDef_6 p (primeDef_168 p) (L fun ω => E ω + E' ω) (Node2.IsSubmoduleIffPred p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E') (ϖ⁻¹ • zmodDef_6 p (primeDef_168 p) (L E) (Node2.IsSubmoduleIffPred p (some 0)) ⊞₂
      ((10 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E') ≤ 0
  rw [hF, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, key, dist_self]

end ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs1400
