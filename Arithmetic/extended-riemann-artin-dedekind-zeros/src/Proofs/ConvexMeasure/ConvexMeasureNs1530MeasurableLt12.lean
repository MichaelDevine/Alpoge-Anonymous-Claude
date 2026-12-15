module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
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
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

section h_step_hyp_1268
open PlacedTensorLiouville.MatrixLinearNs1650

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
variable {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem measurable_lt_lem_12 (hfm : Measurable f) (matrix_eq_lem_224 : ∀ μ, f μ ≤ n) : AnalyticZeroFree.ConvexMeasureNs1910 n (IsSaturated.propIndicator f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated.propIndicator
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold IsSaturated.propIndicator
    split_ifs <;> simp
  · unfold IsSaturated.propIndicator
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := matrix_eq_lem_224 μ
    simp only [IsSaturated.propIndicator, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem convex_measure_prop_lem_588 {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · simp [hz i hi]

private theorem convex_measure_eq_lem_546 {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) (i : Fin (q + 1)) :
    (t • IsSaturated.zmodDef_272 c f) i = (t * (c i : ℝ≥0)) • IsSaturated.propIndicator f := by
  funext j μ
  simp [IsSaturated.zmodDef_272, nsmul_eq_mul, mul_assoc]

private theorem convex_measure_prop_of_measurable_lem_36 (hfm : Measurable f) (matrix_eq_lem_224 : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ) (t : ℝ≥0) :
    IsConvexMeasureEqPred56 n (t • IsSaturated.zmodDef_272 c f) := fun i => by
  rw [convex_measure_eq_lem_546]
  exact convex_measure_prop_lem_588 (measurable_lt_lem_12 hfm matrix_eq_lem_224) _

private theorem convex_measure_le_lem_2982 {q : ℕ} (c : Fin (q + 1) → ℕ) (K : ℕ) (hc : ∀ i, c i ≤ K) (t : ℝ≥0)
    (i : Fin (q + 1)) (μ : ℝ) : (t • IsSaturated.zmodDef_272 c f) i 0 μ ≤ t * (K : ℝ≥0) := by
  rw [convex_measure_eq_lem_546]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold IsSaturated.propIndicator
  split_ifs
  · simpa using (Nat.cast_le (α := ℝ≥0)).2 (hc i)
  · simp

private def zmodZmodDef_56 {q : ℕ} (s : ZMod (p ^ n)) : (Fin (q + 1) → ZMod (p ^ n)) ≃ (Fin (q + 1) → ZMod (p ^ n)) where
  toFun x := sumDef_528 s x
  invFun x := sumDef_528 (-s) x
  left_inv x := by simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, neg_add_cancel, matrix_ne_lem_16, Matrix.one_mulVec]
  right_inv x := by simp only [sumDef_528, Matrix.mulVec_mulVec, matrix_eq_lem_2174, add_neg_cancel, matrix_ne_lem_16, Matrix.one_mulVec]

private theorem convex_measure_prop_of_zmod_lem_172 {q : ℕ} {a : AbsAbsStruct q} (ha : IsConvexMeasureEqPred56 n a) {Z : towerBound → Fin (q + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (u : Node2) : ConvexMeasureConeNs2 Z (IsAbsZmodPropPred8 S n a Z u) := by
  cases u with
  | none => exact AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S (fun i => ha _) IsConvexMeasureExistsPred82
  | some w =>
    exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_2588 S ha (MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)).mono fun ω ω' h => by simp only [h]

private theorem convex_measure_eq_of_zmod_lem_54 {q : ℕ} {a : AbsAbsStruct q} (ha : IsConvexMeasureEqPred56 n a) {ϱ : ℝ≥0} (h_lt_hyp_82 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, a i 0 μ ≤ ϱ)
    {E E' : towerBound → Fin (q + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (u : Node2) :
    IsAbsZmodPropPred8 S n a (fun ω => E ω + E' ω) u ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' = IsAbsZmodPropPred8 S n a E u ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' := by
  cases u with
  | none => exact AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 S (fun i => ha _) (fun i μ hμ => h_lt_hyp_82 _ μ hμ) E E' hE
  | some w =>
    have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω)) fun ω => sumDef_528 (w : ZMod (p ^ n)) (E' ω)) :=
      CombinatoricsGraphVarNs.combinatorics_graph_prop_lem_866 hE (convex_measure_eq_lem_4216 (zmodZmodDef_56 (q := q) (w : ZMod (p ^ n))))
        (convex_measure_eq_lem_4216 (zmodZmodDef_56 (q := q) (w : ZMod (p ^ n))))
    have hL := AnalyticZeroFree.Cone.convex_measure_eq_lem_5502 S ha h_lt_hyp_82 _ _ hU
    have hF : IsMvpolyPolyIdealEqZeroPred12 W (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E' ω)) = IsMvpolyPolyIdealEqZeroPred12 W E' :=
      convex_measure_eq_lem_5488 (fun ω ω' h => by simp only [h]) fun ω ω' h =>
        (zmodZmodDef_56 (q := q) (w : ZMod (p ^ n))).injective h
    have matrix_linear_le_lem_250 : (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω + E' ω)) =
        fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω) + sumDef_528 (w : ZMod (p ^ n)) (E' ω) :=
      funext fun ω => Matrix.mulVec_add _ _ _
    show AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω + E' ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E' =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => sumDef_528 (w : ZMod (p ^ n)) (E ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W E'
    rw [matrix_linear_le_lem_250, ← hF]
    exact hL

private theorem sum_mem_of_zmod_lem_26 {Γ Δ : Type} [Fintype Δ] {T : towerBound → Δ} (hT : MatrixLinearNs1134 T) {X : towerBound → Γ} (hi : Indep T X)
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

private theorem convex_measure_ne_lem_46 : Node2.IsSubmoduleIffPred p (some (-1)) ≠ Node2.IsSubmoduleIffPred p (some (-2)) ∧
    Node2.IsSubmoduleIffPred p (some (-1)) ≠ Node2.IsSubmoduleIffPred p none ∧ Node2.IsSubmoduleIffPred p (some (-2)) ≠ Node2.IsSubmoduleIffPred p none := by
  refine ⟨fun h => ?_, fun h => OnePoint.coe_ne_infty _ h, fun h => OnePoint.coe_ne_infty _ h⟩
  have h' : ((-1 : ℤ) : ZMod p) = ((-2 : ℤ) : ZMod p) := OnePoint.coe_injective h
  push_cast at h'
  have h1 : (1 : ZMod p) = 0 := by linear_combination h'
  exact one_ne_zero h1

private theorem sum_mem_of_zmod_lem_44 {β : Type*} [AddCommMonoid β] (φ : OnePoint (ZMod p) → β) :
    ∑ v ∈ IsSaturated.primeDef_168 p, φ v = φ (Node2.IsSubmoduleIffPred p (some (-1))) + φ (Node2.IsSubmoduleIffPred p (some (-2))) + φ (Node2.IsSubmoduleIffPred p none) := by
  classical
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := convex_measure_ne_lem_46 (p := p)
  unfold IsSaturated.primeDef_168
  rw [Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton,
    add_assoc]

private theorem convex_measure_prop_of_zmod_lem_256 {q : ℕ} {t₁ t₂ t₃ : AbsAbsStruct q} (h₁ : IsConvexMeasureEqPred56 n t₁) (h₂ : IsConvexMeasureEqPred56 n t₂) (h₃ : IsConvexMeasureEqPred56 n t₃)
    {Z : towerBound → Fin (q + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : OnePoint (ZMod p)) :
    ConvexMeasureConeNs2 Z (IsSaturated.primeDef_210 S n t₁ t₂ t₃ Z v) := by
  unfold IsSaturated.primeDef_210
  split_ifs
  · exact convex_measure_prop_of_zmod_lem_172 S h₃ IsConvexMeasureExistsPred82 _
  · exact convex_measure_prop_of_zmod_lem_172 S h₂ IsConvexMeasureExistsPred82 _
  · exact convex_measure_prop_of_zmod_lem_172 S h₁ IsConvexMeasureExistsPred82 _

private theorem convex_measure_eq_of_measurable_lem_70 (hϖ : 0 < ϖ) (hfm : Measurable f) (matrix_eq_lem_224 : ∀ μ, f μ ≤ n) (r : ℕ) :
    IsConvexMeasureLePred118 0 (IsSaturated.core_arithmetic_eq_lem_134 S n ϖ 0 r f) fun Z => ((4 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W Z := by
  classical
  intro E E' hE
  have hT₁ := convex_measure_prop_of_measurable_lem_36 hfm matrix_eq_lem_224 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) ϖ
  have hT₃ := convex_measure_prop_of_measurable_lem_36 hfm matrix_eq_lem_224 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) ϖ
  have hb₁ : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (ϖ • IsSaturated.zmodDef_272 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f) i 0 μ ≤
      ϖ * ((0 : ℕ) : ℝ≥0) := fun i μ _ => convex_measure_le_lem_2982 _ _ (fun i => by omega) ϖ i μ
  have h_ideal_exists_hyp : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (ϖ • IsSaturated.zmodDef_272 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f) i 0 μ ≤
      ϖ * ((4 * r : ℕ) : ℝ≥0) := fun i μ _ => convex_measure_le_lem_2982 _ _ (fun i => by omega) ϖ i μ
  have hS : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E') := CombinatoricsGraphVarNs.convex_measure_eq_lem_792 hE
  have hT : MatrixLinearNs1134 E' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hE
  have hi₁ : Indep E' fun ω => E ω + E' ω := (ConvexMeasureNs344.convex_measure_eq_lem_6820 hS).symm
  have hi₀ : Indep E' E := (ConvexMeasureNs344.convex_measure_eq_lem_6820 hE).symm
  have hu₁ : MatrixLinearNs1134 fun ω => E ω + E' ω := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hS
  have h_ne_zero_hyp_810 : MatrixLinearNs1134 E := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hE
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := convex_measure_ne_lem_46 (p := p)
  let c : OnePoint (ZMod p) → ℝ≥0 := fun v =>
    if v = Node2.IsSubmoduleIffPred p none then ϖ * ((4 * r : ℕ) : ℝ≥0) else ϖ * ((0 : ℕ) : ℝ≥0)
  let L := IsSaturated.primeDef_210 S n (ϖ • IsSaturated.zmodDef_272 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • IsSaturated.zmodDef_272 (fun i : Fin (0 + 1) => 3 * (0 - (i : ℕ))) f)
    (ϖ • IsSaturated.zmodDef_272 (fun i : Fin (0 + 1) => 4 * (0 - (i : ℕ) + r)) f)
  have val_fld_5684 : ∀ v, L (fun ω => E ω + E' ω) v ⊞₂ c v • IsMvpolyPolyIdealEqZeroPred12 W E' = L E v ⊞₂ c v • IsMvpolyPolyIdealEqZeroPred12 W E' := by
    intro v
    dsimp only [L, c]
    unfold IsSaturated.primeDef_210
    split_ifs
    · exact convex_measure_eq_of_zmod_lem_54 S hT₃ h_ideal_exists_hyp hE _
    · exact convex_measure_eq_of_zmod_lem_54 S hT₁ hb₁ hE _
    · exact convex_measure_eq_of_zmod_lem_54 S hT₁ hb₁ hE _
  have hsum : ∑ v ∈ IsSaturated.primeDef_168 p, c v = ϖ * ((4 * r : ℕ) : ℝ≥0) := by
    rw [sum_mem_of_zmod_lem_44]
    simp only [c, h₁₃, h₂₃, if_false, if_true]
    push_cast
    ring
  have k₁ := sum_mem_of_zmod_lem_26 hT hi₁ (IsSaturated.primeDef_168 p) (L fun ω => E ω + E' ω)
    (fun v _ => convex_measure_prop_of_zmod_lem_256 S hT₁ hT₁ hT₃ hu₁ v) c (Node2.IsSubmoduleIffPred p (some 0))
  have k₀ := sum_mem_of_zmod_lem_26 hT hi₀ (IsSaturated.primeDef_168 p) (L E) (fun v _ => convex_measure_prop_of_zmod_lem_256 S hT₁ hT₁ hT₃ h_ne_zero_hyp_810 v) c
    (Node2.IsSubmoduleIffPred p (some 0))
  rw [hsum] at k₁ k₀
  have key : zmodDef_6 p (IsSaturated.primeDef_168 p) (L fun ω => E ω + E' ω) (Node2.IsSubmoduleIffPred p (some 0)) ⊞₂
      (ϖ * ((4 * r : ℕ) : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 W E' =
      zmodDef_6 p (IsSaturated.primeDef_168 p) (L E) (Node2.IsSubmoduleIffPred p (some 0)) ⊞₂ (ϖ * ((4 * r : ℕ) : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 W E' := by
    rw [← k₁, ← k₀]
    exact congrArg (fun z => zmodDef_6 p (IsSaturated.primeDef_168 p) z (Node2.IsSubmoduleIffPred p (some 0))) (funext val_fld_5684)
  have hF : ((4 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E' = ϖ⁻¹ • ((ϖ * ((4 * r : ℕ) : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 W E') := by
    rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hϖ.ne', one_mul]
  show dist (ϖ⁻¹ • zmodDef_6 p (IsSaturated.primeDef_168 p) (L fun ω => E ω + E' ω) (Node2.IsSubmoduleIffPred p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E') (ϖ⁻¹ • zmodDef_6 p (IsSaturated.primeDef_168 p) (L E) (Node2.IsSubmoduleIffPred p (some 0)) ⊞₂
      ((4 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W E') ≤ 0
  rw [hF, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, key, dist_self]

end h_step_hyp_1268



theorem convex_measure_ne_zero_of_log_exp_lem_4 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ i₁ kl val_fld_1420 : ℕ, sc.ω.ConvexMeasureNs2124 (ConvexMeasureNs1482.tendstoDef sc 6) fun P =>
        IsConvexMeasureLePred118 (ConvexMeasureNs1482.tendstoDef sc 6) (primeZmodDef_58 sc.n ϖ 0 r g f P) (primeZmodDef_16 (w := w) r 0 r sc.n g i₁ kl val_fld_1420 P) := by
  classical
  refine ⟨0, ?_⟩
  intro w sc g _ _ _ _ Θ r _ hrn _ _ _ _ _ _ ϖ i₀ _ hϖ f matrix_eq_lem_224 hft i₁ kl val_fld_1420
  have h_lt_hyp_78 : 0 < ϖ := by
    have h0 : (0 : ℝ) < ϖ := by
      rw [hϖ]
      have := g.val_fld_5168
      positivity
    exact_mod_cast h0
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.absDef_114 i → μ ∈ g.absDef_114 j → i = j := by
    intro i j μ hi hj
    by_contra coeff_ne_zero_of_val_lem
    rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.val_fld_5168.le
        · exact g.val_fld_6058.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.val_fld_5168.le
        · exact g.val_fld_6058.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  have h_val_hyp_300 : ∀ μ, absSumZmodDef g f μ ≤ sc.n := by
    intro μ
    unfold absSumZmodDef
    by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.absDef_114 i
    · obtain ⟨i, h_step_hyp_53404, hμ⟩ := hex
      rw [Finset.sum_eq_single_of_mem i h_step_hyp_53404 fun j _ hji => if_neg fun h_log_height_le_hyp_6 => hji (hdisj j i μ h_log_height_le_hyp_6 hμ)]
      rw [if_pos hμ]
      exact matrix_eq_lem_224 i
    · push_neg at hex
      rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
      exact Nat.zero_le _
  have hfm : Measurable (absSumZmodDef g f) := by
    unfold absSumZmodDef
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite measurableSet_Ioc measurable_const measurable_const
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
  have key : ∀ P : Nat.Primes, IsConvexMeasureLePred118 (ConvexMeasureNs1482.tendstoDef sc 6) (primeZmodDef_58 sc.n ϖ 0 r g f P) (primeZmodDef_16 (w := w) r 0 r sc.n g i₁ kl val_fld_1420 P) := by
    intro P
    by_cases h : 7 ≤ (P : ℕ)
    · intro E E' hE
      let e : (Unit × Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) ≃ (Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n)) :=
        Equiv.arrowCongr (Equiv.punitProd (Fin (0 + 1))) (Equiv.refl _)
      have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (i : Fin (0 + 1)) => E ω ((), i)) fun ω i => E' ω ((), i)) :=
        CombinatoricsGraphVarNs.combinatorics_graph_prop_lem_866 hE (convex_measure_eq_lem_4216 e) (convex_measure_eq_lem_4216 e)
      have hZ' : MatrixLinearNs1134 fun ω (i : Fin (0 + 1)) => E' ω ((), i) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 IsConvexMeasureExistsPred82
      have h0 := convex_measure_eq_of_measurable_lem_70 (w.sys P h) h_lt_hyp_78 hfm h_val_hyp_300 r _ _ IsConvexMeasureExistsPred82
      have hst : ∀ _ : Fin (0 + 1), AnalyticZeroFree.ConvexMeasureNs1910 sc.n (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n (1 : ℝ → ℝ≥0)) := by
        intro _
        refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
          split_ifs
          · exact measurable_const
          · exact measurable_const
        · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
          split_ifs <;> simp
        · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
          split_ifs <;> simp <;> omega
        · unfold AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
          rw [if_neg (by omega)]
      have hb : ∀ F : towerBound → Fin (0 + 1) → ZMod ((P : ℕ) ^ sc.n), MatrixLinearNs1134 F →
          AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h) sc.n (matrixLinearDef_962 r 0 r sc.n g i₁ kl val_fld_1420) F =
            ((4 * r : ℕ) : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' F := by
        intro F hF
        have h_le_hyp_774 : matrixLinearDef_962 r 0 r sc.n g i₁ kl val_fld_1420 =
            ((4 * r : ℕ) : ℝ≥0) • fun _ : Fin (0 + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n (1 : ℝ → ℝ≥0) := by
          funext i j μ
          have h_step_hyp_42530 : 5 * r - r = 4 * r := by omega
          simp only [matrixLinearDef_962, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.smul_apply, smul_eq_mul, h_step_hyp_42530]
          split_ifs <;> simp
        have hF0 : MatrixLinearNs1134 fun ω => F ω 0 := ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 0
        rw [h_le_hyp_774, AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 _ hst _ hF]
        congr 1
        have hu : (Finset.univ : Finset (Fin (0 + 1))) = {0} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.fin_one_eq_zero i
        simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
        rw [hu, convex_measure_mem_lem_64]
        rw [AnalyticZeroFree.Cone.convex_measure_eq_lem_1766 _ w.matrix_linear_mem_lem_64 le_rfl hF0]
        refine convex_measure_eq_lem_5488 (fun ω ω' hω => ?_) fun ω ω' hω => ?_
        · simp only [Function.comp, hω]
        · funext i
          have hi : i = 0 := Fin.fin_one_eq_zero i
          subst hi
          simpa [Function.comp, zmodZmodDef, ZMod.natCast_zmod_val] using hω
      simp only [primeZmodDef_58, primeZmodDef_16, h, ↓reduceDIte]
      rw [hb _ hZ']
      exact h0.trans h_sum_hyp_8
    · intro E E' _
      simp only [primeZmodDef_58, primeZmodDef_16, h, ↓reduceDIte]
      rw [dist_self]
      exact h_sum_hyp_8
  unfold ConvexMeasureNs10.ConvexMeasureNs2124
  rw [Finset.filter_false_of_mem fun P _ => not_not.2 (key P), Finset.sum_empty]
  exact h_sum_hyp_8

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530
