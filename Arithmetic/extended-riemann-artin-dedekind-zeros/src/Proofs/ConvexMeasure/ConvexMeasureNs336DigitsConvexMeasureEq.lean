module

public import Proofs.ConvexMeasure.FilterZmodZmodLe
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs838ConvexMeasureExists
import Proofs.MatrixLinear.MatrixLinearNs532DetMatrix44
import Proofs.ConvexMeasure.ConvexMeasureNs520ExpIff
import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1038ZmodEqPrime
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs74CoreArithmeticZmodPart2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1348MatrixLinearEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs336

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

section Digits

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D)

theorem convex_measure_eq_of_zmod_lem_614 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {F : towerBound → σ → Γ} (hF : MatrixLinearNs1134 F)
    (α : σ) : MatrixLinearNs1134 fun ω => F ω α :=
  ((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 α

theorem zmod_eq_lem_220 {r m n : ℕ} (hmn : m ≤ n) (v : ℤ) (x : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    zmodZmodDef p m (sumDef_528 (v : ZMod (p ^ n)) x i) = sumDef_528 (v : ZMod (p ^ m)) (fun l => zmodZmodDef p m (x l)) i := by
  simp only [zmod_eq_lem_752 hmn, sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_natCast,
    map_intCast]

theorem convex_measure_eq_of_zmod_lem_338 {r m n : ℕ} (hmn : m ≤ n) {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 m a) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) :
    IsAbsZmodPropPred8 S n a Z v = IsAbsZmodPropPred8 S m a (fun ω i => zmodZmodDef p m (Z ω i)) v := by
  cases v with
  | none =>
    simp only [IsAbsZmodPropPred8, zmodDef_228, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    exact (AnalyticZeroFree.Cone.convex_measure_eq_lem_5850 S (ha (Fin.rev α)) hmn (convex_measure_eq_of_zmod_lem_614 IsConvexMeasureExistsPred82 α)).2
  | some u =>
    simp only [IsAbsZmodPropPred8, zmodZmodDef_46, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
    refine convex_measure_eq_lem_5068 fun α _ => ?_
    rw [(AnalyticZeroFree.Cone.convex_measure_eq_lem_5850 S (ha α) hmn (convex_measure_eq_of_zmod_lem_614 (ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _) α)).2]
    congr 1
    funext ω
    exact zmod_eq_lem_220 hmn u (Z ω) α

theorem convex_measure_eq_lem_1188 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (k : ℕ) : ConvexMeasureNs1910 n (k • a) := by
  have h := ArtinDedekindLSeries.ConvexMeasureNs1038.combinatorics_graph_eq_lem_3096 ha (k : ℝ≥0)
  rwa [Nat.cast_smul_eq_nsmul] at h

theorem convex_measure_eq_of_measurable_lem_36 {m : ℕ} {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥) :
    IsConvexMeasureEqPred56 m (convexMeasureDef_56 m m (𝒥.indicator fun _ => (1 : ℝ≥0))) := fun i =>
  convex_measure_eq_lem_1188 (ArtinDedekindLSeries.Filter.ConvexMeasureNs520.convex_measure_prop_of_measurable_lem_60 h_measurable_hyp_16 m) _

theorem convex_measure_eq_lem_6202 {r n : ℕ} {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (c : ℝ≥0) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (v : Node2) : IsAbsZmodPropPred8 S n (c • a) Z v = c • IsAbsZmodPropPred8 S n a Z v := by
  cases v with
  | none => exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S (fun i => ha (Fin.rev i)) c IsConvexMeasureExistsPred82
  | some u => exact AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S ha c (ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs532.zmod_eq_lem_1144 IsConvexMeasureExistsPred82 _)

theorem convex_measure_prop_lem_338 {Γ : Type} {Z : towerBound → Γ} {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, ConvexMeasureConeNs2 Z (u i)) : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have hl : ∀ i ∈ s.toList, ConvexMeasureConeNs2 Z (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact fun g _ => convex_measure_eq_zero_lem_972 g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact ConvexMeasureNs1908.convex_measure_eq_lem_178 (hl a (by simp)) (ih fun i hi => hl i (by simp [hi]))

theorem convex_measure_prop_of_measurable_zmod_lem_18 {κ r n : ℕ} (core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0) {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥)
    {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hrn : r ≤ n) :
    ConvexMeasureConeNs2 Z (IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z) := by
  unfold IsZmodZmodLePred4
  refine PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_prop_of_zmod_lem_40 (fun x _ => convex_measure_prop_lem_338 _ _ fun k _ => ?_) _
  refine ConvexMeasureConeNs2.mono (ArtinDedekindLSeries.ConvexMeasureNs188.abs_eq_lem_228 S (fun i => ?_) (convex_measure_eq_of_zmod_lem_614 IsConvexMeasureExistsPred82 k) _) fun ω ω' h => by rw [h]
  exact ArtinDedekindLSeries.ConvexMeasureNs1038.combinatorics_graph_eq_lem_3096 (AnalyticZeroFree.Cone.ConvexMeasureNs838.convex_measure_exists_lem_366 (convex_measure_eq_of_measurable_lem_36 h_measurable_hyp_16 i) hrn) _

theorem convex_measure_eq_of_measurable_zmod_lem {κ r n : ℕ} (hrn : r ≤ n) (core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0) {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥)
    {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 Z = IsZmodZmodLePred4 S core_arithmetic_eq_of_matrix_lem_476 𝒥 (fun ω k i => zmodZmodDef p r (Z ω k i)) := by
  unfold IsZmodZmodLePred4
  congr 1
  funext x
  refine convex_measure_eq_lem_5068 fun k _ => ?_
  exact convex_measure_eq_of_zmod_lem_338 S hrn (fun i => ArtinDedekindLSeries.ConvexMeasureNs1038.combinatorics_graph_eq_lem_3096 (convex_measure_eq_of_measurable_lem_36 h_measurable_hyp_16 i) _) (convex_measure_eq_of_zmod_lem_614 IsConvexMeasureExistsPred82 k) _

theorem measurable_zmod_lt_lem_2 (v : Fin 3) : mvpolyPolyDef_574 (polynomial_rings_dvd_of_mvpoly_poly_lem v) = 5 * (polynomial_rings_exists_lem_10 v).toNNReal := by
  apply NNReal.coe_injective
  fin_cases v <;> simp [mvpolyPolyDef_574, polynomial_rings_dvd_of_mvpoly_poly_lem, polynomial_rings_exists_lem_10, A, Real.coe_toNNReal'] <;> norm_num

theorem convex_measure_eq_of_measurable_zmod_lem_12 {κ m : ℕ} (ϖ : ℝ≥0) {𝒥 : Set ℝ} (h_measurable_hyp_16 : MeasurableSet 𝒥)
    {E : towerBound → Fin κ → Fin (m + 1) → ZMod (p ^ m)} (hE : MatrixLinearNs1134 E) :
    zmodDef_6 p (zmodDef_308 p) (fun x => (ϖ * mvpolyPolyDef_574 (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) • core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
      IsAbsZmodPropPred8 S m (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 m (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun o => E o k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0)) = IsZmodZmodLePred4 S (5 * ϖ) 𝒥 E := by
  unfold IsZmodZmodLePred4
  congr 1
  funext x
  rw [convex_measure_eq_lem_336]
  refine convex_measure_eq_lem_5068 fun k _ => ?_
  rw [show (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 m (𝒥.indicator fun _ => (1 : ℝ≥0))) =
      convexMeasureDef_56 m m (𝒥.indicator fun _ => (1 : ℝ≥0)) from rfl,
    ← convex_measure_eq_lem_6202 S (convex_measure_eq_of_measurable_lem_36 h_measurable_hyp_16) _ (convex_measure_eq_of_zmod_lem_614 hE k), measurable_zmod_lt_lem_2]
  congr 2
  ring

end Digits

section h_step_hyp_47536

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_lem_5726 (Z : towerBound → Γ) (c : ℝ≥0) (z : W.M.F) : absDef_484 Z (c • z) = c • absDef_484 Z z := by
  have hp := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 z
  have hp1 : ConvexMeasureConeNs2 Z (absDef_484 Z z) := hp.1
  have hp2 : tensorLiouvilleDef_126 z (absDef_484 Z z) = norm_integral_eq_of_measurable_lem (absDef_484 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, ConvexMeasureConeNs2 Z u → tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (absDef_484 Z z) u := fun u hu => hp.2.2.1 u hu
  refine CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 ((closed_abs_eq_lem_2 Z).1.smul c _ hp1)
    (fun v core_arithmetic_eq_lem_15176 => ?_) ?_
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_1146]
    exact mul_le_mul_of_nonneg_left (hp3 v core_arithmetic_eq_lem_15176) (NNReal.coe_nonneg c)
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_le_lem_1476, hp2]
    exact le_of_eq (by ring)

theorem convex_measure_eq_lem_6658 [W.IsDense] {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {u : W.M.F} (hu : ConvexMeasureConeNs2 X u) (θ c : ℝ≥0) :
    core_arithmetic_prop_lem_2 W (c * θ) (c • u) = c • core_arithmetic_prop_lem_2 W θ u := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have hcu : ConvexMeasureConeNs2 X (c • u) := (closed_abs_eq_lem_2 X).1.smul c _ hu
  rw [abs_le_lem_1736 hB hcu (c * θ), abs_le_lem_1736 hB hu θ, mul_smul, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, convex_measure_eq_lem_5726]

end h_step_hyp_47536

section CombinatoricsGraphNs150

theorem convex_measure_eq_of_prime_zmod_lem_42 {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) {τ : ℝ}
    {E : σ → towerBound → ZMod (p ^ n)} {V : σ → towerBound → ℤ} (h : CombinatoricsGraphNs150 τ E V) :
    CombinatoricsGraphNs150 τ (fun α ω => zmodZmodDef p m (E α ω)) V := by
  refine ⟨?_, fun α => le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω hω => ?_) (h.2 α)⟩
  · refine PlacedTensorLiouville.Heights.CoreArithmeticNs1348.core_arithmetic_eq_of_surj_lem_8 h.1 (fun x α => zmodZmodDef p m (x α)) (fun a b => ?_) (fun y => ?_)
    · funext α
      exact zmod_le_lem_42 hmn (a α) (b α)
    · refine ⟨fun α => ((y α).val : ZMod (p ^ n)), funext fun α => ?_⟩
      show zmodZmodDef p m (((y α).val : ℕ) : ZMod (p ^ n)) = y α
      rw [zmod_eq_lem_752 hmn, map_natCast, ZMod.natCast_zmod_val]
  · intro he
    apply hω
    show zmodZmodDef p m (E α ω) = matrixLinearDef_666 (p ^ m) (V α) ω
    rw [he]
    simp only [matrixLinearDef_666, zmod_eq_lem_752 hmn, map_intCast]

end CombinatoricsGraphNs150

end ArtinDedekindLSeries.Filter.ConvexMeasureNs336
