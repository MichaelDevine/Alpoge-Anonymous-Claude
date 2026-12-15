module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188PolynomialRings182
public import Proofs.ConvexMeasure.ConeMeasurableEq68

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

def convexMeasureDef_836 {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) : AbsAbsStruct r :=
  (l.map fun k => convexMeasureDef_830 (c k) (U k)).sum

private theorem measurable_exists_lem : AnalyticZeroFree.ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) := by
  refine ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem convex_measure_prop_lem_540 {a b : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (hb : AnalyticZeroFree.ConvexMeasureNs1910 n b) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, h_step_hyp_24496, h_eventually_hyp_194⟩ := ha
  obtain ⟨artin_galois_exists_lem_376, ⟨B, hB⟩, h_step_hyp_60308, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (artin_galois_exists_lem_376 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (h_step_hyp_24496 m μ) (h_step_hyp_60308 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, h_eventually_hyp_194 m hm, hbz m hm, add_zero]

private theorem convex_measure_eq_lem_1928 (f g : ℝ → ℝ≥0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p f + AnalyticZeroFree.core_arithmetic_prop_lem_2 p g :=
  Set.indicator_add' _ _ _

private theorem convex_measure_eq_lem_3842 {γ γ' δ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') (hδ : ConvexMeasureNs1140 p δ) :
    primeIntegralPrimeDef p (γ + γ') δ = primeIntegralPrimeDef p γ δ + primeIntegralPrimeDef p γ' δ := by
  unfold primeIntegralPrimeDef
  rw [← integral_add (AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 h hδ) (AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 h' hδ)]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem convex_measure_eq_lem_5386 {γ γ' δ : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') (hδ : ConvexMeasureNs1140 p δ) :
    primeIntegralPrimeDef p δ (γ + γ') = primeIntegralPrimeDef p δ γ + primeIntegralPrimeDef p δ γ' := by
  unfold primeIntegralPrimeDef
  rw [← integral_add (AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 hδ h) (AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 hδ h')]
  congr 1
  funext μ
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

private theorem convex_measure_eq_lem_7288 {γ γ' : ℝ → ℝ≥0} (h : ConvexMeasureNs1140 p γ) (h' : ConvexMeasureNs1140 p γ') :
    primeIntegralPrimeDef_2 p (γ + γ') = primeIntegralPrimeDef_2 p γ + primeIntegralPrimeDef_2 p γ' := by
  unfold primeIntegralPrimeDef_2
  rw [← integral_add (AnalyticZeroFree.Cone.matrix_linear_exists_lem_1090 h) (AnalyticZeroFree.Cone.matrix_linear_exists_lem_1090 h')]
  congr 1

private theorem convex_measure_eq_lem_7234 {ι : Type} (k : ι) (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    convexMeasureDef_836 (k :: l) c U = convexMeasureDef_830 (c k) (U k) + convexMeasureDef_836 l c U := by
  simp [convexMeasureDef_836]

theorem convex_measure_prop_of_measurable_lem_98 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 n c) {U : Set ℝ} (hU : MeasurableSet U)
    (hUI : U ⊆ matrix_linear_eq_lem_80 p) : IsConvexMeasureEqPred56 n (convexMeasureDef_830 c U) := by
  intro i
  have hg : Measurable (PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U) := measurable_real_toNNReal.indicator hU
  have hgb : ∀ μ, PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U μ ≤ (p : ℝ).toNNReal := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (hUI hμ).2.le
    · simp [PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  refine ⟨fun m => hg.const_smul (c i m), ⟨c i 0 * (p : ℝ).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · show c i m * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U μ ≤ _
    exact mul_le_mul' (hc.1 i (Nat.zero_le m)) (hgb μ)
  · show c i (m + 1) * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U μ ≤ c i m * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U μ
    exact mul_le_mul_of_nonneg_right (hc.1 i (Nat.le_succ m)) (by positivity)
  · show c i m • PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U = 0
    rw [hc.2 i m hm, _root_.zero_smul]

theorem convex_measure_prop_of_measurable_lem_42 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p) :
    IsConvexMeasureEqPred56 n (convexMeasureDef_836 l c U) := by
  induction l with
  | nil =>
    intro i
    have e : convexMeasureDef_836 ([] : List ι) c U = 0 := by simp [convexMeasureDef_836]
    rw [e]
    exact measurable_exists_lem
  | cons k l ih =>
    rw [convex_measure_eq_lem_7234]
    intro i
    exact convex_measure_prop_lem_540 (convex_measure_prop_of_measurable_lem_98 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)) i)
      (ih (fun k' hk' => hc k' (by simp [hk'])) (fun k' hk' => hU k' (by simp [hk']))
        (fun k' hk' => hUI k' (by simp [hk'])) i)

private theorem convex_measure_eq_lem_804 : IsConvexMeasureEqPred56 n (0 : AbsAbsStruct r) := fun _ => measurable_exists_lem

private theorem convex_measure_eq_of_measurable_lem_172 {ι : Type} (F : AbsAbsStruct r → ℝ) (h0 : F 0 = 0)
    (matrix_linear_le_lem_250 : ∀ b b' : AbsAbsStruct r, IsConvexMeasureEqPred56 n b → IsConvexMeasureEqPred56 n b' → F (b + b') = F b + F b') (l : List ι)
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p) :
    F (convexMeasureDef_836 l c U) = (l.map fun k => F (convexMeasureDef_830 (c k) (U k))).sum := by
  induction l with
  | nil => simp [convexMeasureDef_836, h0]
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, IsConvexMeasureEqZeroPred4 n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have h_subset_hyp_106 : ∀ k' ∈ l, U k' ⊆ matrix_linear_eq_lem_80 p := fun k' hk' => hUI k' (by simp [hk'])
    rw [convex_measure_eq_lem_7234, matrix_linear_le_lem_250 _ _ (convex_measure_prop_of_measurable_lem_98 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (convex_measure_prop_of_measurable_lem_42 l hc' hU' h_subset_hyp_106), ih hc' hU' h_subset_hyp_106]
    simp

private theorem convex_measure_eq_lem_1382 {a b b' : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) (hb' : IsConvexMeasureEqPred56 n b') :
    primeSumPrimeDef p n a (b + b') = primeSumPrimeDef p n a b + primeSumPrimeDef p n a b' := by
  unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, convex_measure_eq_lem_1928]
  exact convex_measure_eq_lem_5386 (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hb i) j).1 (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hb' i) j).1
    (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (ha i) j).1

private theorem convex_measure_eq_lem_4174 {a b b' : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) (hb : IsConvexMeasureEqPred56 n b) (hb' : IsConvexMeasureEqPred56 n b') :
    primeSumPrimeDef p n (b + b') a = primeSumPrimeDef p n b a + primeSumPrimeDef p n b' a := by
  unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, convex_measure_eq_lem_1928]
  exact convex_measure_eq_lem_3842 (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hb i) j).1 (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hb' i) j).1
    (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (ha i) j).1

private theorem convex_measure_eq_lem_3318 {b b' : AbsAbsStruct r} (hb : IsConvexMeasureEqPred56 n b) (hb' : IsConvexMeasureEqPred56 n b') :
    sumPrimeDef_8 p n (b + b') = sumPrimeDef_8 p n b + sumPrimeDef_8 p n b' := by
  unfold sumPrimeDef_8 AnalyticZeroFree.Cone.mass_2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (b + b') i j = b i j + b' i j from rfl, convex_measure_eq_lem_1928]
  exact convex_measure_eq_lem_7288 (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hb i) j).1 (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hb' i) j).1

private theorem convex_measure_eq_lem_4384 : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ : ℝ => μ.toNNReal) := by
  refine ⟨measurable_real_toNNReal.indicator AnalyticZeroFree.Cone.measurable_eq_lem_68, ⟨(p : ℝ).toNNReal, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (Real.toNNReal_le_toNNReal hμ.2.le)

private theorem convex_measure_eq_lem_6324 {b b' : AbsAbsStruct r} (hb : IsConvexMeasureEqPred56 n b) (hb' : IsConvexMeasureEqPred56 n b') :
    sumPrimeDef_10 p n (b + b') = sumPrimeDef_10 p n b + sumPrimeDef_10 p n b' := by
  have key : ∀ i, ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((b + b') i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal) =
      ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal) +
      ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b' i j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p fun μ => μ.toNNReal) := by
    intro i
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (b + b') i j = b i j + b' i j from rfl, convex_measure_eq_lem_1928]
    exact convex_measure_eq_lem_3842 (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hb i) j).1 (AnalyticZeroFree.Cone.convex_measure_eq_lem_460 (hb' i) j).1 convex_measure_eq_lem_4384
  simp only [sumPrimeDef_10, key, mul_add, Finset.sum_add_distrib]

theorem convex_measure_eq_of_measurable_lem_168 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p)
    (v : Node2) :
    IsAbsZmodPropPred8 S n (convexMeasureDef_836 l c U) Z v = (l.map fun k => IsAbsZmodPropPred8 S n (convexMeasureDef_830 (c k) (U k)) Z v).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    have h0 := convex_measure_eq_lem_6202 S (convex_measure_eq_lem_804 (n := n) (r := r)) 0 IsConvexMeasureExistsPred82 v
    rw [_root_.smul_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] at h0
    have e : convexMeasureDef_836 ([] : List ι) c U = 0 := by simp [convexMeasureDef_836]
    rw [e, h0]
    simp
  | cons k l ih =>
    have hc' : ∀ k' ∈ l, IsConvexMeasureEqZeroPred4 n (c k') := fun k' hk' => hc k' (by simp [hk'])
    have hU' : ∀ k' ∈ l, MeasurableSet (U k') := fun k' hk' => hU k' (by simp [hk'])
    have h_subset_hyp_106 : ∀ k' ∈ l, U k' ⊆ matrix_linear_eq_lem_80 p := fun k' hk' => hUI k' (by simp [hk'])
    rw [convex_measure_eq_lem_7234, convex_measure_eq_lem_5826 S (convex_measure_prop_of_measurable_lem_98 (hc k (by simp)) (hU k (by simp)) (hUI k (by simp)))
      (convex_measure_prop_of_measurable_lem_42 l hc' hU' h_subset_hyp_106) IsConvexMeasureExistsPred82 v, ih hc' hU' h_subset_hyp_106]
    simp

theorem convex_measure_eq_zero_of_disjoint_lem_8 {U U' : Set ℝ} (h : Disjoint U U') (c d : Fin (r + 1) → ℕ → ℝ≥0) :
    primeSumPrimeDef p n (convexMeasureDef_830 c U) (convexMeasureDef_830 d U') = 0 := by
  unfold primeSumPrimeDef AnalyticZeroFree.Cone.matrixMatrixDef_4
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hz : ∀ (e : ℝ≥0) (V : Set ℝ) (μ : ℝ), μ ∉ V → AnalyticZeroFree.core_arithmetic_prop_lem_2 p (e • PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 V) μ = 0 := by
    intro e V μ hV
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply, PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432, hV]
  unfold primeIntegralPrimeDef
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [convexMeasureDef_830, Pi.zero_apply]
  by_cases hμ : μ ∈ U
  · rw [hz _ _ μ (Set.disjoint_left.1 h hμ)]
    simp
  · rw [hz _ _ μ hμ]
    simp

theorem convex_measure_eq_of_measurable_lem_170 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p)
    {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) :
    primeSumPrimeDef p n a (convexMeasureDef_836 l c U) = (l.map fun k => primeSumPrimeDef p n a (convexMeasureDef_830 (c k) (U k))).sum := by
  exact convex_measure_eq_of_measurable_lem_172 (fun b => primeSumPrimeDef p n a b)
    (by simp [primeSumPrimeDef, AnalyticZeroFree.Cone.matrixMatrixDef_4, primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2])
    (fun b b' hb hb' => convex_measure_eq_lem_1382 ha hb hb') l hc hU hUI

theorem convex_measure_eq_of_measurable_lem_80 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p)
    {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 n a) :
    primeSumPrimeDef p n (convexMeasureDef_836 l c U) a = (l.map fun k => primeSumPrimeDef p n (convexMeasureDef_830 (c k) (U k)) a).sum := by
  exact convex_measure_eq_of_measurable_lem_172 (fun b => primeSumPrimeDef p n b a)
    (by simp [primeSumPrimeDef, AnalyticZeroFree.Cone.matrixMatrixDef_4, primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2])
    (fun b b' hb hb' => convex_measure_eq_lem_4174 ha hb hb') l hc hU hUI

theorem convex_measure_eq_lem_5972 {ι : Type} (l : List ι) (c : ι → Fin (r + 1) → ℕ → ℝ≥0) (U : ι → Set ℝ) :
    convexMeasureDef_836 l c U ∘ Fin.rev = convexMeasureDef_836 l (fun k => c k ∘ Fin.rev) U := by
  induction l with
  | nil =>
    funext i
    simp [convexMeasureDef_836]
  | cons k l ih =>
    rw [convex_measure_eq_lem_7234, convex_measure_eq_lem_7234, ← ih]
    rfl

theorem convex_measure_eq_of_measurable_lem_132 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p) :
    sumPrimeDef_8 p n (convexMeasureDef_836 l c U) = (l.map fun k => sumPrimeDef_8 p n (convexMeasureDef_830 (c k) (U k))).sum := by
  exact convex_measure_eq_of_measurable_lem_172 (fun b => sumPrimeDef_8 p n b) (by simp [sumPrimeDef_8, AnalyticZeroFree.Cone.mass_2, primeIntegralPrimeDef_2, AnalyticZeroFree.core_arithmetic_prop_lem_2])
    (fun b b' hb hb' => convex_measure_eq_lem_3318 hb hb') l hc hU hUI

theorem convex_measure_eq_of_measurable_lem_78 {ι : Type} (l : List ι) {c : ι → Fin (r + 1) → ℕ → ℝ≥0} {U : ι → Set ℝ}
    (hc : ∀ k ∈ l, IsConvexMeasureEqZeroPred4 n (c k)) (hU : ∀ k ∈ l, MeasurableSet (U k)) (hUI : ∀ k ∈ l, U k ⊆ matrix_linear_eq_lem_80 p) :
    sumPrimeDef_10 p n (convexMeasureDef_836 l c U) = (l.map fun k => sumPrimeDef_10 p n (convexMeasureDef_830 (c k) (U k))).sum := by
  exact convex_measure_eq_of_measurable_lem_172 (fun b => sumPrimeDef_10 p n b) (by simp [sumPrimeDef_10, primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2])
    (fun b b' hb hb' => convex_measure_eq_lem_6324 hb hb') l hc hU hUI

theorem convex_measure_prop_lem_1192 {a : AbsAbsStruct r} (ha : IsConvexMeasureLePred148 p a) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) (U : Set ℝ) :
    IsConvexMeasureLePred148 p (convexMeasureDef_830 (polynomialRingsDef_182 a μ) U) := by
  refine ⟨fun i j ν _ => ?_, fun i j ν _ => ?_⟩
  · have h := ha.1 i j μ hμ
    show a i.succ j μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν ≤ a i.castSucc j μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν
    gcongr
  · have h := ha.2 i j μ hμ
    show a i.castSucc (j + 1) μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν ≤ a i.succ j μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν
    gcongr

theorem convex_measure_prop_lem_324 {a : AbsAbsStruct r} (ha : ConvexMeasureNs1216 p a) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) (U : Set ℝ) :
    ConvexMeasureNs1216 p (convexMeasureDef_830 (polynomialRingsDef_182 a μ) U) := by
  intro i j ν _
  have h := ha i j μ hμ
  show a i.succ j μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν ≤ a i.castSucc j μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν
  gcongr

theorem convex_measure_prop_lem_1144 {a : AbsAbsStruct r} {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p)
    (h : ∀ (i : Fin r) (l : ℕ), a i.castSucc l μ ≤ a i.succ l μ + μ.toNNReal) (U : Set ℝ) :
    IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 (polynomialRingsDef_182 a μ) U) := by
  intro i j ν _
  have hμ' : 0 < μ.toNNReal := Real.toNNReal_pos.2 (by linarith [hμ.1])
  have h1 : a i.castSucc j μ / μ.toNNReal ≤ a i.succ j μ / μ.toNNReal + 1 := by
    rw [div_le_iff₀ hμ', add_mul, div_mul_cancel₀ _ hμ'.ne', one_mul]
    exact h i j
  show a i.castSucc j μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν ≤
    a i.succ j μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν + PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν
  calc a i.castSucc j μ / μ.toNNReal * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν
      ≤ (a i.succ j μ / μ.toNNReal + 1) * PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U ν := by gcongr
    _ = _ := by rw [add_mul, one_mul]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs2076
