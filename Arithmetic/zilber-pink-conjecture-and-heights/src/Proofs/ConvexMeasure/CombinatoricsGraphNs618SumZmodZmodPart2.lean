module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardSumLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618SumEqZero

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1982
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (N : Finset (OnePoint (ZMod p)))

def sumZmodZmodDef_12 (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2)

def IsCardZmodZmodLtPred (n : ℕ) (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : ℕ → ι → ℝ≥0 :=
  fun m i => if m < n then sumZmodZmodDef_12 N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

def zmodDef_288 (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ => primeSumZmodDef_8 N a c j μ - ((N.card : ℝ≥0)⁻¹ * sumDef_426 U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), sumDef_426 U γ m μ)

theorem measurable_lt_lem_16 (hW : IsConvexMeasureIffPred8) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) : 1 < μ := by
  rw [hW.1 p] at hμ
  exact hμ.1

theorem measurable_eq_lem_68 (hW : IsConvexMeasureIffPred8) : MeasurableSet (matrix_linear_eq_lem_80 p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem convex_measure_eq_of_zmod_lem_322 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    sumZmodZmodDef_20 N (a - c) m μ = sumZmodZmodDef_12 N ω m i * μ.toNNReal := by
  unfold sumZmodZmodDef_20 sumZmodZmodDef_12
  have hd : ∀ v ∈ N, (((a - c) v m μ : ℝ≥0) : ℝ) = ω v m i * μ := by
    intro v core_arithmetic_eq_lem_15176
    have : (a - c) v m μ = a v m μ - c v m μ := rfl
    rw [this, hω v core_arithmetic_eq_lem_15176 m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hsum : ∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
      μ * ∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    rw [hd v core_arithmetic_eq_lem_15176]
    have : min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ := by
      rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]
    rw [this]
    ring
  rw [hsum, show μ * (∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2 * μ =
      μ * ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2) by ring, Real.toNNReal_mul hμ0.le, mul_comm]

theorem convex_measure_eq_of_disjoint_lem_62 {U : ι → Set ℝ} (prop_fld_1338 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) : sumDef_426 U γ m μ = γ m i * μ.toNNReal := by
  classical
  unfold sumDef_426
  rw [Finset.sum_eq_single i]
  · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
  · intro i' _ hi'
    have hd : Disjoint (U i') (U i) := prop_fld_1338 hi'
    have : μ ∉ U i' := fun h => Set.disjoint_left.1 hd h hμ
    simp [artinGaloisDef_1432, Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_univ i) h


structure ZmodStruct54 (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ)
    (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : Prop where
  hW : IsConvexMeasureIffPred8
  ha : ∀ v, ConvexMeasureNs1910 n (a v)
  hc : ∀ v, ConvexMeasureNs1910 n (c v)
  hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ
  hk : 3 ≤ N.card
  prop_fld_1338 : Pairwise (Function.onFun Disjoint U)
  hUc : ⋃ i, U i = matrix_linear_eq_lem_80 p
  hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal

theorem card_le_lem_400 (hk : 3 ≤ N.card) : (2 : ℝ≥0) * (N.card : ℝ≥0)⁻¹ < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

theorem card_eq_lem_332 (hk : 3 ≤ N.card) :
    ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * (N.card : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (card_le_lem_400 N hk).le]
  push_cast
  ring

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem card_eq_lem_420 (H : ZmodStruct54 N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * sumDef_426 U (IsCardZmodZmodLtPred N n ω) m μ = sumZmodZmodDef_20 N (a - c) m μ := by
  have hμ1 := measurable_lt_lem_16 H.hW hμ
  obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := by
    rw [← H.hUc] at hμ
    exact Set.mem_iUnion.1 hμ
  rw [convex_measure_eq_of_disjoint_lem_62 H.prop_fld_1338 _ m hi]
  by_cases hm : m < n
  · rw [convex_measure_eq_of_zmod_lem_322 N H.hω m i (by linarith) hi]
    simp only [IsCardZmodZmodLtPred, if_pos hm]
    have coeff_ne_zero_of_val_lem : (1 - 2 * (N.card : ℝ≥0)⁻¹) ≠ 0 := (tsub_pos_of_lt (card_le_lem_400 N H.hk)).ne'
    rw [← mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (1 - 2 * (N.card : ℝ≥0)⁻¹) (sumZmodZmodDef_12 N ω m i), mul_div_assoc, div_self coeff_ne_zero_of_val_lem, mul_one]
  · have h0 : ∀ v, (((a - c) v m μ : ℝ≥0) : ℝ) = 0 := by
      intro v
      have ha0 : a v m = 0 := (H.ha v).2.2.2 m (not_lt.1 hm)
      have hc0 : c v m = 0 := (H.hc v).2.2.2 m (not_lt.1 hm)
      show ((a v m μ - c v m μ : ℝ≥0) : ℝ) = 0
      rw [ha0, hc0]
      simp
    simp only [IsCardZmodZmodLtPred, if_neg hm, zero_mul, mul_zero]
    symm
    unfold sumZmodZmodDef_20
    apply Real.toNNReal_of_nonpos
    simp only [h0, min_eq_left (by linarith : (0 : ℝ) ≤ μ), mul_zero, sub_zero, Finset.sum_const_zero]
    linarith

theorem sum_le_lem_1074 (H : ZmodStruct54 N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    (sumZmodZmodDef_20 N (a - c) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ) := by
  have hμ1 := measurable_lt_lem_16 H.hW hμ
  refine (sum_le_of_card_zmod_lem_2 N (a - c) j (by linarith) H.hk).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (((a - c) v j μ : ℝ≥0) : ℝ) ≤ a v j μ := NNReal.coe_le_coe.2 tsub_le_self
  have h2 : (0 : ℝ) ≤ c v j μ := NNReal.coe_nonneg _
  linarith

theorem sum_mem_lem_904 (H : ZmodStruct54 N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    (primeSumZmodDef_8 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - sumZmodZmodDef_20 N (a - c) j μ) / 2 := by
  have hle : sumZmodZmodDef_20 N (a - c) j μ ≤ ∑ v ∈ N, (a v j μ + c v j μ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact sum_le_lem_1074 H j hμ
  unfold primeSumZmodDef_8 AnalyticZeroFree.core_arithmetic_prop_lem_2
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub hle]
  push_cast
  ring

theorem sum_mem_lem_310 (H : ZmodStruct54 N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    (sumZmodZmodDef_18 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) + sumZmodZmodDef_20 N (a - c) j μ) / 2 := by
  unfold sumZmodZmodDef_18 AnalyticZeroFree.core_arithmetic_prop_lem_2
  rw [Set.indicator_of_mem hμ, NNReal.coe_div]
  push_cast
  ring

end AnalyticZeroFree.Cone.ConvexMeasureNs1982
