module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart14
import Proofs.ConvexMeasure.ConvexMeasureNs1426ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs884Measurable78
import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
namespace ConvexMeasureNs1978
open ConvexMeasureNs34 ConvexMeasureNs1426
variable [IsAlgClosed K] (hM : M.mass_2 = 1) {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
include hM
private theorem convex_measure_prop_of_measurable_lem_46 (γ : ConvexMeasureNs884) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ} (h : A ⊆ γ.IsSubmoduleIffPred n) :
    (B.convex_measure_ne_zero_lem_166 (γ.on hA)).ConvexMeasureNs1760 := by
  have zmod_eq_of_measurable_lem_2 := (B.prop_fld_442 A (ConvexMeasureNs884.polynomial_rings_eq_lem_6.on hA) fun _ => rfl).convex_measure_ne_zero_lem_150 hM n
  refine zmod_eq_of_measurable_lem_2.congr hM (tensor_liouville_eq_lem_148 (B.convex_measure_prop_lem_640 fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem convex_measure_prop_of_measurable_disjoint_lem_8 (γ : ConvexMeasureNs884) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.convex_measure_ne_zero_lem_166 (γ.on hA)).ConvexMeasureNs1760) (h₂ : (B.convex_measure_ne_zero_lem_166 (γ.on hA')).ConvexMeasureNs1760) :
    (B.convex_measure_ne_zero_lem_166 (γ.on (hA.union hA'))).ConvexMeasureNs1760 := by
  refine ConvexMeasureNs1760.core_arithmetic_prop_lem_8 hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.integral_eq_lem_164]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem convex_measure_eq_lem_650 (γ : ConvexMeasureNs884) (s : Finset ℤ) :
    (B.convex_measure_ne_zero_lem_166 (γ.on (s.measurableSet_biUnion fun n _ => γ.measurable_prime_lt_lem_2 n))).ConvexMeasureNs1760 := by
  induction s using Finset.induction_on with
  | empty => exact B.convex_measure_prop_of_measurable_lem_46 hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.measurable_prime_lt_lem_2 n
    have h := B.convex_measure_prop_of_measurable_disjoint_lem_8 hM γ hs ((γ.measurable_prime_lt_lem_2 n).diff hs) Set.disjoint_sdiff_right ih
      (B.convex_measure_prop_of_measurable_lem_46 hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem convex_measure_eq_of_measurable_lem_32 (γ : ConvexMeasureNs884) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    MatrixLinearNs2860 (fun n => B.convex_measure_ne_zero_lem_166 (γ.on (hA n))) (B.convex_measure_ne_zero_lem_166 γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.integrable_abs_integral_eq_lem γ γ)
      (fun n => .of_forall fun μ => ?_) (B.integrable_prime_eq_zero_lem_2.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [ConvexMeasureNs884.on, hμ, mul_self_nonneg]
      · simp [ConvexMeasureNs884.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [ConvexMeasureNs884.on, hn, h]
      · exact h.mono fun n hn => by simp [ConvexMeasureNs884.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.integral_eq_lem_174 _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.integral_eq_lem_174 _ _).2, Real.sqrt_sq dist_nonneg]
theorem convex_measure_prop_lem_586 (γ : ConvexMeasureNs884) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.convex_measure_ne_zero_lem_166 γ).ConvexMeasureNs1760 := by
  have lim := B.convex_measure_eq_of_measurable_lem_32 γ (fun N : ℕ => (Finset.Icc (-N : ℤ) N).measurableSet_biUnion fun n _ => γ.measurable_prime_lt_lem_2 n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact ConvexMeasureNs1760.convex_measure_prop_of_tendsto_lem_14 hM (fun N => B.convex_measure_eq_lem_650 hM γ _) lim.1 lim.2
theorem convex_measure_eq_lem_2362 (γ : ConvexMeasureNs884) : (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).ConvexMeasureNs1760 := B.convex_measure_prop_lem_586 hM _ fun _ => γ.convex_measure_eq_lem_3692
theorem convex_measure_eq_lem_988 (γ : ConvexMeasureNs884) (s) :
    (B.convex_measure_ne_zero_lem_166 γ).star 1 (linear_recurrence_le_lem p s) = (B.convex_measure_ne_zero_lem_166 ((γ.primePrimeDef_36.add γ.primeDef_106).smul 2)).convex_measure_eq_lem_6218 s := by
  have smul := fun c (δ : ConvexMeasureNs884 (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : ConvexMeasureNs884 (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.convex_measure_ne_zero_lem_166 δ) (c • B.convex_measure_ne_zero_lem_166 δ') := fun h => (B.convex_measure_eq_lem_20 (γ' := .smul _ _) h).congr (tensor_liouville_eq_lem_746 _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.primePrimeDef_36.smul 2) (.add _ _) fun _ => rfl
  have hW' : ConvexMeasureNs1172 (B.convex_measure_ne_zero_lem_166 (γ.primePrimeDef_2.smul 2)) (B.convex_measure_ne_zero_lem_166 (γ.primeDef_106.smul 2)) _ :=
    B.convex_measure_prop_lem_230 (h_step_hyp_36504 := (γ.smul (p + 1)).add (γ.primePrimeDef_36.smul 2)) fun _ => γ.core_arithmetic_eq_lem_304
  have matrix_linear_eq_zero_lem_1342 : convex_measure_eq_lem_828 (B.convex_measure_ne_zero_lem_166 (γ.primeDef_106.smul 2)) (B.convex_measure_ne_zero_lem_166 (γ.primePrimeDef_36.smul 2)) = 0 := by
    rw [B.integral_eq_lem_164]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.primeDef_106.1 μ : ℝ≥0) * (2 * γ.primePrimeDef_36.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.abs_eq_zero_lem_60, mul_zero, NNReal.coe_zero]
  rw [convex_measure_eq_lem_6932 hM (B.convex_measure_eq_lem_2362 hM γ) (B.convex_measure_eq_lem_20 fun _ => γ.convex_measure_le_lem_28) (le fun _ => γ.core_arithmetic_eventually_lem)
    (le fun _ => γ.convex_measure_le_lem_454) (le fun μ _ => γ.convex_measure_le_lem_3672 μ) (B.convex_measure_eq_lem_100 _ _) matrix_linear_eq_zero_lem_1342
    (convex_measure_prop_lem_126 hW (smul _ _) (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_746 _)) (convex_measure_prop_lem_126 hW' (smul _ _) (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_746 _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).convex_measure_eq_lem_6218 s).symm
theorem convex_measure_mem_lem_42 (γ : ConvexMeasureNs884) : (B.convex_measure_ne_zero_lem_166 γ).S ^ 2 = γ.integralDef_32 B.m := by
  rw [← ConvexMeasureNs34.convex_measure_eq_lem_98 (B.convex_measure_ne_zero_lem_166 γ), ← convex_measure_eq_lem_1792 hM _ 1 (linear_recurrence_le_lem p OnePoint.infty), B.convex_measure_eq_lem_988 hM, convex_measure_eq_lem_1862,
    ← convex_measure_le_lem_4158, B.integral_eq_lem_164, ← integral_div]
  refine B.integral_eq_lem_408 fun μ hμ => ?_
  rw [← γ.convex_measure_eq_zero_lem_308 hμ]
  change ((2 * (γ.primePrimeDef_36.1 μ + γ.primeDef_106.1 μ) : ℝ≥0) * (2 * (γ.primePrimeDef_36.1 μ + γ.primeDef_106.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem convex_measure_prop_lem_1052 {γ δ : ConvexMeasureNs884} (hδ : (B.convex_measure_ne_zero_lem_166 δ).ConvexMeasureNs1760) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - ConvexMeasureNs884.logPrimeDef_8 p (γ.1 μ) μ) ^ 2) :
    ConvexMeasureNs2172 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 δ) := by
  refine ⟨B.convex_measure_eq_lem_100 γ δ, hδ, (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) dist_nonneg).1 ?_⟩
  change (B.convex_measure_ne_zero_lem_166 γ).S ^ 2 = abelian_heights_eq_lem_3072 _ _ ^ 2
  have e : γ.integralDef_32 B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.integral_eq_lem_408 fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.convex_measure_mem_lem_42 hM, convex_measure_eq_lem_4760 (B.convex_measure_eq_lem_100 γ δ), e, integral_eq_lem_58, convex_measure_le_lem_4158, convex_measure_le_lem_4158]
  ring
theorem convex_measure_eq_lem_4942 (γ : ConvexMeasureNs884) : ConvexMeasureNs2172 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2) :=
  B.convex_measure_prop_lem_1052 hM (B.convex_measure_eq_lem_2362 hM γ) fun _ hμ => by rw [γ.convex_measure_le_lem_24 hμ]
set_option linter.unusedSectionVars false in
theorem convex_measure_lt_lem_82 (γ : ConvexMeasureNs884) (i) : norm_integral_eq_of_measurable_lem (B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 i) ^ 2 = γ.integralDef_32 B.m / 2 := by
  rw [integral_eq_lem_134, ConvexMeasureNs884.integralDef_32, ← integral_div]
  exact B.integral_eq_lem_408 fun μ hμ => by rw [← γ.convex_measure_eq_zero_lem_1118 hμ]; ring
theorem convex_measure_prop_lem_626 {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    ConvexMeasureNs2172 (B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2) (B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l').primePrimeDef_2) := by
  refine B.convex_measure_prop_lem_1052 hM (B.convex_measure_eq_lem_2362 hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [ConvexMeasureNs884.convex_measure_le_lem_24 _ hμ, ConvexMeasureNs884.convex_measure_le_lem_24 _ hμ]
  simp only [ConvexMeasureNs884.const]
  rw [ConvexMeasureNs884.convex_measure_eq_lem_618 (t := l) h0 hμ0]
  rcases ConvexMeasureNs884.convex_measure_eq_lem_1750 (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem log_integral_eq_lem_20 (l : ℝ≥0) (hl : 0 < l) : norm_integral_eq_of_measurable_lem (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [convex_measure_eq_lem_1792 hM, ← (B.convex_measure_mem_lem_398 l).S hM, B.convex_measure_mem_lem_42 hM]
  simp only [ConvexMeasureNs884.integralDef_32, ConvexMeasureNs884.const, ConvexMeasureNs884.logPrimeDef_8, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end ConvexMeasureNs1978

end PlacedTensorLiouville.MatrixLinearNs370
