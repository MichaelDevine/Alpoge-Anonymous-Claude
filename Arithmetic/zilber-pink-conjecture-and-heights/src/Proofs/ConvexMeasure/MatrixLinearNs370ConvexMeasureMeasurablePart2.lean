module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs884Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart40
import Proofs.ConvexMeasure.ConvexMeasureNs1426ConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs884Measurable78Part2
import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEqPart4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
namespace ConvexMeasureNs1978
open ConvexMeasureNs34 ConvexMeasureNs1426
variable [IsAlgClosed K] (hM : M.mass_2 = 1) {X : ConvexMeasureNs34 a} (B : ConvexMeasureNs1978 X)
include hM
private theorem convex_measure_prop_of_measurable_lem_46 (γ : ConvexMeasureNs884) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ}
    (h : A ⊆ γ.IsSubmoduleIffPred n) : (B.convex_measure_ne_zero_lem_166 (γ.on hA)).ConvexMeasureNs1760 := by
  refine ((B.prop_fld_442 A _ fun _ => rfl).convex_measure_ne_zero_lem_150 hM n).congr hM
    (tensor_liouville_eq_lem_148 (B.convex_measure_prop_lem_640 (γ := (ConvexMeasureNs884.polynomial_rings_eq_lem_6 (p := p)).on hA) fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    exact NNReal.eq <| by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith [hμ.1]), h hμA]; push_cast; ring
  · simp [hμA]
private theorem convex_measure_eq_lem_650 (γ : ConvexMeasureNs884) (s : Finset ℤ)
    (hs : MeasurableSet (⋃ n ∈ s, γ.IsSubmoduleIffPred n)) : (B.convex_measure_ne_zero_lem_166 (γ.on hs)).ConvexMeasureNs1760 := by
  induction s using Finset.induction_on with
  | empty =>
    refine (tendsto_abs_lt_lem hM (B.convex_measure_ne_zero_lem_166 γ)).congr hM (tensor_liouville_eq_lem_148 (B.convex_measure_prop_lem_640 fun μ _ => ?_))
    simp [ConvexMeasureNs884.on]
  | insert n s hn ih =>
    have hA := s.measurableSet_biUnion fun n _ => γ.measurable_prime_lt_lem_2 n
    have hd : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ ∉ γ.IsSubmoduleIffPred n ∩ ⋃ m ∈ s, γ.IsSubmoduleIffPred m := fun μ hμ ⟨hn', hs⟩ => by
      obtain ⟨m, hm, hs⟩ := Set.mem_iUnion₂.1 hs
      have hp := ConvexMeasureNs884.measurable_lt_lem_8 (p := p)
      refine hn (zpow_right_injective₀ (by linarith) hp.ne' (mul_left_cancel₀ ?_
        ((hn' : _ = _).symm.trans hs)) ▸ hm)
      linarith [hμ.1]
    revert hs
    rw [Finset.set_biUnion_insert]
    refine fun _ => ConvexMeasureNs1760.core_arithmetic_prop_lem_8 hM (B.convex_measure_prop_lem_230 (γ := γ.on (γ.measurable_prime_lt_lem_2 n))
      (γ' := γ.on hA) fun μ hμ => Set.indicator_union_of_notMem_inter (hd μ hμ) γ.1) ?_
      (convex_measure_prop_of_measurable_lem_46 hM B γ _ subset_rfl) (ih _)
    rw [B.integral_eq_lem_164, ← integral_zero ℝ ℝ]
    refine B.integral_eq_lem_408 fun μ hμ => ?_
    change ((Set.indicator _ γ.1 μ : ℝ≥0) : ℝ) * (Set.indicator _ γ.1 μ : ℝ≥0) = 0
    by_cases h : μ ∈ γ.IsSubmoduleIffPred n
    · simp [Set.indicator_of_notMem fun h' => hd μ hμ ⟨h, h'⟩]
    · simp [h]
omit [IsAlgClosed K] hM in
private theorem convex_measure_eq_of_measurable_lem_32 (γ : ConvexMeasureNs884) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    MatrixLinearNs2860 (fun n => B.convex_measure_ne_zero_lem_166 (γ.on (hA n))) (B.convex_measure_ne_zero_lem_166 γ) := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  have hI := tendsto_integral_of_dominated_convergence (f := 0) (fun _ => (C : ℝ) ^ 2)
    (fun n => (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const
      2).aestronglyMeasurable) (integrable_const _) (fun n => B.integrable_prime_eq_zero_lem_2.mono fun μ hμ => ?_)
    (B.integrable_prime_eq_zero_lem_2.mono fun μ hμ => ?_)
  · have hs := hI.sqrt
    simp only [Pi.zero_apply, integral_zero, Real.sqrt_zero] at hs
    exact ⟨tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.integral_eq_lem_174 (γ.on (hA n)) γ).1).symm.trans (Real.sqrt_sq dist_nonneg)),
      tendsto_iff_dist_tendsto_zero.2 (hs.congr fun n =>
        (congrArg Real.sqrt (B.integral_eq_lem_174 (γ.on (hA n)) γ).2).symm.trans (Real.sqrt_sq dist_nonneg))⟩
  · have h₁ : (((A n).indicator γ.1 μ : ℝ≥0) : ℝ) ≤ γ.1 μ :=
      NNReal.coe_le_coe.2 (Set.indicator_le_self _ _ μ)
    have h₂ : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (((A n).indicator γ.1 μ : ℝ≥0) - γ.1 μ : ℝ) ^ 2 ≤ _
    nlinarith [((A n).indicator γ.1 μ).2]
  · rcases h μ hμ with h0 | matrix_linear_eq_of_mvpoly_poly_lem_12
    · simp [ConvexMeasureNs884.on, Set.indicator, h0]
    · exact tendsto_const_nhds.congr' (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun n hn => by simp [ConvexMeasureNs884.on, hn])
theorem convex_measure_prop_lem_586 (γ : ConvexMeasureNs884)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.convex_measure_ne_zero_lem_166 γ).ConvexMeasureNs1760 := by
  have hA := fun N : ℕ =>
    (Finset.Icc (-(N : ℤ)) N).measurableSet_biUnion fun n _ => γ.measurable_prime_lt_lem_2 n
  have hl := convex_measure_eq_of_measurable_lem_32 B γ hA fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ =>
    (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hn⟩
  exact ConvexMeasureNs1760.convex_measure_prop_of_tendsto_lem_14 hM (fun N => convex_measure_eq_lem_650 hM B γ _ _) hl.1 hl.2
theorem convex_measure_eq_lem_2362 (γ : ConvexMeasureNs884) : (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).ConvexMeasureNs1760 :=
  convex_measure_prop_lem_586 hM B γ.primePrimeDef_2 fun _ => γ.convex_measure_eq_lem_3692
theorem convex_measure_eq_lem_988 (γ : ConvexMeasureNs884) (s) :
    (B.convex_measure_ne_zero_lem_166 γ).star 1 (linear_recurrence_le_lem p s) = (B.convex_measure_ne_zero_lem_166 ((γ.primePrimeDef_36.add γ.primeDef_106).smul 2)).convex_measure_eq_lem_6218 s := by
  have le : ∀ {δ δ' : ConvexMeasureNs884} {c : ℝ≥0}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      Le (B.convex_measure_ne_zero_lem_166 δ) (c • B.convex_measure_ne_zero_lem_166 δ') := fun {δ δ' c} h =>
    (B.convex_measure_eq_lem_20 (γ' := δ'.smul c) h).congr (tensor_liouville_eq_lem_746 _) (B.convex_measure_prop_lem_640 fun _ _ => rfl)
  rw [(B.convex_measure_prop_lem_230 (γ := γ.primeDef_106.smul 2) (γ' := γ.primePrimeDef_36.smul 2) (h_step_hyp_36504 := (γ.primePrimeDef_36.add γ.primeDef_106).smul 2)
    fun _ _ => (mul_add _ _ _).trans (add_comm _ _)).convex_measure_eq_lem_6218 s]
  refine convex_measure_eq_lem_6932 hM (convex_measure_eq_lem_2362 hM B γ) (B.convex_measure_eq_lem_20 fun _ => γ.convex_measure_le_lem_28)
    (le fun _ => γ.core_arithmetic_eventually_lem) (le fun _ => γ.convex_measure_le_lem_454) (le fun μ _ => γ.convex_measure_le_lem_3672 μ)
    (B.convex_measure_eq_lem_100 _ _) ?_ (convex_measure_prop_lem_126 (B.add _ _ _ fun _ => rfl) (B.smul _ γ _ fun _ => rfl)
      (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_746 _))
    (convex_measure_prop_lem_126 (B.convex_measure_prop_lem_230 (γ := γ.primePrimeDef_2.smul 2) (γ' := γ.primeDef_106.smul 2)
      (h_step_hyp_36504 := (γ.smul ((p : ℝ≥0) + 1)).add (γ.primePrimeDef_36.smul 2)) fun _ => γ.core_arithmetic_eq_lem_304)
      (B.smul _ _ _ fun _ => rfl) (tensor_liouville_eq_lem_746 _) (tensor_liouville_eq_lem_746 _)) s
  rw [B.integral_eq_lem_164, ← integral_zero ℝ ℝ]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  change ((2 * γ.primeDef_106.1 μ : ℝ≥0) : ℝ) * ((2 * γ.primePrimeDef_36.1 μ : ℝ≥0) : ℝ) = 0
  rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.abs_eq_zero_lem_60, mul_zero, NNReal.coe_zero]
theorem convex_measure_mem_lem_42 (γ : ConvexMeasureNs884) : (B.convex_measure_ne_zero_lem_166 γ).S ^ 2 = γ.integralDef_32 B.m := by
  rw [ConvexMeasureNs34.S, show (OnePoint.infty : OnePoint K) = linear_recurrence_le_lem p OnePoint.infty by simp [linear_recurrence_le_lem],
    convex_measure_eq_lem_988 hM B, convex_measure_eq_lem_1862, ← convex_measure_le_lem_4158, B.integral_eq_lem_164, ConvexMeasureNs884.integralDef_32, ← integral_div]
  refine B.integral_eq_lem_408 fun μ hμ => ?_
  dsimp only [ConvexMeasureNs884.smul, ConvexMeasureNs884.add]
  push_cast
  linear_combination 2 * γ.convex_measure_eq_zero_lem_308 hμ
private theorem convex_measure_prop_lem_1052 {γ δ : ConvexMeasureNs884} (hδ : (B.convex_measure_ne_zero_lem_166 δ).ConvexMeasureNs1760) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - ConvexMeasureNs884.logPrimeDef_8 p (γ.1 μ) μ) ^ 2) :
    ConvexMeasureNs2172 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 δ) := by
  refine ⟨B.convex_measure_eq_lem_100 γ δ, hδ, (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) dist_nonneg).1 ?_⟩
  have hx : γ.integralDef_32 B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [ConvexMeasureNs884.integralDef_32, ← integral_div]
    exact B.integral_eq_lem_408 fun μ hμ => by rw [← h μ hμ]; ring
  change (B.convex_measure_ne_zero_lem_166 γ).S ^ 2 = abelian_heights_eq_lem_3072 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 δ) ^ 2
  rw [convex_measure_mem_lem_42 hM B, hx, B.integral_eq_lem_58, convex_measure_eq_lem_4760 (B.convex_measure_eq_lem_100 γ δ), ← convex_measure_le_lem_4158, ← convex_measure_le_lem_4158]
  ring
theorem convex_measure_eq_lem_4942 (γ : ConvexMeasureNs884) : ConvexMeasureNs2172 (B.convex_measure_ne_zero_lem_166 γ) (B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2) :=
  convex_measure_prop_lem_1052 hM B (convex_measure_eq_lem_2362 hM B γ) fun μ hμ => by rw [γ.convex_measure_le_lem_24 hμ]
set_option linter.unusedSectionVars false in
theorem convex_measure_lt_lem_82 (γ : ConvexMeasureNs884) (i) : norm_integral_eq_of_measurable_lem (B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 i) ^ 2 = γ.integralDef_32 B.m / 2 := by
  rw [B.integral_eq_lem_134, ConvexMeasureNs884.integralDef_32, ← integral_div]
  exact B.integral_eq_lem_408 fun μ hμ => by rw [← γ.convex_measure_eq_zero_lem_1118 hμ]; ring
theorem convex_measure_prop_lem_626 {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    ConvexMeasureNs2172 (B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2) (B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l').primePrimeDef_2) := by
  refine convex_measure_prop_lem_1052 hM B (convex_measure_eq_lem_2362 hM B _) fun μ hμ => ?_
  have hμ0 : (0 : ℝ) < μ := one_pos.trans_le hμ.1
  have hl : (0 : ℝ) < l := h0
  rw [ConvexMeasureNs884.convex_measure_le_lem_24 _ hμ, ConvexMeasureNs884.convex_measure_le_lem_24 _ hμ]
  dsimp only [ConvexMeasureNs884.const]
  rw [ConvexMeasureNs884.convex_measure_eq_lem_618 hl hμ0]
  rcases ConvexMeasureNs884.convex_measure_eq_lem_1750 (t' := l') hl hμ0 (by exact_mod_cast h) (by exact_mod_cast h') with e | e
    <;> rw [e]; ring
theorem log_integral_eq_lem_20 (l : ℝ≥0) (hl : 0 < l) : norm_integral_eq_of_measurable_lem (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [convex_measure_eq_lem_116 hM X l, ← (B.convex_measure_mem_lem_398 l).star hM]
  change (B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l)).S ^ 2 = _
  rw [convex_measure_mem_lem_42 hM B, ConvexMeasureNs884.integralDef_32]
  exact integral_congr_ae (.of_forall fun μ => by
    dsimp only [ConvexMeasureNs884.const]; rw [ConvexMeasureNs884.logPrimeDef_8, ite_eq_right (by exact_mod_cast hl.ne')])
end ConvexMeasureNs1978
end PlacedTensorLiouville.MatrixLinearNs370
