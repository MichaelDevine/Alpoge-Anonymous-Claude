module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22
import Proofs.CoreArithmetic.CoreArithmeticWeightsNsWeightsCoreArithmeticEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370

section Real
variable {p : ℕ} [Fact p.Prime]
theorem tendsto_zmod_eventually_lem (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsCoprimeLePred18 (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (convexMeasureDef_200 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, coeffDef_78 (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := CoreArithmeticWeightsNs.tendsto_eq_of_zmod_lem_2 ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, IsCoprimeLePred18 (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (convexMeasureDef_200 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [CoreArithmeticWeightsNs.abs_sum_le_lem_188 (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := CoreArithmeticWeightsNs.zmod_eventually_of_tendsto_lem ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def zmodZmodDef_106 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (tendsto_zmod_eventually_lem N ω).choose
def zmodZmodDef_230 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (tendsto_zmod_eventually_lem N ω).choose_spec.choose
abbrev zmodZmodDef_264 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := zmodZmodDef_106 N fun _ => ω
abbrev val_exists_lem (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := zmodZmodDef_230 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_eventually_of_zmod_lem (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsCoprimeLePred18 (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (convexMeasureDef_200 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (zmodZmodDef_106 N ω)) ∧
      (0 < zmodZmodDef_106 N ω → ∀ᶠ e in atTop, coeffDef_78 (f e) (g e) = zmodZmodDef_230 N ω) :=
  (tendsto_zmod_eventually_lem N ω).choose_spec.choose_spec f g h
private theorem tendsto_eq_lem_264 : Tendsto (fun e => (CoreArithmeticWeightsNs.IsCoprimeAbsExistsPred (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (zmodZmodDef_106 N ω)) := by
  obtain ⟨F, G, h⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  exact (tendsto_eventually_of_zmod_lem N ω F G h).1.congr fun e => by rw [CoreArithmeticWeightsNs.abs_sum_le_lem_188 (h e)]
theorem convex_measure_eq_of_tendsto_coprime_lem {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (convexMeasureDef_200 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (zmodZmodDef_106 N ω : ℝ) = δ ∧ zmodZmodDef_230 N ω = coeffDef_78 f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < convexMeasureDef_200 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e)).1 he
  have prop_fld_1140 : (zmodZmodDef_106 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_eq_lem_264 N ω) hl ?_
    filter_upwards [hp] with e he
    rw [CoreArithmeticWeightsNs.abs_sum_le_lem_188 (CoreArithmeticWeightsNs.combinatorics_graph_eq_of_coprime_lem_10 (CoreArithmeticWeightsNs.zmod_le_lem_60 ω e) (hc e) he)]
  refine ⟨prop_fld_1140, ?_⟩
  obtain ⟨F, G, hFG⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  have h0 : 0 < zmodZmodDef_106 N ω := NNReal.coe_pos.1 (prop_fld_1140 ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((tendsto_eventually_of_zmod_lem N ω F G hFG).2 h0).and hp).exists
  rw [← h1, CoreArithmeticWeightsNs.combinatorics_graph_eq_of_coprime_lem (CoreArithmeticWeightsNs.zmod_le_lem_60 ω e) (hFG e) (hc e) h2, CoreArithmeticWeightsNs.core_arithmetic_eq_of_zmod_lem_20]
theorem abs_sum_eq_zero_lem_14 : |(zmodZmodDef_106 N ω : ℝ) - zmodZmodDef_106 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_eq_lem_264 N ω).sub (tendsto_eq_lem_264 N ω')).abs (CoreArithmeticWeightsNs.tendsto_abs_mem_of_zmod_lem ω ω')
    fun e => CoreArithmeticWeightsNs.abs_sum_le_lem_82 (CoreArithmeticWeightsNs.zmod_le_lem_60 ω' e) (CoreArithmeticWeightsNs.zmod_le_lem_60 ω e) e 0
theorem abs_sum_eq_zero_lem_4 (h : zmodZmodDef_230 N ω ≠ zmodZmodDef_230 N ω') :
    min (zmodZmodDef_106 N ω) (zmodZmodDef_106 N ω') = 0 ∨ (zmodZmodDef_106 N ω : ℝ) + zmodZmodDef_106 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  obtain ⟨F', G', h_step_hyp_16470⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω' N
  obtain ⟨t, hφ⟩ := tendsto_eventually_of_zmod_lem N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_eventually_of_zmod_lem N ω' F' G' h_step_hyp_16470
  refine le_of_tendsto_of_tendsto (t.add t') (CoreArithmeticWeightsNs.tendsto_abs_mem_of_zmod_lem ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he matrix_linear_eq_zero_lem_1192
  have hle := (CoreArithmeticWeightsNs.combinatorics_graph_le_of_coprime_lem_4 (CoreArithmeticWeightsNs.zmod_le_lem_60 ω' e) (h_step_hyp_16470 e) (hFG e).1).resolve_left
    fun core_arithmetic_eq_lem_15176 => h (he.symm.trans (core_arithmetic_eq_lem_15176.symm.trans matrix_linear_eq_zero_lem_1192))
  have hle' : (convexMeasureDef_200 (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(convexMeasureDef_200 (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e).le
  have hlip := CoreArithmeticWeightsNs.abs_sum_le_of_zmod_lem_8 (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem sum_le_lem_710 : zmodZmodDef_106 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (tendsto_eventually_of_zmod_lem N ω F G hFG).1 fun e => ?_
  have h : (convexMeasureDef_200 (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast CoreArithmeticWeightsNs.sum_le_lem_344 (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => CoreArithmeticWeightsNs.core_arithmetic_le_lem_4040 ω e v
theorem convex_measure_lt_lem_240 : zmodZmodDef_106 N (fun v => p * ω v) = p * zmodZmodDef_106 N ω ∧
    (0 < zmodZmodDef_106 N ω → zmodZmodDef_230 N (fun v => p * ω v) = zmodZmodDef_230 N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  obtain ⟨t, hφ⟩ := tendsto_eventually_of_zmod_lem N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_eventually_of_zmod_lem N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => CoreArithmeticWeightsNs.linear_recurrence_prop_lem_98 ω e ▸ hFG (e + 1)
  have hδ : zmodZmodDef_106 N (fun v => p * ω v) = p * zmodZmodDef_106 N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [CoreArithmeticWeightsNs.linear_recurrence_prop_lem_98, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end PlacedTensorLiouville.MatrixLinearNs370
