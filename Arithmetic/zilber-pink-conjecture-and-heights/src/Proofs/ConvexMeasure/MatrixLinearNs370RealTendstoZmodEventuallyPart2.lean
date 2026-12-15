module

public import Proofs.ConvexMeasure.MatrixLinearNs370SplitSumExists22Part2
import Proofs.CoreArithmetic.CoreArithmeticWeightsNsWeightsCoreArithmetic3872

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
  obtain ⟨φ, hφ⟩ : ∃ φ : OnePoint (ZMod p) → OnePoint (ZMod p), 0 < δ → ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsCoprimeLePred18 (wt p ω e) N (f e) (g e)) → ∀ᶠ e in atTop, coeffDef_78 (f e) (g e) = φ := by
    by_cases h0 : 0 < δ
    · exact (CoreArithmeticWeightsNs.zmod_eventually_of_tendsto_lem ω hδ (NNReal.coe_pos.2 h0)).imp fun _ h _ => h
    · exact ⟨id, fun h => absurd h h0⟩
  exact ⟨δ, φ, fun f g hb => ⟨hδ.congr fun e => by rw [CoreArithmeticWeightsNs.abs_sum_le_lem_188 (hb e)], (hφ · f g hb)⟩⟩
def zmodZmodDef_106 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (tendsto_zmod_eventually_lem N ω).choose
def zmodZmodDef_230 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (tendsto_zmod_eventually_lem N ω).choose_spec.choose
abbrev zmodZmodDef_264 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := zmodZmodDef_106 N fun _ => ω
abbrev val_exists_lem (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  zmodZmodDef_230 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_eventually_of_zmod_lem (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsCoprimeLePred18 (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (convexMeasureDef_200 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (zmodZmodDef_106 N ω)) ∧
      (0 < zmodZmodDef_106 N ω → ∀ᶠ e in atTop, coeffDef_78 (f e) (g e) = zmodZmodDef_230 N ω) :=
  (tendsto_zmod_eventually_lem N ω).choose_spec.choose_spec f g h
private theorem tendsto_eq_lem_264 :
    Tendsto (fun e => (CoreArithmeticWeightsNs.IsCoprimeAbsExistsPred (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (zmodZmodDef_106 N ω)) := by
  obtain ⟨F, G, hb⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  exact (tendsto_eventually_of_zmod_lem N ω F G hb).1.congr fun e => by rw [CoreArithmeticWeightsNs.abs_sum_le_lem_188 (hb e)]
theorem convex_measure_eq_of_tendsto_coprime_lem {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (convexMeasureDef_200 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (zmodZmodDef_106 N ω : ℝ) = δ ∧ zmodZmodDef_230 N ω = coeffDef_78 f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hpos : ∀ᶠ e in atTop, 0 < convexMeasureDef_200 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) :=
    (hl.eventually_const_lt hδ).mono fun e he => by
      exact_mod_cast (div_pos_iff_of_pos_right (CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e)).1 he
  have hd : (zmodZmodDef_106 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique (tendsto_eq_lem_264 N ω) (hl.congr' (hpos.mono fun e he => ?_))
    dsimp only
    rw [CoreArithmeticWeightsNs.abs_sum_le_lem_188 (CoreArithmeticWeightsNs.combinatorics_graph_eq_of_coprime_lem_10 (CoreArithmeticWeightsNs.zmod_le_lem_60 ω e) (hc e) he)]
  obtain ⟨F, G, hb⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  have hφ := (tendsto_eventually_of_zmod_lem N ω F G hb).2 (by rw [← NNReal.coe_pos, hd]; exact hδ)
  obtain ⟨e, he, hp⟩ := (hφ.and hpos).exists
  refine ⟨hd, ?_⟩
  rw [← he, CoreArithmeticWeightsNs.combinatorics_graph_eq_of_coprime_lem (CoreArithmeticWeightsNs.zmod_le_lem_60 ω e) (hb e) (hc e) hp,
    CoreArithmeticWeightsNs.core_arithmetic_eq_of_zmod_lem_20]
private theorem abs_sum_mem_of_zmod_lem (a a' : OnePoint (ZMod p) → ℕ) (e : ℕ) :
    ∑ v ∈ N, |(a v : ℝ) / p ^ e - (a' v : ℝ) / p ^ e| =
      ((∑ v ∈ N, |(a v : ℤ) - a' v| : ℤ) : ℝ) / p ^ e := by
  push_cast
  simp_rw [Finset.sum_div, ← sub_div, abs_div, abs_of_pos (CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e)]
theorem abs_sum_eq_zero_lem_14 : |(zmodZmodDef_106 N ω : ℝ) - zmodZmodDef_106 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine le_of_tendsto_of_tendsto' ((tendsto_eq_lem_264 N ω).sub (tendsto_eq_lem_264 N ω')).abs
    (CoreArithmeticWeightsNs.tendsto_abs_mem_of_zmod_lem ω ω') fun e => ?_
  simpa only [add_zero] using
    CoreArithmeticWeightsNs.abs_sum_le_lem_82 (N := N) (CoreArithmeticWeightsNs.zmod_le_lem_60 ω' e) (CoreArithmeticWeightsNs.zmod_le_lem_60 ω e) e 0
theorem abs_sum_eq_zero_lem_4 (h : zmodZmodDef_230 N ω ≠ zmodZmodDef_230 N ω') :
    min (zmodZmodDef_106 N ω) (zmodZmodDef_106 N ω') = 0 ∨
      (zmodZmodDef_106 N ω : ℝ) + zmodZmodDef_106 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hb⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  obtain ⟨F', G', hb'⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω' N
  have ev := ((tendsto_eventually_of_zmod_lem N ω F G hb).2 h1).and ((tendsto_eventually_of_zmod_lem N ω' F' G' hb').2 h2)
  refine le_of_tendsto_of_tendsto ((tendsto_eq_lem_264 N ω).add (tendsto_eq_lem_264 N ω'))
    (CoreArithmeticWeightsNs.tendsto_abs_mem_of_zmod_lem ω ω') (ev.mono fun e ⟨e1, e2⟩ => ?_)
  have h3 := (CoreArithmeticWeightsNs.combinatorics_graph_le_of_coprime_lem_4 (CoreArithmeticWeightsNs.zmod_le_lem_60 ω' e) (hb' e) (hb e).1).resolve_left
    (by rw [e1, e2]; exact h.symm)
  have h4 := (abs_le.1 (abs_sum_le_lem_222 (wt p ω e) (wt p ω' e) N (F e) (G e))).2
  dsimp only
  rw [abs_sum_mem_of_zmod_lem, CoreArithmeticWeightsNs.abs_sum_le_lem_188 (hb e), CoreArithmeticWeightsNs.abs_sum_le_lem_188 (hb' e), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e).le
  exact_mod_cast (by linarith : convexMeasureDef_200 (wt p ω e) N (F e) (G e) +
    convexMeasureDef_200 (wt p ω' e) N (F' e) (G' e) ≤ ∑ v ∈ N, |(wt p ω e v : ℤ) - wt p ω' e v|)
theorem sum_le_lem_710 : zmodZmodDef_106 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hb⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto_of_tendsto' (tendsto_eq_lem_264 N ω)
    (tendsto_finsetSum N fun v _ => CoreArithmeticWeightsNs.tendsto_eq_of_zmod_lem_6 ω v) fun e => ?_
  rw [CoreArithmeticWeightsNs.abs_sum_le_lem_188 (hb e), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e).le
  exact_mod_cast CoreArithmeticWeightsNs.sum_le_lem_344 (wt p ω e) N (F e) (G e)
theorem convex_measure_lt_lem_240 : zmodZmodDef_106 N (fun v => p * ω v) = p * zmodZmodDef_106 N ω ∧
    (0 < zmodZmodDef_106 N ω → zmodZmodDef_230 N (fun v => p * ω v) = zmodZmodDef_230 N ω) := by
  have h1 : (zmodZmodDef_106 N (fun v => p * ω v) : ℝ) = p * zmodZmodDef_106 N ω := by
    refine tendsto_nhds_unique (tendsto_eq_lem_264 N _)
      ((((tendsto_eq_lem_264 N ω).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_)
    simp only [Function.comp_apply, CoreArithmeticWeightsNs.linear_recurrence_prop_lem_98, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
  refine ⟨by exact_mod_cast h1, fun h0 => ?_⟩
  obtain ⟨F, G, hb⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  have hb1 : ∀ e, IsCoprimeLePred18 (wt p (fun v => p * ω v) e) N (F (e + 1)) (G (e + 1)) := fun e => by
    rw [CoreArithmeticWeightsNs.linear_recurrence_prop_lem_98]; exact hb (e + 1)
  have hpos : 0 < zmodZmodDef_106 N (fun v => p * ω v) := by
    rw [← NNReal.coe_pos, h1]
    exact mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (NNReal.coe_pos.2 h0)
  obtain ⟨e, he1, matrix_linear_eq_lem_6442⟩ := (((tendsto_eventually_of_zmod_lem N _ (F <| · + 1) (G <| · + 1) hb1).2 hpos).and
    ((tendsto_add_atTop_nat 1).eventually ((tendsto_eventually_of_zmod_lem N ω F G hb).2 h0))).exists
  exact he1.symm.trans matrix_linear_eq_lem_6442
end Real
end PlacedTensorLiouville.MatrixLinearNs370
