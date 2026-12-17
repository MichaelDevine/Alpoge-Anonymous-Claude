module

public import Proofs.Measure.MeasurePolyFilterLe
import Proofs.Polynomial.PolyZmodPrime2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256

section Real
variable {p : ℕ} [Fact p.Prime]
theorem zmod_tendsto_lt_of_finset_lem (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, auxDef_13083 (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (aux_sym_2569 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, polyCoeffEvalDef_11 (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := AuxNs6564.tendsto_nhds_exists_of_zmod_lem ω N
  have ht : ∀ f g : ℕ → (ZMod p)[X], (∀ e, auxDef_13083 (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (aux_sym_2569 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [AuxNs6564.aux_eq_lem_12561 (h e)]
  by_cases h0 : 0 < δ
  · obtain ⟨φ, hφ⟩ := AuxNs6564.zmod_eventually_eq_of_tendsto_lem ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
def aux_sym_3839 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 := (zmod_tendsto_lt_of_finset_lem N ω).choose
def zmodNnrealFinsetDef_21 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (zmod_tendsto_lt_of_finset_lem N ω).choose_spec.choose
abbrev aux_sym_10664 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := aux_sym_3839 N fun _ => ω
abbrev aux_decl_26 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) := zmodNnrealFinsetDef_21 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_eventually_lt_of_zmod_lem (f g : ℕ → (ZMod p)[X]) (h : ∀ e, auxDef_13083 (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (aux_sym_2569 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (aux_sym_3839 N ω)) ∧
      (0 < aux_sym_3839 N ω → ∀ᶠ e in atTop, polyCoeffEvalDef_11 (f e) (g e) = zmodNnrealFinsetDef_21 N ω) :=
  (zmod_tendsto_lt_of_finset_lem N ω).choose_spec.choose_spec f g h
private theorem tendsto_nhds_lem_138 : Tendsto (fun e => (AuxNs6564.polyFinsetDef_2 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (aux_sym_3839 N ω)) := by
  obtain ⟨F, G, h⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  exact (tendsto_eventually_lt_of_zmod_lem N ω F G h).1.congr fun e => by rw [AuxNs6564.aux_eq_lem_12561 (h e)]
theorem eq_of_zmod_tendsto_lem {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (aux_sym_2569 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) / p ^ e)
      atTop (𝓝 δ)) : (aux_sym_3839 N ω : ℝ) = δ ∧ zmodNnrealFinsetDef_21 N ω = polyCoeffEvalDef_11 f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hp : ∀ᶠ e in atTop, 0 < aux_sym_2569 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (AuxNs6564.aux_lt_lem_883 e)).1 he
  have aux_sym_5513 : (aux_sym_3839 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_nhds_lem_138 N ω) hl ?_
    filter_upwards [hp] with e he
    rw [AuxNs6564.aux_eq_lem_12561 (AuxNs6564.aux_lem_30609 (AuxNs6564.of_zmod_lem_112 ω e) (hc e) he)]
  refine ⟨aux_sym_5513, ?_⟩
  obtain ⟨F, G, hFG⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  have h0 : 0 < aux_sym_3839 N ω := NNReal.coe_pos.1 (aux_sym_5513 ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((tendsto_eventually_lt_of_zmod_lem N ω F G hFG).2 h0).and hp).exists
  rw [← h1, AuxNs6564.aux_eq_lem_396 (AuxNs6564.of_zmod_lem_112 ω e) (hFG e) (hc e) h2, AuxNs6564.eq_of_zmod_lem_28]
theorem sum_le_lem_360 : |(aux_sym_3839 N ω : ℝ) - aux_sym_3839 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| :=
  le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_138 N ω).sub (tendsto_nhds_lem_138 N ω')).abs (AuxNs6564.tendsto_nhds_mem_of_zmod_lem ω ω')
    fun e => AuxNs6564.sum_le_lem_165 (AuxNs6564.of_zmod_lem_112 ω' e) (AuxNs6564.of_zmod_lem_112 ω e) e 0
theorem aux_sym_5000 (h : zmodNnrealFinsetDef_21 N ω ≠ zmodNnrealFinsetDef_21 N ω') :
    min (aux_sym_3839 N ω) (aux_sym_3839 N ω') = 0 ∨ (aux_sym_3839 N ω : ℝ) + aux_sym_3839 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  obtain ⟨F', G', h_step_14507⟩ := AuxNs6564.zmod_exists_lem_2 ω' N
  obtain ⟨t, hφ⟩ := tendsto_eventually_lt_of_zmod_lem N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_eventually_lt_of_zmod_lem N ω' F' G' h_step_14507
  refine le_of_tendsto_of_tendsto (t.add t') (AuxNs6564.tendsto_nhds_mem_of_zmod_lem ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he aux_sym_7719
  have hle := (AuxNs6564.aux_le_lem_3848 (AuxNs6564.of_zmod_lem_112 ω' e) (h_step_14507 e) (hFG e).1).resolve_left
    fun aux_sym_6589 => h (he.symm.trans (aux_sym_6589.symm.trans aux_sym_7719))
  have hle' : (aux_sym_2569 (wt p ω' e) N (F e) (G e) : ℝ) / p ^ e ≤ -(aux_sym_2569 (wt p ω' e) N (F' e) (G' e) / p ^ e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (AuxNs6564.aux_lt_lem_883 e).le
  have hlip := AuxNs6564.sum_le_of_zmod_lem_5 (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
theorem sum_le_lem_209 : aux_sym_3839 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (tendsto_eventually_lt_of_zmod_lem N ω F G hFG).1 fun e => ?_
  have h : (aux_sym_2569 (wt p ω e) N (F e) (G e) : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) := by
    exact_mod_cast AuxNs6564.aux_sym_2644 (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (AuxNs6564.aux_lt_lem_883 e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => AuxNs6564.aux_sym_6537 ω e v
theorem aux_lt_lem_818 : aux_sym_3839 N (fun v => p * ω v) = p * aux_sym_3839 N ω ∧
    (0 < aux_sym_3839 N ω → zmodNnrealFinsetDef_21 N (fun v => p * ω v) = zmodNnrealFinsetDef_21 N ω) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, G, hFG⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  obtain ⟨t, hφ⟩ := tendsto_eventually_lt_of_zmod_lem N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendsto_eventually_lt_of_zmod_lem N (fun v => p * ω v) (fun e => F (e + 1)) (fun e => G (e + 1))
    fun e => AuxNs6564.aux_lem_18987 ω e ▸ hFG (e + 1)
  have hδ : aux_sym_3839 N (fun v => p * ω v) = p * aux_sym_3839 N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_
    have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [AuxNs6564.aux_lem_18987, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real

end aux_sym_4249.aux_sym_1256
