module

public import Proofs.Measure.MeasurePolyFilterLe5
import Proofs.Polynomial.PolyZmodPrimeExists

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
  obtain ⟨φ, hφ⟩ : ∃ φ : OnePoint (ZMod p) → OnePoint (ZMod p), 0 < δ → ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, auxDef_13083 (wt p ω e) N (f e) (g e)) → ∀ᶠ e in atTop, polyCoeffEvalDef_11 (f e) (g e) = φ := by
    by_cases h0 : 0 < δ
    · exact (AuxNs6564.zmod_eventually_eq_of_tendsto_lem ω hδ (NNReal.coe_pos.2 h0)).imp fun _ h _ => h
    · exact ⟨id, fun h => absurd h h0⟩
  exact ⟨δ, φ, fun f g hb => ⟨hδ.congr fun e => by rw [AuxNs6564.aux_eq_lem_12561 (hb e)], (hφ · f g hb)⟩⟩
def aux_sym_3839 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (zmod_tendsto_lt_of_finset_lem N ω).choose
def zmodNnrealFinsetDef_21 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (zmod_tendsto_lt_of_finset_lem N ω).choose_spec.choose
abbrev aux_sym_10664 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := aux_sym_3839 N fun _ => ω
abbrev aux_decl_26 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  zmodNnrealFinsetDef_21 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendsto_eventually_lt_of_zmod_lem (f g : ℕ → (ZMod p)[X]) (h : ∀ e, auxDef_13083 (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (aux_sym_2569 (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (aux_sym_3839 N ω)) ∧
      (0 < aux_sym_3839 N ω → ∀ᶠ e in atTop, polyCoeffEvalDef_11 (f e) (g e) = zmodNnrealFinsetDef_21 N ω) :=
  (zmod_tendsto_lt_of_finset_lem N ω).choose_spec.choose_spec f g h
private theorem tendsto_nhds_lem_138 :
    Tendsto (fun e => (AuxNs6564.polyFinsetDef_2 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (aux_sym_3839 N ω)) := by
  obtain ⟨F, G, hb⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  exact (tendsto_eventually_lt_of_zmod_lem N ω F G hb).1.congr fun e => by rw [AuxNs6564.aux_eq_lem_12561 (hb e)]
theorem eq_of_zmod_tendsto_lem {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (aux_sym_2569 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (aux_sym_3839 N ω : ℝ) = δ ∧ zmodNnrealFinsetDef_21 N ω = polyCoeffEvalDef_11 f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hpos : ∀ᶠ e in atTop, 0 < aux_sym_2569 (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) :=
    (hl.eventually_const_lt hδ).mono fun e he => by
      exact_mod_cast (div_pos_iff_of_pos_right (AuxNs6564.aux_lt_lem_883 e)).1 he
  have hd : (aux_sym_3839 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique (tendsto_nhds_lem_138 N ω) (hl.congr' (hpos.mono fun e he => ?_))
    dsimp only
    rw [AuxNs6564.aux_eq_lem_12561 (AuxNs6564.aux_lem_30609 (AuxNs6564.of_zmod_lem_112 ω e) (hc e) he)]
  obtain ⟨F, G, hb⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  have hφ := (tendsto_eventually_lt_of_zmod_lem N ω F G hb).2 (by rw [← NNReal.coe_pos, hd]; exact hδ)
  obtain ⟨e, he, hp⟩ := (hφ.and hpos).exists
  refine ⟨hd, ?_⟩
  rw [← he, AuxNs6564.aux_eq_lem_396 (AuxNs6564.of_zmod_lem_112 ω e) (hb e) (hc e) hp,
    AuxNs6564.eq_of_zmod_lem_28]
private theorem sum_mem_of_zmod_lem (a a' : OnePoint (ZMod p) → ℕ) (e : ℕ) :
    ∑ v ∈ N, |(a v : ℝ) / p ^ e - (a' v : ℝ) / p ^ e| =
      ((∑ v ∈ N, |(a v : ℤ) - a' v| : ℤ) : ℝ) / p ^ e := by
  push_cast
  simp_rw [Finset.sum_div, ← sub_div, abs_div, abs_of_pos (AuxNs6564.aux_lt_lem_883 e)]
theorem sum_le_lem_360 : |(aux_sym_3839 N ω : ℝ) - aux_sym_3839 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_138 N ω).sub (tendsto_nhds_lem_138 N ω')).abs
    (AuxNs6564.tendsto_nhds_mem_of_zmod_lem ω ω') fun e => ?_
  simpa only [add_zero] using
    AuxNs6564.sum_le_lem_165 (N := N) (AuxNs6564.of_zmod_lem_112 ω' e) (AuxNs6564.of_zmod_lem_112 ω e) e 0
theorem aux_sym_5000 (h : zmodNnrealFinsetDef_21 N ω ≠ zmodNnrealFinsetDef_21 N ω') :
    min (aux_sym_3839 N ω) (aux_sym_3839 N ω') = 0 ∨
      (aux_sym_3839 N ω : ℝ) + aux_sym_3839 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hb⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  obtain ⟨F', G', hb'⟩ := AuxNs6564.zmod_exists_lem_2 ω' N
  have ev := ((tendsto_eventually_lt_of_zmod_lem N ω F G hb).2 h1).and ((tendsto_eventually_lt_of_zmod_lem N ω' F' G' hb').2 h2)
  refine le_of_tendsto_of_tendsto ((tendsto_nhds_lem_138 N ω).add (tendsto_nhds_lem_138 N ω'))
    (AuxNs6564.tendsto_nhds_mem_of_zmod_lem ω ω') (ev.mono fun e ⟨e1, e2⟩ => ?_)
  have h3 := (AuxNs6564.aux_le_lem_3848 (AuxNs6564.of_zmod_lem_112 ω' e) (hb' e) (hb e).1).resolve_left
    (by rw [e1, e2]; exact h.symm)
  have h4 := (abs_le.1 (sum_le_of_poly_finset_lem_9 (wt p ω e) (wt p ω' e) N (F e) (G e))).2
  dsimp only
  rw [sum_mem_of_zmod_lem, AuxNs6564.aux_eq_lem_12561 (hb e), AuxNs6564.aux_eq_lem_12561 (hb' e), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (AuxNs6564.aux_lt_lem_883 e).le
  exact_mod_cast (by linarith : aux_sym_2569 (wt p ω e) N (F e) (G e) +
    aux_sym_2569 (wt p ω' e) N (F' e) (G' e) ≤ ∑ v ∈ N, |(wt p ω e v : ℤ) - wt p ω' e v|)
theorem sum_le_lem_209 : aux_sym_3839 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hb⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_lem_138 N ω)
    (tendsto_finsetSum N fun v _ => AuxNs6564.tendsto_nhds_of_zmod_lem_2 ω v) fun e => ?_
  rw [AuxNs6564.aux_eq_lem_12561 (hb e), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (AuxNs6564.aux_lt_lem_883 e).le
  exact_mod_cast AuxNs6564.aux_sym_2644 (wt p ω e) N (F e) (G e)
theorem aux_lt_lem_818 : aux_sym_3839 N (fun v => p * ω v) = p * aux_sym_3839 N ω ∧
    (0 < aux_sym_3839 N ω → zmodNnrealFinsetDef_21 N (fun v => p * ω v) = zmodNnrealFinsetDef_21 N ω) := by
  have h1 : (aux_sym_3839 N (fun v => p * ω v) : ℝ) = p * aux_sym_3839 N ω := by
    refine tendsto_nhds_unique (tendsto_nhds_lem_138 N _)
      ((((tendsto_nhds_lem_138 N ω).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_)
    simp only [Function.comp_apply, AuxNs6564.aux_lem_18987, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
  refine ⟨by exact_mod_cast h1, fun h0 => ?_⟩
  obtain ⟨F, G, hb⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  have hb1 : ∀ e, auxDef_13083 (wt p (fun v => p * ω v) e) N (F (e + 1)) (G (e + 1)) := fun e => by
    rw [AuxNs6564.aux_lem_18987]; exact hb (e + 1)
  have hpos : 0 < aux_sym_3839 N (fun v => p * ω v) := by
    rw [← NNReal.coe_pos, h1]
    exact mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (NNReal.coe_pos.2 h0)
  obtain ⟨e, he1, aux_sym_5187⟩ := (((tendsto_eventually_lt_of_zmod_lem N _ (F <| · + 1) (G <| · + 1) hb1).2 hpos).and
    ((tendsto_add_atTop_nat 1).eventually ((tendsto_eventually_lt_of_zmod_lem N ω F G hb).2 h0))).exists
  exact he1.symm.trans aux_sym_5187
end Real
end aux_sym_4249.aux_sym_1256
