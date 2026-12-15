module
public import Proofs.ArtinGalois.ConvexMeasureNs60FieldArtinGaloisEq

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs60
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {p : ℕ} [Fact p.Prime]

def sumZmodZmodDef_14 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem combinatorics_graph_eq_lem_776 : natDegDef_16 (1 : (ZMod p)[X]) X = 1 := by
  simp [natDegDef_16]

theorem abs_sum_zmod_mem_lem (v : OnePoint (ZMod p)) : valPrimeSpectrumDef_6 v 1 (convexMeasureDef_430 v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

theorem sum_mem_of_zmod_lem_30 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    convexMeasureDef_200 a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hD : natDegDef_16 (1 : (ZMod p)[X]) X ≠ 0 := by rw [combinatorics_graph_eq_lem_776]; exact one_ne_zero
  have IsPolyCoeffNatDegLePred6 : natDegDef_16 ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    rw [CoreArithmeticNs570.coprime_nat_deg_eq_zero_lem, combinatorics_graph_eq_lem_776, mul_one]
  have hl : ∀ v : OnePoint (ZMod p), convexMeasureDef_430 v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) ≠ 0 := by
    intro v h0
    have := CoreArithmeticNs570.combinatorics_graph_eq_zero_of_coprime_lem (hc.pow (m := p ^ e) (n := p ^ e)) h0
    rw [IsPolyCoeffNatDegLePred6] at this
    exact pow_ne_zero e (Fact.out : p.Prime).ne_zero this
  have h_step_hyp_30152 : ∀ v : OnePoint (ZMod p),
      valPrimeSpectrumDef_6 v (p ^ e) (convexMeasureDef_430 v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := CoreArithmeticNs570.combinatorics_graph_eq_of_coprime_zmod_lem hc hD e v
    rw [IsPolyCoeffNatDegLePred6, combinatorics_graph_eq_lem_776, abs_sum_zmod_mem_lem, mul_one] at h
    exact h
  simp only [convexMeasureDef_200, sumDef_72, id]
  rw [Finset.sum_congr rfl fun v _ => CoreArithmeticNs570.combinatorics_graph_eq_lem_4130 (a v) v v (hl v)]
  rw [IsPolyCoeffNatDegLePred6]
  simp only [h_step_hyp_30152]
  push_cast
  ring

theorem tendsto_abs_zmod_eq_lem (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]; ring
  · rw [min_eq_right (by linarith), min_eq_right h]; ring

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendsto_eq_lem_306 :
    Tendsto (fun e => (convexMeasureDef_200 (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (sumZmodZmodDef_14 N ω)) := by
  have h_eq_hyp_9734 : (fun e => (convexMeasureDef_200 (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e
    rw [map_one, expand_X, ← one_pow (p ^ e), sum_mem_of_zmod_lem_30]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [h_eq_hyp_9734]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (CoreArithmeticWeightsNs.tendsto_eq_of_zmod_lem_6 ω v).min (tendsto_const_nhds.sub (CoreArithmeticWeightsNs.tendsto_eq_of_zmod_lem_6 ω v))).sub_const 2
  simpa only [sumZmodZmodDef_14, tendsto_abs_zmod_eq_lem] using h

theorem core_arithmetic_eq_lem_9970 (h : 0 < sumZmodZmodDef_14 N ω) : (zmodZmodDef_106 N ω : ℝ) = sumZmodZmodDef_14 N ω ∧ zmodZmodDef_230 N ω = id := by
  obtain ⟨h1, h2⟩ := convex_measure_eq_of_tendsto_coprime_lem N ω (isCoprime_one_left : IsCoprime (1 : (ZMod p)[X]) X) h
    (tendsto_eq_lem_306 N ω)
  refine ⟨h1, ?_⟩
  rw [h2]
  simpa using (CoreArithmeticNs570.zmod_eq_lem_1088 (p := p) 0)

theorem sum_ne_lem_14 : max (sumZmodZmodDef_14 N ω) 0 ≤ zmodZmodDef_106 N ω := by
  by_cases h : 0 < sumZmodZmodDef_14 N ω
  · rw [max_eq_left h.le]
    exact (core_arithmetic_eq_lem_9970 N ω h).1.symm.le
  · exact max_le (le_trans (not_lt.1 h) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)

open Classical in
theorem sum_ne_lem_20 (h : 0 < zmodZmodDef_106 N ω) :
    (zmodZmodDef_106 N ω : ℝ) ≤ ∑ v ∈ N with zmodZmodDef_230 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with zmodZmodDef_230 N ω v ≠ v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  obtain ⟨hlim, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := tendsto_eventually_of_zmod_lem N ω F G hFG
  have hR : Tendsto (fun e => ∑ v ∈ N with zmodZmodDef_230 N ω v = v, (wt p ω e v : ℝ) / p ^ e -
      ∑ v ∈ N with zmodZmodDef_230 N ω v ≠ v, (wt p ω e v : ℝ) / p ^ e) atTop
      (𝓝 (∑ v ∈ N with zmodZmodDef_230 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with zmodZmodDef_230 N ω v ≠ v, (ω v : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => CoreArithmeticWeightsNs.tendsto_eq_of_zmod_lem_6 ω v).sub
      (tendsto_finsetSum _ fun v _ => CoreArithmeticWeightsNs.tendsto_eq_of_zmod_lem_6 ω v)
  refine le_of_tendsto_of_tendsto hlim hR ?_
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12 h] with e he
  have hq : (0 : ℝ) < (p : ℝ) ^ e := CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e
  have hle := sum_ne_of_coprime_lem (wt p ω e) N (hFG e).1
  rw [he] at hle
  have IsConvexMeasureExistsPred82 : convexMeasureDef_200 (wt p ω e) N (F e) (G e) ≤
      ∑ v ∈ N with zmodZmodDef_230 N ω v = v, (wt p ω e v : ℤ) - ∑ v ∈ N with zmodZmodDef_230 N ω v ≠ v, (wt p ω e v : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * natDegDef_16 (F e) (G e) := by positivity
    linarith
  have hle' : (convexMeasureDef_200 (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N with zmodZmodDef_230 N ω v = v, (wt p ω e v : ℝ) - ∑ v ∈ N with zmodZmodDef_230 N ω v ≠ v, (wt p ω e v : ℝ) := by
    exact_mod_cast IsConvexMeasureExistsPred82
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
  exact div_le_div_of_nonneg_right hle' hq.le

open Classical in
theorem sum_le_lem_1472 (h : 0 < zmodZmodDef_106 N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with zmodZmodDef_230 N ω v = v, (ω v : ℝ) := by
  have h1 := sum_ne_lem_20 N ω h
  have h2 := Finset.sum_filter_add_sum_filter_not N (fun v => zmodZmodDef_230 N ω v = v) fun v => (ω v : ℝ)
  have h3 : (0 : ℝ) < zmodZmodDef_106 N ω := h
  linarith

open Classical in
theorem core_arithmetic_lt_lem_474 :
    zmodZmodDef_106 Finset.univ (fun v => if v ∈ N then ω v else 0) = zmodZmodDef_106 N ω ∧
      (0 < zmodZmodDef_106 N ω → zmodZmodDef_230 Finset.univ (fun v => if v ∈ N then ω v else 0) = zmodZmodDef_230 N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with h_step_hyp_25444
  have val_fld_2332 : ∀ e (f g : (ZMod p)[X]), convexMeasureDef_200 (wt p ω' e) Finset.univ f g = convexMeasureDef_200 (wt p ω e) N f g := by
    intro e f g
    simp only [convexMeasureDef_200, sumDef_72, id]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
      simp [h_step_hyp_25444, wt, core_arithmetic_eq_lem_15176]
    · intro v _ core_arithmetic_eq_lem_15176
      have h0 : wt p ω' e v = 0 := by simp [h_step_hyp_25444, wt, core_arithmetic_eq_lem_15176]
      rw [h0, convex_measure_eq_lem_1400]
      split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero]
        exact min_eq_left (by positivity)
  have h_step_hyp_7160 : ∀ e (f g : (ZMod p)[X]), IsCoprimeLePred18 (wt p ω' e) Finset.univ f g ↔ IsCoprimeLePred18 (wt p ω e) N f g := by
    intro e f g
    simp only [IsCoprimeLePred18, val_fld_2332]
  obtain ⟨F, G, hFG⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  have h_step_hyp_16470 : ∀ e, IsCoprimeLePred18 (wt p ω' e) Finset.univ (F e) (G e) := fun e => (h_step_hyp_7160 e _ _).2 (hFG e)
  obtain ⟨hl, core_arithmetic_eq_lem_15176⟩ := tendsto_eventually_of_zmod_lem N ω F G hFG
  obtain ⟨hl', hv'⟩ := tendsto_eventually_of_zmod_lem Finset.univ ω' F G h_step_hyp_16470
  simp only [val_fld_2332] at hl'
  have heq : zmodZmodDef_106 Finset.univ ω' = zmodZmodDef_106 N ω := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, matrix_linear_eq_zero_lem_1192⟩ := ((core_arithmetic_eq_lem_15176 h).and (hv' (by rw [heq]; exact h))).exists
  exact matrix_linear_eq_zero_lem_1192.symm.trans he

open Classical in
theorem card_sum_le_lem_96 (h_step_hyp_61992 : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (sumZmodZmodDef_14 N ω)) < zmodZmodDef_106 N ω) :
    ((Finset.univ.filter fun v => zmodZmodDef_230 N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := CoreArithmeticWeightsNs.coprime_zmod_le_lem ω N
  obtain ⟨hlim, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := tendsto_eventually_of_zmod_lem N ω F G hFG
  obtain ⟨hx', h_prod_mem_hyp_4⟩ := max_lt_iff.1 hδ
  obtain ⟨hk', coreArithmeticDef_2274⟩ := max_lt_iff.1 h_prod_mem_hyp_4
  have h_lt_hyp_178 : 0 < zmodZmodDef_106 N ω := NNReal.coe_pos.1 (hx.trans hx')
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e1 := hlim.eventually (lt_mem_nhds hx')
  have e2 := hlim.eventually (lt_mem_nhds hk')
  have hT : Tendsto (fun e : ℕ => sumZmodZmodDef_14 N ω + 2 * (N.card : ℝ) / (p : ℝ) ^ e) atTop (𝓝 (sumZmodZmodDef_14 N ω)) := by
    simpa using tendsto_const_nhds.add (CoreArithmeticWeightsNs.tendsto_prime_eq_lem_8 (p := p) (2 * (N.card : ℝ)))
  have matrix_linear_eq_lem_9940 := (hlim.sub hT).eventually (lt_mem_nhds (sub_pos.2 coreArithmeticDef_2274))
  obtain ⟨e, h1, h2, h3, h4⟩ := (e1.and (e2.and (matrix_linear_eq_lem_9940.and (matrix_linear_eq_of_mvpoly_poly_lem_12 h_lt_hyp_178)))).exists
  rw [← h4]
  have h_eq_hyp_9622 := sub_pos.1 h3
  have hc := (hFG e).1
  have hq : (0 : ℝ) < (p : ℝ) ^ e := CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e
  have val_fld_2332 : (0 : ℝ) < convexMeasureDef_200 (wt p ω e) N (F e) (G e) := (div_pos_iff_of_pos_right hq).1 (hx.trans h1)
  have h_ne_zero_hyp_572 : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := CoreArithmeticWeightsNs.core_arithmetic_le_lem_4040 ω e v
    rw [div_le_iff₀ hq] at this
    linarith
  have h_step_hyp_14068 : 0 ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by positivity
  by_cases hD : natDegDef_16 (F e) (G e) = 0
  · have hfix := card_le_of_coprime_lem_2 Finset.univ hc (coprime_ne_lem_2 hc hD)
    rw [hD] at hfix
    have : ((Finset.univ.filter fun v => coeffDef_78 (F e) (G e) v = v).card : ℝ) ≤ 1 := by exact_mod_cast hfix
    linarith
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, h_eq_hyp_3386, -, zmodDef_48, -⟩ := coprime_zmod_exists_lem hc hD
  have c1 := card_le_of_coprime_zmod_lem_2 (wt p ω e) N (r := r) hc₀ hW
  have c2 := sum_le_of_zmod_lem_8 (wt p ω e) N r f₀ g₀
  rw [← hf, ← hg] at c1 c2
  have h_eq_hyp_2988 : (convexMeasureDef_200 (wt p ω e) N (F e) (G e) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by exact_mod_cast c1
  have h_le_hyp_13938 : (convexMeasureDef_200 (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ r * natDegDef_16 f₀ g₀ := by exact_mod_cast c2
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rw [zmodDef_48]
  by_cases hX : g₀ = f₀ * X
  · exfalso
    have hc1 : IsCoprime f₀ (f₀ * X ^ 1) := by rw [pow_one, ← hX]; exact hc₀
    have hD1 : natDegDef_16 f₀ g₀ = 1 := by
      have := CoreArithmeticNs570.combinatorics_graph_eq_of_coprime_lem_4 hc1
      rw [pow_one, ← hX] at this
      exact this
    rw [hD1, Nat.cast_one, mul_one] at h_le_hyp_13938
    have hmul : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (p : ℝ) ^ e * (2 * p) := mul_le_mul_of_nonneg_left h_step_hyp_61992 hq.le
    have hr1 : (p : ℝ) ^ r < (p : ℝ) ^ (e + 1) := by rw [pow_succ]; linarith
    have h_le_hyp_5076 : p ^ r < p ^ (e + 1) := by exact_mod_cast hr1
    have h_eq_hyp_6272 : r ≤ e := by
      by_contra hlt
      exact absurd h_le_hyp_5076 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show e + 1 ≤ r by omega)))
    have core_arithmetic_eq_lem_1694 : (0 : ℝ) < N.card := by
      by_contra core_arithmetic_exists_lem_758
      have h_le_hyp_568 : (N.card : ℝ) ≤ 0 := not_lt.1 core_arithmetic_exists_lem_758
      nlinarith [hpr, h_le_hyp_568, h_eq_hyp_2988, val_fld_2332]
    have hA : (N.card : ℝ) / p * (p : ℝ) ^ e < convexMeasureDef_200 (wt p ω e) N (F e) (G e) := (lt_div_iff₀ hq).1 h2
    have hB : (N.card : ℝ) * (p : ℝ) ^ e < (N.card : ℝ) * ((p : ℝ) ^ r * p) := by
      have h5 : (N.card : ℝ) / p * (p : ℝ) ^ e * p = (N.card : ℝ) * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp0.ne']
      have core_arithmetic_eq_lem_23628 := mul_lt_mul_of_pos_right (hA.trans_le h_eq_hyp_2988) hp0
      nlinarith [h5, core_arithmetic_eq_lem_23628, mul_pos hpr hp0]
    have abs_exists_lem_488 : (p : ℝ) ^ e < (p : ℝ) ^ (r + 1) := by rw [pow_succ]; exact lt_of_mul_lt_mul_left hB core_arithmetic_eq_lem_1694.le
    have h_step_hyp_29982 : p ^ e < p ^ (r + 1) := by exact_mod_cast abs_exists_lem_488
    have h_eq_hyp_5738 : e ≤ r := by
      by_contra hlt
      exact absurd h_step_hyp_29982 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show r + 1 ≤ e by omega)))
    have core_arithmetic_eq_of_has_deriv_lem_2 : r = e := le_antisymm h_eq_hyp_6272 h_eq_hyp_5738
    have matrix_linear_eq_lem_12938 := sum_le_of_coprime_zmod_lem (wt p ω e) N r hc₀ hD1
    rw [← hf, ← hg, core_arithmetic_eq_of_has_deriv_lem_2] at matrix_linear_eq_lem_12938
    have h_eq_hyp_6766 : (convexMeasureDef_200 (wt p ω e) N (F e) (G e) : ℝ) ≤
        ∑ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) - 2 * (p : ℝ) ^ e := by exact_mod_cast matrix_linear_eq_lem_12938
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤
        min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) + 2 := by
      intro v _
      have hu := CoreArithmeticWeightsNs.core_arithmetic_le_lem_4040 ω e v
      have hl := CoreArithmeticWeightsNs.core_arithmetic_le_of_zmod_lem_18 ω e v
      rw [div_le_iff₀ hq] at hu
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith))
    have h_step_hyp_38602 : (p : ℝ) ^ e * sumZmodZmodDef_14 N ω =
        ∑ v ∈ N, min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) - 2 * (p : ℝ) ^ e := by
      rw [sumZmodZmodDef_14, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← tendsto_abs_zmod_eq_lem, mul_min_of_nonneg _ _ hq.le]
        ring_nf
      · ring
    have polynomial_rings_eq_lem_5442 := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at polynomial_rings_eq_lem_5442
    have h_card_lt_hyp_26 : (p : ℝ) ^ e * sumZmodZmodDef_14 N ω + 2 * N.card < convexMeasureDef_200 (wt p ω e) N (F e) (G e) := by
      have := (lt_div_iff₀ hq).1 h_eq_hyp_9622
      rw [add_mul, div_mul_cancel₀ _ hq.ne'] at this
      linarith
    linarith
  · have hfix := card_le_of_coprime_lem_2 Finset.univ hc₀ hX
    have h_val_hyp_268 : ((Finset.univ.filter fun v => coeffDef_78 f₀ g₀ v = v).card : ℝ) ≤ natDegDef_16 f₀ g₀ + 1 := by
      exact_mod_cast hfix
    have hA : 2 * (p : ℝ) ^ r * natDegDef_16 f₀ g₀ < (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by linarith
    have hB : x * (p : ℝ) ^ e < (N.card : ℝ) * (p : ℝ) ^ r := by
      have := (lt_div_iff₀ hq).1 h1
      nlinarith
    have hA' : x * (2 * (p : ℝ) ^ r * natDegDef_16 f₀ g₀) < x * ((p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ)) :=
      mul_lt_mul_of_pos_left hA hx
    have hB' : x * (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (N.card : ℝ) * (p : ℝ) ^ r * ∑ v ∈ N, (ω v : ℝ) :=
      mul_le_mul_of_nonneg_right hB.le h_ne_zero_hyp_572
    have hC : (p : ℝ) ^ r * (2 * x * natDegDef_16 f₀ g₀) < (p : ℝ) ^ r * ((∑ v ∈ N, (ω v : ℝ)) * N.card) := by
      nlinarith
    have hD' := lt_of_mul_lt_mul_left hC hpr.le
    have hle : (natDegDef_16 f₀ g₀ : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem card_le_lem_1170 (hk : 2 ≤ N.card) (w : ℝ≥0) :
    (zmodZmodDef_264 N w : ℝ) ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have core_arithmetic_eq_lem_1694 : (2 : ℝ) ≤ N.card := by exact_mod_cast hk
  refine CoreArithmeticNs570.core_arithmetic_le_of_coprime_zmod_lem N w (c := 0) fun e f g hc => ?_
  rw [add_zero]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := CoreArithmeticWeightsNs.core_arithmetic_le_lem_4584 e
  have hm0 : 0 ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) :=
    le_max_of_le_right (div_nonneg (by linarith) hp0.le)
  by_cases hD : natDegDef_16 f g = 0
  · have h0 := CoreArithmeticNs570.card_le_of_coprime_lem_10 (CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e) N hc hD
    have h_deriv_hyp_28 : (convexMeasureDef_200 (fun _ => CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e) N f g : ℝ) ≤ ((2 : ℝ) - N.card) * CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e := by exact_mod_cast h0
    have h1 : ((2 : ℝ) - N.card) * CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hm0 hq.le]
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, h_eq_hyp_3386, -, -, -⟩ := coprime_zmod_exists_lem hc hD
  subst hf hg
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rcases le_or_gt e r with matrix_linear_eq_lem_4016 | matrix_linear_eq_lem_4016
  · have c2 := sum_le_of_zmod_lem_8 (fun _ => CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e) N r f₀ g₀
    simp only [Finset.sum_const, nsmul_eq_mul] at c2
    have h_le_hyp_13938 : (convexMeasureDef_200 (fun _ => CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤
        N.card * (CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e : ℝ) - 2 * (p : ℝ) ^ r * natDegDef_16 f₀ g₀ := by exact_mod_cast c2
    have hl := CoreArithmeticNs570.core_arithmetic_le_lem_6248 p w e
    have hA : (N.card : ℝ) * CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e ≤ N.card * ((p : ℝ) ^ e * w) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hB : (p : ℝ) ^ e ≤ (p : ℝ) ^ r * natDegDef_16 f₀ g₀ := by
      calc (p : ℝ) ^ e ≤ (p : ℝ) ^ r := pow_le_pow_right₀ hp1 matrix_linear_eq_lem_4016
        _ = (p : ℝ) ^ r * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) ^ r * natDegDef_16 f₀ g₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast h_eq_hyp_3386) hpr.le
    have hC : (N.card * (w : ℝ) - 2) * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
    nlinarith
  · have c1 := card_le_of_coprime_zmod_lem_2 (fun _ => CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e) N (r := r) hc₀ hW
    have h_eq_hyp_2988 : (convexMeasureDef_200 (fun _ => CoreArithmeticNs570.core_arithmetic_eq_of_matrix_lem_476 p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by
      exact_mod_cast c1
    have hpe : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 matrix_linear_eq_lem_4016
    have hE : ((N.card : ℝ) - 2) * (p : ℝ) ^ r = ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) := by
      rw [div_mul_eq_mul_div, eq_div_iff hp0.ne']; ring
    have hF : ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) ≤ ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left hpe (div_nonneg (by linarith) hp0.le)
    have hG : ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    linarith

theorem card_le_lem_746 (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (zmodZmodDef_264 N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine (card_le_lem_1170 N (by omega) w).trans (max_le ?_ ?_)
  · have : (0 : ℝ) ≤ N.card / p := div_nonneg (Nat.cast_nonneg _) hp0
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hp0

end AnalyticZeroFree.ConvexMeasureNs60
