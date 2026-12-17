module
public import Proofs.Polynomial.PolyZmodPrimeEq3

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs257
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {p : ℕ} [Fact p.Prime]

def zmodNnrealFinsetDef_10 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem aux_eq_lem_2445 : aux_sym_6382 (1 : (ZMod p)[X]) X = 1 := by
  simp [aux_sym_6382]

theorem zmod_eq_lem_88 (v : OnePoint (ZMod p)) : aux_sym_7900 v 1 (aux_sym_5435 v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

theorem sum_eq_of_zmod_finset_lem (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    aux_sym_2569 a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hD : aux_sym_6382 (1 : (ZMod p)[X]) X ≠ 0 := by rw [aux_eq_lem_2445]; exact one_ne_zero
  have aux_sym_8921 : aux_sym_6382 ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    rw [AuxNs1091.aux_sym_4180, aux_eq_lem_2445, mul_one]
  have hl : ∀ v : OnePoint (ZMod p), aux_sym_5435 v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) ≠ 0 := by
    intro v h0
    have := AuxNs1091.eq_zero_of_poly_lem_30 (hc.pow (m := p ^ e) (n := p ^ e)) h0
    rw [aux_sym_8921] at this
    exact pow_ne_zero e (Fact.out : p.Prime).ne_zero this
  have h_step_26621 : ∀ v : OnePoint (ZMod p),
      aux_sym_7900 v (p ^ e) (aux_sym_5435 v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := AuxNs1091.of_zmod_lem_195 hc hD e v
    rw [aux_sym_8921, aux_eq_lem_2445, zmod_eq_lem_88, mul_one] at h
    exact h
  simp only [aux_sym_2569, auxDef_1133, id]
  rw [Finset.sum_congr rfl fun v _ => AuxNs1091.eq_of_poly_lem_194 (a v) v v (hl v)]
  rw [aux_sym_8921]
  simp only [h_step_26621]
  push_cast
  ring

theorem aux_eq_lem_14894 (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]; ring
  · rw [min_eq_right (by linarith), min_eq_right h]; ring

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendsto_nhds_lem_162 :
    Tendsto (fun e => (aux_sym_2569 (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (zmodNnrealFinsetDef_10 N ω)) := by
  have h_step_55675 : (fun e => (aux_sym_2569 (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := AuxNs6564.aux_lt_lem_883 e
    rw [map_one, expand_X, ← one_pow (p ^ e), sum_eq_of_zmod_finset_lem]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [h_step_55675]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (AuxNs6564.tendsto_nhds_of_zmod_lem_2 ω v).min (tendsto_const_nhds.sub (AuxNs6564.tendsto_nhds_of_zmod_lem_2 ω v))).sub_const 2
  simpa only [zmodNnrealFinsetDef_10, aux_eq_lem_14894] using h

theorem aux_eq_lem_6415 (h : 0 < zmodNnrealFinsetDef_10 N ω) : (aux_sym_3839 N ω : ℝ) = zmodNnrealFinsetDef_10 N ω ∧ zmodNnrealFinsetDef_21 N ω = id := by
  obtain ⟨h1, h2⟩ := eq_of_zmod_tendsto_lem N ω (isCoprime_one_left : IsCoprime (1 : (ZMod p)[X]) X) h
    (tendsto_nhds_lem_162 N ω)
  refine ⟨h1, ?_⟩
  rw [h2]
  simpa using (AuxNs1091.zmod_eq_lem_242 (p := p) 0)

theorem aux_le_lem_7657 : max (zmodNnrealFinsetDef_10 N ω) 0 ≤ aux_sym_3839 N ω := by
  by_cases h : 0 < zmodNnrealFinsetDef_10 N ω
  · rw [max_eq_left h.le]
    exact (aux_eq_lem_6415 N ω h).1.symm.le
  · exact max_le (le_trans (not_lt.1 h) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)

open Classical in
theorem sum_le_lem_375 (h : 0 < aux_sym_3839 N ω) :
    (aux_sym_3839 N ω : ℝ) ≤ ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v ≠ v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  obtain ⟨hlim, aux_sym_398⟩ := tendsto_eventually_lt_of_zmod_lem N ω F G hFG
  have hR : Tendsto (fun e => ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v = v, (wt p ω e v : ℝ) / p ^ e -
      ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v ≠ v, (wt p ω e v : ℝ) / p ^ e) atTop
      (𝓝 (∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v ≠ v, (ω v : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => AuxNs6564.tendsto_nhds_of_zmod_lem_2 ω v).sub
      (tendsto_finsetSum _ fun v _ => AuxNs6564.tendsto_nhds_of_zmod_lem_2 ω v)
  refine le_of_tendsto_of_tendsto hlim hR ?_
  filter_upwards [aux_sym_398 h] with e he
  have hq : (0 : ℝ) < (p : ℝ) ^ e := AuxNs6564.aux_lt_lem_883 e
  have hle := sum_le_of_poly_finset_lem_5 (wt p ω e) N (hFG e).1
  rw [he] at hle
  have aux_sym_5944 : aux_sym_2569 (wt p ω e) N (F e) (G e) ≤
      ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v = v, (wt p ω e v : ℤ) - ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v ≠ v, (wt p ω e v : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * aux_sym_6382 (F e) (G e) := by positivity
    linarith
  have hle' : (aux_sym_2569 (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v = v, (wt p ω e v : ℝ) - ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v ≠ v, (wt p ω e v : ℝ) := by
    exact_mod_cast aux_sym_5944
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
  exact div_le_div_of_nonneg_right hle' hq.le

open Classical in
theorem sum_le_lem_438 (h : 0 < aux_sym_3839 N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with zmodNnrealFinsetDef_21 N ω v = v, (ω v : ℝ) := by
  have h1 := sum_le_lem_375 N ω h
  have h2 := Finset.sum_filter_add_sum_filter_not N (fun v => zmodNnrealFinsetDef_21 N ω v = v) fun v => (ω v : ℝ)
  have h3 : (0 : ℝ) < aux_sym_3839 N ω := h
  linarith

open Classical in
theorem finset_lt_lem_6 :
    aux_sym_3839 Finset.univ (fun v => if v ∈ N then ω v else 0) = aux_sym_3839 N ω ∧
      (0 < aux_sym_3839 N ω → zmodNnrealFinsetDef_21 Finset.univ (fun v => if v ∈ N then ω v else 0) = zmodNnrealFinsetDef_21 N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with h_step_22505
  have aux_sym_3898 : ∀ e (f g : (ZMod p)[X]), aux_sym_2569 (wt p ω' e) Finset.univ f g = aux_sym_2569 (wt p ω e) N f g := by
    intro e f g
    simp only [aux_sym_2569, auxDef_1133, id]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
      simp [h_step_22505, wt, aux_sym_6589]
    · intro v _ aux_sym_6589
      have h0 : wt p ω' e v = 0 := by simp [h_step_22505, wt, aux_sym_6589]
      rw [h0, aux_sym_2126]
      split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero]
        exact min_eq_left (by positivity)
  have h_step_6270 : ∀ e (f g : (ZMod p)[X]), auxDef_13083 (wt p ω' e) Finset.univ f g ↔ auxDef_13083 (wt p ω e) N f g := by
    intro e f g
    simp only [auxDef_13083, aux_sym_3898]
  obtain ⟨F, G, hFG⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  have h_step_14507 : ∀ e, auxDef_13083 (wt p ω' e) Finset.univ (F e) (G e) := fun e => (h_step_6270 e _ _).2 (hFG e)
  obtain ⟨hl, aux_sym_6589⟩ := tendsto_eventually_lt_of_zmod_lem N ω F G hFG
  obtain ⟨hl', hv'⟩ := tendsto_eventually_lt_of_zmod_lem Finset.univ ω' F G h_step_14507
  simp only [aux_sym_3898] at hl'
  have heq : aux_sym_3839 Finset.univ ω' = aux_sym_3839 N ω := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, aux_sym_7719⟩ := ((aux_sym_6589 h).and (hv' (by rw [heq]; exact h))).exists
  exact aux_sym_7719.symm.trans he

open Classical in
theorem finset_card_le_lem_57 (h_step_54887 : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (zmodNnrealFinsetDef_10 N ω)) < aux_sym_3839 N ω) :
    ((Finset.univ.filter fun v => zmodNnrealFinsetDef_21 N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := AuxNs6564.zmod_exists_lem_2 ω N
  obtain ⟨hlim, aux_sym_398⟩ := tendsto_eventually_lt_of_zmod_lem N ω F G hFG
  obtain ⟨hx', h_step_12352⟩ := max_lt_iff.1 hδ
  obtain ⟨hk', aux_sym_8526⟩ := max_lt_iff.1 h_step_12352
  have h_step_4630 : 0 < aux_sym_3839 N ω := NNReal.coe_pos.1 (hx.trans hx')
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e1 := hlim.eventually (lt_mem_nhds hx')
  have e2 := hlim.eventually (lt_mem_nhds hk')
  have hT : Tendsto (fun e : ℕ => zmodNnrealFinsetDef_10 N ω + 2 * (N.card : ℝ) / (p : ℝ) ^ e) atTop (𝓝 (zmodNnrealFinsetDef_10 N ω)) := by
    simpa using tendsto_const_nhds.add (AuxNs6564.aux_sym_7972 (p := p) (2 * (N.card : ℝ)))
  have aux_sym_7858 := (hlim.sub hT).eventually (lt_mem_nhds (sub_pos.2 aux_sym_8526))
  obtain ⟨e, h1, h2, h3, h4⟩ := (e1.and (e2.and (aux_sym_7858.and (aux_sym_398 h_step_4630)))).exists
  rw [← h4]
  have h_step_54981 := sub_pos.1 h3
  have hc := (hFG e).1
  have hq : (0 : ℝ) < (p : ℝ) ^ e := AuxNs6564.aux_lt_lem_883 e
  have aux_sym_3898 : (0 : ℝ) < aux_sym_2569 (wt p ω e) N (F e) (G e) := (div_pos_iff_of_pos_right hq).1 (hx.trans h1)
  have h_step_16064 : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := AuxNs6564.aux_sym_6537 ω e v
    rw [div_le_iff₀ hq] at this
    linarith
  have h_step_12408 : 0 ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by positivity
  by_cases hD : aux_sym_6382 (F e) (G e) = 0
  · have hfix := card_le_of_poly_finset_lem_2 Finset.univ hc (ne_of_poly_lem_2 hc hD)
    rw [hD] at hfix
    have : ((Finset.univ.filter fun v => polyCoeffEvalDef_11 (F e) (G e) v = v).card : ℝ) ≤ 1 := by exact_mod_cast hfix
    linarith
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, h_step_19176, -, aux_sym_1515, -⟩ := zmod_ne_zero_lem_20 hc hD
  have c1 := card_le_of_zmod_finset_lem_7 (wt p ω e) N (r := r) hc₀ hW
  have c2 := sum_le_of_zmod_finset_lem_5 (wt p ω e) N r f₀ g₀
  rw [← hf, ← hg] at c1 c2
  have h_step_17152 : (aux_sym_2569 (wt p ω e) N (F e) (G e) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by exact_mod_cast c1
  have h_step_50428 : (aux_sym_2569 (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ r * aux_sym_6382 f₀ g₀ := by exact_mod_cast c2
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rw [aux_sym_1515]
  by_cases hX : g₀ = f₀ * X
  · exfalso
    have hc1 : IsCoprime f₀ (f₀ * X ^ 1) := by rw [pow_one, ← hX]; exact hc₀
    have hD1 : aux_sym_6382 f₀ g₀ = 1 := by
      have := AuxNs1091.eq_of_poly_lem_48 hc1
      rw [pow_one, ← hX] at this
      exact this
    rw [hD1, Nat.cast_one, mul_one] at h_step_50428
    have hmul : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (p : ℝ) ^ e * (2 * p) := mul_le_mul_of_nonneg_left h_step_54887 hq.le
    have hr1 : (p : ℝ) ^ r < (p : ℝ) ^ (e + 1) := by rw [pow_succ]; linarith
    have h_step_18266 : p ^ r < p ^ (e + 1) := by exact_mod_cast hr1
    have h_step_36103 : r ≤ e := by
      by_contra hlt
      exact absurd h_step_18266 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show e + 1 ≤ r by omega)))
    have aux_sym_969 : (0 : ℝ) < N.card := by
      by_contra aux_sym_6142
      have h_step_2061 : (N.card : ℝ) ≤ 0 := not_lt.1 aux_sym_6142
      nlinarith [hpr, h_step_2061, h_step_17152, aux_sym_3898]
    have hA : (N.card : ℝ) / p * (p : ℝ) ^ e < aux_sym_2569 (wt p ω e) N (F e) (G e) := (lt_div_iff₀ hq).1 h2
    have hB : (N.card : ℝ) * (p : ℝ) ^ e < (N.card : ℝ) * ((p : ℝ) ^ r * p) := by
      have h5 : (N.card : ℝ) / p * (p : ℝ) ^ e * p = (N.card : ℝ) * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp0.ne']
      have aux_sym_10106 := mul_lt_mul_of_pos_right (hA.trans_le h_step_17152) hp0
      nlinarith [h5, aux_sym_10106, mul_pos hpr hp0]
    have aux_sym_9403 : (p : ℝ) ^ e < (p : ℝ) ^ (r + 1) := by rw [pow_succ]; exact lt_of_mul_lt_mul_left hB aux_sym_969.le
    have h_step_26472 : p ^ e < p ^ (r + 1) := by exact_mod_cast aux_sym_9403
    have h_step_32956 : e ≤ r := by
      by_contra hlt
      exact absurd h_step_26472 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show r + 1 ≤ e by omega)))
    have aux_sym_8919 : r = e := le_antisymm h_step_36103 h_step_32956
    have aux_sym_10146 := sum_le_of_zmod_finset_lem_4 (wt p ω e) N r hc₀ hD1
    rw [← hf, ← hg, aux_sym_8919] at aux_sym_10146
    have h_step_38829 : (aux_sym_2569 (wt p ω e) N (F e) (G e) : ℝ) ≤
        ∑ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) - 2 * (p : ℝ) ^ e := by exact_mod_cast aux_sym_10146
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤
        min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) + 2 := by
      intro v _
      have hu := AuxNs6564.aux_sym_6537 ω e v
      have hl := AuxNs6564.le_of_zmod_lem_72 ω e v
      rw [div_le_iff₀ hq] at hu
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith))
    have h_step_34077 : (p : ℝ) ^ e * zmodNnrealFinsetDef_10 N ω =
        ∑ v ∈ N, min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) - 2 * (p : ℝ) ^ e := by
      rw [zmodNnrealFinsetDef_10, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← aux_eq_lem_14894, mul_min_of_nonneg _ _ hq.le]
        ring_nf
      · ring
    have aux_sym_8119 := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at aux_sym_8119
    have h_step_46430 : (p : ℝ) ^ e * zmodNnrealFinsetDef_10 N ω + 2 * N.card < aux_sym_2569 (wt p ω e) N (F e) (G e) := by
      have := (lt_div_iff₀ hq).1 h_step_54981
      rw [add_mul, div_mul_cancel₀ _ hq.ne'] at this
      linarith
    linarith
  · have hfix := card_le_of_poly_finset_lem_2 Finset.univ hc₀ hX
    have h_step_43676 : ((Finset.univ.filter fun v => polyCoeffEvalDef_11 f₀ g₀ v = v).card : ℝ) ≤ aux_sym_6382 f₀ g₀ + 1 := by
      exact_mod_cast hfix
    have hA : 2 * (p : ℝ) ^ r * aux_sym_6382 f₀ g₀ < (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by linarith
    have hB : x * (p : ℝ) ^ e < (N.card : ℝ) * (p : ℝ) ^ r := by
      have := (lt_div_iff₀ hq).1 h1
      nlinarith
    have hA' : x * (2 * (p : ℝ) ^ r * aux_sym_6382 f₀ g₀) < x * ((p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ)) :=
      mul_lt_mul_of_pos_left hA hx
    have hB' : x * (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (N.card : ℝ) * (p : ℝ) ^ r * ∑ v ∈ N, (ω v : ℝ) :=
      mul_le_mul_of_nonneg_right hB.le h_step_16064
    have hC : (p : ℝ) ^ r * (2 * x * aux_sym_6382 f₀ g₀) < (p : ℝ) ^ r * ((∑ v ∈ N, (ω v : ℝ)) * N.card) := by
      nlinarith
    have hD' := lt_of_mul_lt_mul_left hC hpr.le
    have hle : (aux_sym_6382 f₀ g₀ : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem card_le_of_nnreal_lem_21 (hk : 2 ≤ N.card) (w : ℝ≥0) :
    (aux_sym_10664 N w : ℝ) ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have aux_sym_969 : (2 : ℝ) ≤ N.card := by exact_mod_cast hk
  refine AuxNs1091.le_of_zmod_lem_33 N w (c := 0) fun e f g hc => ?_
  rw [add_zero]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := AuxNs6564.aux_lt_lem_883 e
  have hm0 : 0 ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) :=
    le_max_of_le_right (div_nonneg (by linarith) hp0.le)
  by_cases hD : aux_sym_6382 f g = 0
  · have h0 := AuxNs1091.card_le_of_poly_finset_lem_7 (AuxNs1091.aux_sym_5807 p w e) N hc hD
    have h_step_51736 : (aux_sym_2569 (fun _ => AuxNs1091.aux_sym_5807 p w e) N f g : ℝ) ≤ ((2 : ℝ) - N.card) * AuxNs1091.aux_sym_5807 p w e := by exact_mod_cast h0
    have h1 : ((2 : ℝ) - N.card) * AuxNs1091.aux_sym_5807 p w e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hm0 hq.le]
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, h_step_19176, -, -, -⟩ := zmod_ne_zero_lem_20 hc hD
  subst hf hg
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rcases le_or_gt e r with aux_sym_3326 | aux_sym_3326
  · have c2 := sum_le_of_zmod_finset_lem_5 (fun _ => AuxNs1091.aux_sym_5807 p w e) N r f₀ g₀
    simp only [Finset.sum_const, nsmul_eq_mul] at c2
    have h_step_50428 : (aux_sym_2569 (fun _ => AuxNs1091.aux_sym_5807 p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤
        N.card * (AuxNs1091.aux_sym_5807 p w e : ℝ) - 2 * (p : ℝ) ^ r * aux_sym_6382 f₀ g₀ := by exact_mod_cast c2
    have hl := AuxNs1091.aux_sym_10111 p w e
    have hA : (N.card : ℝ) * AuxNs1091.aux_sym_5807 p w e ≤ N.card * ((p : ℝ) ^ e * w) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hB : (p : ℝ) ^ e ≤ (p : ℝ) ^ r * aux_sym_6382 f₀ g₀ := by
      calc (p : ℝ) ^ e ≤ (p : ℝ) ^ r := pow_le_pow_right₀ hp1 aux_sym_3326
        _ = (p : ℝ) ^ r * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) ^ r * aux_sym_6382 f₀ g₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast h_step_19176) hpr.le
    have hC : (N.card * (w : ℝ) - 2) * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
    nlinarith
  · have c1 := card_le_of_zmod_finset_lem_7 (fun _ => AuxNs1091.aux_sym_5807 p w e) N (r := r) hc₀ hW
    have h_step_17152 : (aux_sym_2569 (fun _ => AuxNs1091.aux_sym_5807 p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by
      exact_mod_cast c1
    have hpe : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 aux_sym_3326
    have hE : ((N.card : ℝ) - 2) * (p : ℝ) ^ r = ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) := by
      rw [div_mul_eq_mul_div, eq_div_iff hp0.ne']; ring
    have hF : ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) ≤ ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left hpe (div_nonneg (by linarith) hp0.le)
    have hG : ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    linarith

theorem card_le_of_nnreal_lem_15 (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (aux_sym_10664 N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine (card_le_of_nnreal_lem_21 N (by omega) w).trans (max_le ?_ ?_)
  · have : (0 : ℝ) ≤ N.card / p := div_nonneg (Nat.cast_nonneg _) hp0
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hp0

end aux_sym_9833.AuxNs257
