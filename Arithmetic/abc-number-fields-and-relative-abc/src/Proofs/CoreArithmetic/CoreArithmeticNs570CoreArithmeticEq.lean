module

public import Proofs.ConvexMeasure.MatrixLinearNs370RealTendstoZmodEventually
public import Proofs.CombinatoricsGraph.CoreArithmeticNs570ZmodEq1134
public import Proofs.MatrixLinear.CoreArithmeticNs570MatrixLinearEq

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

def core_arithmetic_eq_of_matrix_lem_476 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem core_arithmetic_eq_lem_18310 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e := rfl

theorem core_arithmetic_le_lem_5554 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (core_arithmetic_eq_of_matrix_lem_476 p ω e) := even_two_mul _

theorem core_arithmetic_le_lem_6248 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (core_arithmetic_eq_of_matrix_lem_476 p ω e : ℝ) ≤ p ^ e * ω := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [core_arithmetic_eq_of_matrix_lem_476]
  push_cast at h ⊢
  linarith

theorem core_arithmetic_lt_lem_662 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < core_arithmetic_eq_of_matrix_lem_476 p ω e + 2 := by
  have h : (((p : ℝ≥0) ^ e * ω / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [core_arithmetic_eq_of_matrix_lem_476]
  push_cast at h ⊢
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem tendsto_prime_lt_lem (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_prime_eq_lem_8 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem tendsto_eq_lem_136 (ω : ℝ≥0) : Tendsto (fun e => (core_arithmetic_eq_of_matrix_lem_476 p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_prime_eq_lem_8 (p := p) 2).const_sub (ω : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le polynomial_rings_le_of_mvpoly_poly_lem_152 tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (tendsto_prime_lt_lem e)]
    linarith [core_arithmetic_lt_lem_662 p ω e]
  · rw [div_le_iff₀ (tendsto_prime_lt_lem e)]
    linarith [core_arithmetic_le_lem_6248 p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem coprime_zmod_le_lem : ∃ f g : ℕ → (ZMod p)[X], ∀ e, IsCoprimeLePred18 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N (f e) (g e) := by
  choose f g h using fun e => convex_measure_exists_lem_402 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) (fun _ => core_arithmetic_le_lem_5554 p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

theorem core_arithmetic_le_of_coprime_zmod_lem {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (convexMeasureDef_200 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (zmodZmodDef_264 N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := coprime_zmod_le_lem N ω
  have hb : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using (tendsto_prime_eq_lem_8 (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (tendsto_eventually_of_zmod_lem N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (tendsto_prime_lt_lem e), add_mul, div_mul_cancel₀ _ (tendsto_prime_lt_lem e).ne']
  exact h e _ _ (hfg e).1

theorem card_eq_lem_444 (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (zmodZmodDef_264 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ val_exists_lem N ω = id := by
  have zmodDef_48 : coeffDef_78 (1 : (ZMod p)[X]) X = id := by simpa using zmod_eq_lem_1088 (p := p) 0
  rw [← zmodDef_48]
  refine convex_measure_eq_of_tendsto_coprime_lem N (fun _ => ω) isCoprime_one_left h ?_
  have hl := tendsto_eq_lem_136 (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card : ℝ)).sub_const 2).congr fun e => ?_
  have hq := tendsto_prime_lt_lem (p := p) e
  rw [core_arithmetic_eq_lem_18310, map_one, expand_X, card_eq_of_zmod_lem_18]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']

theorem core_arithmetic_eq_of_cont_lem_24 : Continuous fun ω : ℝ≥0 => (zmodZmodDef_264 N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using abs_sum_eq_zero_lem_14 N (fun _ => x) fun _ => y

theorem card_eq_lem_626 {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (zmodZmodDef_264 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have polynomial_rings_eq_lem_148 : IsClosed {x : ℝ≥0 | (zmodZmodDef_264 N x : ℝ) = N.card * min (x : ℝ) (2 - x) - 2} :=
    isClosed_eq (core_arithmetic_eq_of_cont_lem_24 N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  exact polynomial_rings_eq_lem_148.closure_subset_iff.2 (fun x hx => (card_eq_lem_444 N x (h x hx)).1) hω

theorem core_arithmetic_eq_zero_of_card_lem (h2 : N.card = 2) : (zmodZmodDef_264 N ω : ℝ) = 0 := by
  refine le_antisymm (core_arithmetic_le_of_coprime_zmod_lem N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  have := combinatorics_graph_le_of_coprime_card_lem_2 (core_arithmetic_eq_of_matrix_lem_476 p ω e) h2 h
  simpa using this

theorem card_le_lem_454 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (zmodZmodDef_264 N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hk : (2 : ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [core_arithmetic_eq_zero_of_card_lem N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < N.card := by linarith
  have huv : (2 / N.card : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one core_arithmetic_exists_lem_758]
  have hu : (2 / N.card : ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' core_arithmetic_exists_lem_758]
  rw [card_eq_lem_626 N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁ : ((2 / N.card : ℝ≥0) : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' core_arithmetic_exists_lem_758] at hx₁
  rw [min_eq_left (by linarith)]
  linarith

theorem core_arithmetic_le_of_card_lem_10 (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (zmodZmodDef_264 N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have core_arithmetic_eq_lem_15176 : ω ≤ 4 / 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [card_eq_lem_626 N ω huv (fun x hx => ?_) ⟨h₁, core_arithmetic_eq_lem_15176⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁ : (1 : ℝ) < x := hx.1
  have hx₂ : (x : ℝ) < (4 / 3 : ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith

theorem core_arithmetic_le_lem_3020 (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e) : 4 * (p : ℝ) ^ j - 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e ≤ 6 := by
  have hq := tendsto_prime_lt_lem (p := p) e
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj' : 2 * (p : ℝ) ^ j < 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e := by exact_mod_cast hj
  have hw := h (j - e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [core_arithmetic_le_lem_6248 p ω e])
  linarith [core_arithmetic_lt_lem_662 p ω e]

theorem core_arithmetic_le_of_card_lem_20 (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (zmodZmodDef_264 N ω : ℝ) ≤ 3 * ω / 5 := by
  refine core_arithmetic_le_of_coprime_zmod_lem N ω (c := 6) fun e f g hfg => ?_
  have hle := core_arithmetic_le_lem_6248 p ω e
  rcases combinatorics_graph_exists_of_coprime_card_lem (core_arithmetic_eq_of_matrix_lem_476 p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have : 5 * (convexMeasureDef_200 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N f g : ℝ) ≤ 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e := by exact_mod_cast hb
    linarith
  · have hb := (combinatorics_graph_le_of_coprime_card_lem_4 (core_arithmetic_eq_of_matrix_lem_476 p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb' : (convexMeasureDef_200 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N f (f * X ^ p ^ j) : ℝ) ≤ 4 * (p : ℝ) ^ j - 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e := by
      exact_mod_cast hb
    have h0 : 0 ≤ 3 * (ω : ℝ) / 5 * p ^ e := by positivity
    linarith [core_arithmetic_le_lem_3020 ω h hj]

theorem coprime_zmod_exists_lem_2 (h : 0 < zmodZmodDef_264 N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < convexMeasureDef_200 (fun _ => a) N f g ∧ coeffDef_78 f g = val_exists_lem N ω := by
  obtain ⟨f, g, hfg⟩ := coprime_zmod_le_lem N ω
  obtain ⟨hlim, zmodDef_48⟩ := tendsto_eventually_of_zmod_lem N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0 : ℝ) < zmodZmodDef_264 N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (zmodDef_48 h)).exists
  refine ⟨core_arithmetic_eq_of_matrix_lem_476 p ω e, f e, g e, core_arithmetic_le_lem_5554 p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (tendsto_prime_lt_lem e)).1 he₁

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
