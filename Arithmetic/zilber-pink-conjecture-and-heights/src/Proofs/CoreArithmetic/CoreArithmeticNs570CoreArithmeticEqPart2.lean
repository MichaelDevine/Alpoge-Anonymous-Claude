module
public import Proofs.ConvexMeasure.MatrixLinearNs370RealTendstoZmodEventuallyPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs570ZmodEq1134Part2
public import Proofs.MatrixLinear.CoreArithmeticNs570MatrixLinearEqPart2

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570

def core_arithmetic_eq_of_matrix_lem_476 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem core_arithmetic_eq_lem_18310 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e := rfl

theorem core_arithmetic_le_lem_5554 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (core_arithmetic_eq_of_matrix_lem_476 p ω e) := even_two_mul _

theorem core_arithmetic_le_lem_6248 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (core_arithmetic_eq_of_matrix_lem_476 p ω e : ℝ) ≤ p ^ e * ω := by
  have h := NNReal.coe_le_coe.2 (Nat.floor_le (a := (p : ℝ≥0) ^ e * ω / 2) (by positivity))
  push_cast at h
  unfold core_arithmetic_eq_of_matrix_lem_476
  push_cast
  linarith

theorem core_arithmetic_lt_lem_662 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < core_arithmetic_eq_of_matrix_lem_476 p ω e + 2 := by
  have h := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω / 2))
  push_cast at h
  unfold core_arithmetic_eq_of_matrix_lem_476
  push_cast
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem tendsto_prime_lt_lem (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendsto_prime_eq_lem_8 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem tendsto_eq_lem_136 (ω : ℝ≥0) : Tendsto (fun e => (core_arithmetic_eq_of_matrix_lem_476 p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hl : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_const_nhds (x := (ω : ℝ))).sub (tendsto_prime_eq_lem_8 (p := p) 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have hp := tendsto_prime_lt_lem (p := p) e
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [core_arithmetic_lt_lem_662 p ω e]
  · rw [div_le_iff₀ (tendsto_prime_lt_lem e)]
    linarith [core_arithmetic_le_lem_6248 p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem coprime_zmod_le_lem : ∃ f g : ℕ → (ZMod p)[X], ∀ e, IsCoprimeLePred18 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N (f e) (g e) := by
  choose f g h using fun e => convex_measure_exists_lem_402 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) (fun _ => core_arithmetic_le_lem_5554 p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

private theorem tendsto_eventually_of_zmod_lem_2 {f g : ℕ → (ZMod p)[X]} (h : ∀ e, IsCoprimeLePred18 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N (f e) (g e)) :
    Tendsto (fun e => (convexMeasureDef_200 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (zmodZmodDef_264 N ω)) ∧
      (0 < zmodZmodDef_264 N ω → ∀ᶠ e in atTop, coeffDef_78 (f e) (g e) = val_exists_lem N ω) := by
  simpa only [core_arithmetic_eq_lem_18310] using tendsto_eventually_of_zmod_lem N (fun _ => ω) f g fun e => by
    rw [core_arithmetic_eq_lem_18310]
    exact h e

theorem core_arithmetic_le_of_coprime_zmod_lem {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (convexMeasureDef_200 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (zmodZmodDef_264 N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := coprime_zmod_le_lem N ω
  have hu : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (tendsto_prime_eq_lem_8 (p := p) c)
  refine le_of_tendsto_of_tendsto' (tendsto_eventually_of_zmod_lem_2 N ω hfg).1 hu fun e => ?_
  have hp := tendsto_prime_lt_lem (p := p) e
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [h e (f e) (g e) (hfg e).1]

theorem card_eq_lem_444 (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (zmodZmodDef_264 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ val_exists_lem N ω = id := by
  have key : ∀ e : ℕ,
      (convexMeasureDef_200 (wt p (fun _ => ω) e) N (expand _ (p ^ e) (1 : (ZMod p)[X]))
          (expand _ (p ^ e) X) : ℝ) / p ^ e =
        N.card * min ((core_arithmetic_eq_of_matrix_lem_476 p ω e : ℝ) / p ^ e) (2 - (core_arithmetic_eq_of_matrix_lem_476 p ω e : ℝ) / p ^ e) - 2 := fun e => by
    have hp := tendsto_prime_lt_lem (p := p) e
    have h2 : (2 : ℝ) - core_arithmetic_eq_of_matrix_lem_476 p ω e / p ^ e = (2 * p ^ e - core_arithmetic_eq_of_matrix_lem_476 p ω e) / p ^ e := by field_simp
    rw [core_arithmetic_eq_lem_18310, map_one, expand_X, card_eq_of_zmod_lem_18, h2, min_div_div_right hp.le]
    push_cast
    field_simp
  have hl := ((((tendsto_eq_lem_136 (p := p) ω).min (tendsto_const_nhds.sub (tendsto_eq_lem_136 ω))).const_mul
    (N.card : ℝ)).sub_const 2).congr fun e => (key e).symm
  have := convex_measure_eq_of_tendsto_coprime_lem N (fun _ => ω) (f := 1) (g := X) isCoprime_one_left h hl
  exact ⟨this.1, this.2.trans (by simpa using zmod_eq_lem_1088 (p := p) 0)⟩

theorem core_arithmetic_eq_of_cont_lem_24 : Continuous fun ω : ℝ≥0 => (zmodZmodDef_264 N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun x y => ?_).continuous
  rw [Real.dist_eq, NNReal.dist_eq]
  simpa [Finset.sum_const, nsmul_eq_mul] using abs_sum_eq_zero_lem_14 N (fun _ => x) (fun _ => y)

theorem card_eq_lem_626 {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (zmodZmodDef_264 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have heq :
      Set.EqOn (fun x : ℝ≥0 => (zmodZmodDef_264 N x : ℝ)) (fun x => N.card * min (x : ℝ) (2 - x) - 2)
          (Set.Ioo u v) :=
    fun x hx => (card_eq_lem_444 N x (h x hx)).1
  have hc := heq.closure (core_arithmetic_eq_of_cont_lem_24 N)
    ((continuous_const.mul
      (NNReal.continuous_coe.min (continuous_const.sub NNReal.continuous_coe))).sub continuous_const)
  rw [closure_Ioo huv.ne] at hc
  exact hc hω

theorem core_arithmetic_eq_zero_of_card_lem (h2 : N.card = 2) : (zmodZmodDef_264 N ω : ℝ) = 0 := by
  refine le_antisymm (core_arithmetic_le_of_coprime_zmod_lem N ω (b := 0) (c := 0) fun e f g hfg => ?_)
      (NNReal.coe_nonneg _)
  simpa using (Int.cast_le (R := ℝ)).2 (combinatorics_graph_le_of_coprime_card_lem_2 (core_arithmetic_eq_of_matrix_lem_476 p ω e) h2 hfg)

theorem card_le_lem_454 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (zmodZmodDef_264 N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have h_step_hyp_2520 : (0 : ℝ) ≤ ω := ω.2
  rcases Nat.lt_or_ge N.card 3 with hc | hc
  · have hc' : (N.card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hc
    have : 2 ≤ N.card := by exact_mod_cast (show (2 : ℝ) ≤ N.card by nlinarith)
    have h2 : N.card = 2 := by omega
    rw [h2] at h₁ ⊢
    rw [core_arithmetic_eq_zero_of_card_lem N ω h2]
    push_cast at h₁ ⊢
    linarith
  · have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast hc
    have hu1 : (2 / N.card : ℝ≥0) < 1 := by
      rw [← NNReal.coe_lt_coe]; push_cast; rw [div_lt_one (by linarith)]; linarith
    have hx : ∀ x ∈ Set.Ioo (2 / N.card : ℝ≥0) 1, 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
      rintro x ⟨hx1, hx2⟩
      rw [← NNReal.coe_lt_coe] at hx1 hx2
      push_cast at hx1 hx2
      rw [div_lt_iff₀ (by linarith)] at hx1
      rw [min_eq_left (by linarith)]; linarith
    have hω : ω ∈ Set.Icc (2 / N.card : ℝ≥0) 1 := by
      refine ⟨?_, h₂⟩
      rw [← NNReal.coe_le_coe]; push_cast; rw [div_le_iff₀ (by linarith)]; linarith
    rw [card_eq_lem_626 N ω hu1 hx hω, min_eq_left (by linarith)]

theorem core_arithmetic_le_of_card_lem_10 (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (zmodZmodDef_264 N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hx : ∀ x ∈ Set.Ioo (1 : ℝ≥0) (4 / 3), 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
    rintro x ⟨hx1, hx2⟩
    rw [← NNReal.coe_lt_coe] at hx1 hx2
    push_cast at hx1 hx2
    rw [h3, min_eq_right (by linarith)]; push_cast; linarith
  have hω : ω ∈ Set.Icc (1 : ℝ≥0) (4 / 3) := by
    refine ⟨h₁, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [card_eq_lem_626 N ω huv hx hω, h3, min_eq_right (by linarith)]
  push_cast
  ring

theorem core_arithmetic_le_lem_3020 (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e) : 4 * (p : ℝ) ^ j - 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e ≤ 6 := by
  have hpe := tendsto_prime_lt_lem (p := p) e
  have hj' : 2 * (p : ℝ) ^ j < 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e := by exact_mod_cast hj
  have h1 := core_arithmetic_le_lem_6248 p ω e
  have h2 := core_arithmetic_lt_lem_662 p ω e
  by_contra hc
  refine h ((j : ℤ) - e) ?_
  rw [zpow_sub₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne', zpow_natCast, zpow_natCast,
    ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hpe, lt_div_iff₀ hpe]
  constructor <;> nlinarith

theorem core_arithmetic_le_of_card_lem_20 (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (zmodZmodDef_264 N ω : ℝ) ≤ 3 * ω / 5 := by
  refine core_arithmetic_le_of_coprime_zmod_lem N ω (c := 6) fun e f g hfg => ?_
  have hL := core_arithmetic_le_lem_6248 p ω e
  have h0 : (0 : ℝ) ≤ 3 * ω / 5 * p ^ e := by positivity
  rcases combinatorics_graph_exists_of_coprime_card_lem (core_arithmetic_eq_of_matrix_lem_476 p ω e) h3 hfg with h5 | ⟨j, rfl, hj, -⟩
  · have : (5 : ℝ) * convexMeasureDef_200 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N f g ≤ 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e := by exact_mod_cast h5
    nlinarith
  · have ht :=
      (combinatorics_graph_le_of_coprime_card_lem_4 (core_arithmetic_eq_of_matrix_lem_476 p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have : (convexMeasureDef_200 (fun _ => core_arithmetic_eq_of_matrix_lem_476 p ω e) N f (f * X ^ p ^ j) : ℝ)
        ≤ 4 * (p : ℝ) ^ j - 3 * core_arithmetic_eq_of_matrix_lem_476 p ω e := by
      exact_mod_cast ht
    linarith [core_arithmetic_le_lem_3020 ω h hj]

theorem coprime_zmod_exists_lem_2 (h : 0 < zmodZmodDef_264 N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < convexMeasureDef_200 (fun _ => a) N f g ∧ coeffDef_78 f g = val_exists_lem N ω := by
  obtain ⟨f, g, hfg⟩ := coprime_zmod_le_lem N ω
  obtain ⟨ht, core_arithmetic_eq_lem_15176⟩ := tendsto_eventually_of_zmod_lem_2 N ω hfg
  obtain ⟨e, he, h_eq_hyp_7886⟩ := ((ht.eventually_const_lt (NNReal.coe_pos.2 h)).and (core_arithmetic_eq_lem_15176 h)).exists
  refine ⟨core_arithmetic_eq_of_matrix_lem_476 p ω e, f e, g e, core_arithmetic_le_lem_5554 p ω e, (hfg e).1, ?_, h_eq_hyp_7886⟩
  exact_mod_cast (div_pos_iff_of_pos_right (tendsto_prime_lt_lem e)).1 he

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs570
