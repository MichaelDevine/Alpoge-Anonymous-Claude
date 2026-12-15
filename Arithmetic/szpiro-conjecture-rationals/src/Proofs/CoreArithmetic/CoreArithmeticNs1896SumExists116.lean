module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48
public import Proofs.TensorLiouville.CoreArithmeticNs1896TensorLiouvilleEq

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville.CoreArithmeticNs1896

theorem sum_exists_lem_116 {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (f : Ω → ℝ) :
    ∃ ω, f ω ≤ ∑ ω, w ω * f ω := by
  rcases isEmpty_or_nonempty Ω with h_step_hyp_61992 | h_step_hyp_61992
  · simp at hw1
  obtain ⟨h_step_hyp_41136, h⟩ := Finite.exists_min f
  exact ⟨h_step_hyp_41136, calc f h_step_hyp_41136 = ∑ ω, w ω * f h_step_hyp_41136 := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left   (h ω) (hw ω)⟩

theorem abs_le_lem_2182 {k n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (h : (k : ℝ) ≤ x ^ n) : k ≤ ⌊2 * x⌋₊ ^ n := by
  rcases lt_or_ge x 1 with h1 | h1
  · have : k < 1 := by exact_mod_cast h.trans_lt (pow_lt_one₀ hx h1 hn.ne')
    omega
  · have : x ≤ ⌊2 * x⌋₊ := by linarith [Nat.lt_floor_add_one (2 * x)]
    exact_mod_cast h.trans (pow_le_pow_left₀ hx this n)

theorem tendsto_log_le_lem_6 {x y a d : ℝ} (h : ∀ L : ℕ, L * x ≤ L * y + a + d * Real.log (L + 1)) : x ≤ y := by
  have hl : Tendsto (fun L : ℕ => Real.log (L + 1) / L) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun L : ℕ => y + a / L + d * (Real.log (L + 1) / L)) atTop (𝓝 (y + 0 + d * 0)) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat a)).add (hl.const_mul d)
  rw [add_zero, mul_zero, add_zero] at ht
  refine ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun L hL => ?_)
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine le_of_mul_le_mul_left ((h L).trans_eq ?_) hL'
  field_simp

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : LogPlacedTensorCost P} {O : TensorLiouvilleNs156} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Y : P ⊕ Z → Type} [∀ v, Fintype (Y v)]

omit [Nonempty P] in
theorem sum_exists_lem_122 (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, S j ≠ 0)
    {L : ℕ} (b : ι → Fin (L + 1)) : ∃ ω, F.val (core_arithmetic_eq_lem_4396 (push (Sum.elim id (σ ω)) (core_arithmetic_prop_of_matrix_lem S b)) id) ≤
      ∑ j, ((b j : ℕ) + 1) * ∑ ω, w ω * F.val (core_arithmetic_eq_lem_4396 (S j) (Sum.elim id (σ ω))) := by
  obtain ⟨ω, hω⟩ := sum_exists_lem_116 hw hw1 fun ω => ∑ j, ((b j : ℕ) + 1) * F.val (core_arithmetic_eq_lem_4396 (S j) (Sum.elim id (σ ω)))
  refine ⟨ω, le_trans (le_of_eq ?_) (hω.trans_eq ?_)⟩
  · rw [F.push', core_arithmetic_prop_of_matrix_lem, abs_sum_exists_of_deg_lem, F.sum_eq_lem_390 _ fun m : Σ j, Fin (b j + 1) => hS m.1, Fintype.sum_sigma]
    simp
  · simp only [mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]

omit [DecidableEq ι] in
theorem core_arithmetic_prop_of_sum_lem_20 {D : P → Type} [∀ p, Fintype (D p)] {U : (∀ p, D p) → ℚ} {m : ι → ℝ} (hm : ∀ j, 0 ≤ m j)
    {G Λ : ℝ} (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) (hΛ : 1 ≤ Λ) {L : ℕ} {b : ι → ℕ}
    (hU : F.val (core_arithmetic_eq_lem_4396 U id) ≤ ∑ j, (b j + 1) * m j) :
    F.val (core_arithmetic_eq_lem_4396 (tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊) univ) U) id) ≤
      L * (G * Real.log Λ) + (G * Real.log 2 + ∑ j, m j) := by
  generalize hN : ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊ = N
  rcases N.eq_zero_or_pos with rfl | hpos
  · have : tensorKronecker (core_arithmetic_prop_lem_1934 (A := Fin 0) univ) U = 0 := funext fun z => (z (Classical.arbitrary P)).1.elim0
    rw [this, F.zero]
    have := Real.log_nonneg hΛ
    have := Real.log_nonneg one_le_two
    have := sum_nonneg fun j (_ : j ∈ univ) => hm j
    positivity
  have diff_on_diff_exists_lem_8 : Real.log N ≤ Real.log 2 + (L * Real.log Λ - (∑ j, b j * m j) / G) := by
    refine (Real.log_le_log (by exact_mod_cast hpos) (hN ▸ Nat.floor_le (by positivity))).trans_eq ?_
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_prod fun j _ => by positivity, sum_div]
    simp only [Real.log_pow, Real.log_exp, mul_div_assoc]
  have hG' := (mul_le_mul_of_nonneg_right hG (Real.log_natCast_nonneg N)).trans
    (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h0.le)
  rw [mul_add, mul_sub, mul_div_cancel₀ _ h0.ne'] at hG'
  refine (F.tensor_liouville_le_lem_8 _ _ _).trans ?_
  rw [F.tensor_liouville_prop_lem_2, Fintype.card_fin]
  simp only [add_mul, one_mul, sum_add_distrib] at hU
  linarith

theorem exp_sum_le_lem_8 (hF : F.TensorLiouvilleNs16 O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {B : (∀ p, X p) → ℚ} (hB : B ≠ 0)
    {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : CoreArithmeticNs2010 O (push Sum.inl B) (∑ j, S j)) {G : ℝ}
    (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) : Real.exp (F.val (core_arithmetic_eq_lem_4396 B id) / G) ≤
      ∑ j, Real.exp ((∑ ω, w ω * F.val (core_arithmetic_eq_lem_4396 (S j) (Sum.elim id (σ ω)))) / G) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · rw [Fintype.sum_empty] at h
    exact absurd (tensor_liouville_eq_zero_lem_78 h) (core_arithmetic_ne_zero_lem_100 hB _)
  set m : ι → ℝ := fun j => ∑ ω, w ω * F.val (core_arithmetic_eq_lem_4396 (S j) (Sum.elim id (σ ω))) with h_step_hyp_22828
  have hm : ∀ j, 0 ≤ m j := fun j => sum_nonneg fun ω _ => mul_nonneg (hw ω) (F.tensor_liouville_le_lem_6 _)
  have hc : ∀ j, 1 ≤ Real.exp (m j / G) := fun j => Real.one_le_exp (div_nonneg (hm j) h0.le)
  set Λ := ∑ j, Real.exp (m j / G) with h_step_hyp_40176
  have hΛ : 1 ≤ Λ := (hc j₀).trans (single_le_sum (f := fun j => Real.exp (m j / G)) (fun j _ => (Real.exp_pos _).le)
    (mem_univ j₀))
  rw [← Real.le_log_iff_exp_le (one_pos.trans_le hΛ), div_le_iff₀' h0]
  refine tendsto_log_le_lem_6 (a := G * Real.log 2 + ∑ j, m j) (d := F.g (id : P → P) * Fintype.card ι) fun L => ?_
  choose ω hω using fun b : ι → Fin (L + 1) => sum_exists_lem_122 (F := F) (σ := σ) hw hw1 (fun j => (hS j).2) b
  let N : (ι → Fin (L + 1)) → ℕ := fun b => ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ (b j : ℕ))⌋₊
  have hcov := tensor_liouville_prop_of_card_sum_lem_2 hB hS h L (N := N)
    (fun n hn b => abs_le_lem_2182 hn (by positivity) (card_sum_prod_le_lem_8 hc n L b)) fun b => σ (ω b)
  have coeff_ne_zero_of_val_lem : SchemesCurvesNs32 S N (fun b => σ (ω b)) ≠ 0 := by
    have : Nonempty (Fin (N 0)) := by
      refine ⟨⟨0, Nat.floor_pos.2 ?_⟩⟩
      simp only [Pi.zero_apply, Fin.val_zero, pow_zero, prod_const_one, div_one]
      linarith [one_le_pow₀ (n := L) hΛ]
    exact (CoreArithmeticNs1646.sum_eq_lem_510 _ 0).tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18
      (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_664 _) (core_arithmetic_ne_zero_lem_100 (core_arithmetic_ne_zero_lem_310 fun _ => (hS _).2) _))
  have zmodDef_48 := (LogPlacedTensorCost.TensorLiouvilleNs16.le' hF (tensor_liouville_prop_lem_88 (fun j => (hS j).1) N _) coeff_ne_zero_of_val_lem hcov id).trans
    (F.log_card_le_lem_12 _ id (le_trans (F.tensor_liouville_le_lem_6 _) (core_arithmetic_prop_of_sum_lem_20 hm hG h0 hΛ (L := L) (hω 0)))
      fun b => core_arithmetic_prop_of_sum_lem_20 hm hG h0 hΛ (hω b))
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at zmodDef_48
  exact zmodDef_48.trans_eq (by ring)

end PlacedTensorLiouville.CoreArithmeticNs1896
