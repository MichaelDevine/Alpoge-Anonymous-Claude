module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs2092

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_le_lem_1248 {sc : CoreArithmeticNs3364} (hT : IsTendstoEqPred20 sc) : 2 ≤ sc.T := by
  have h : (10 : ℝ) ≤ 10 ^ 5000 := by
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1 : (10 : ℝ) ^ 5000 ≤ sc.T := by unfold IsTendstoEqPred20 at hT; exact hT.1
  exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (h.trans h1)

theorem convex_measure_le_lem_362 {a b c : ℝ} (ha : 1 ≤ a) (hc : 2 ≤ c) (h : a * c ≤ b) : a ≤ ⌊b⌋₊ := by
  have h1 := Nat.sub_one_lt_floor b
  have h2 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ a)
  linarith

theorem abs_sum_le_of_matrix_lem_20 {sc : CoreArithmeticNs3364} (hT : IsTendstoEqPred20 sc) :
    ∃ K : ℕ, 0 < K ∧ sc.T ^ 10 ≤ (K : ℝ) ∧ Real.log K ≤ 11 * Real.log sc.T := by
  have val_fld_6406 := convex_measure_le_lem_1248 hT
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_hyp_2010 : 1 ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have hpos : 0 < ⌈sc.T ^ 10⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨⌈sc.T ^ 10⌉₊, hpos, Nat.le_ceil _, ?_⟩
  have hK : (⌈sc.T ^ 10⌉₊ : ℝ) ≤ sc.T ^ 11 := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    have h2 : sc.T ^ 11 = sc.T ^ 10 * sc.T := by ring
    have h3 := mul_le_mul_of_nonneg_left val_fld_6406 (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    linarith
  have hK0 : (0 : ℝ) < ⌈sc.T ^ 10⌉₊ := by exact_mod_cast hpos
  calc Real.log ⌈sc.T ^ 10⌉₊ ≤ Real.log (sc.T ^ 11) := Real.log_le_log hK0 hK
    _ = 11 * Real.log sc.T := by rw [Real.log_pow]; push_cast; ring

theorem convex_measure_lt_of_log_lem {sc : CoreArithmeticNs3364} (hT : IsTendstoEqPred20 sc) {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {lo U : ℝ} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (MatrixLinearNs972 : σ ⊕ σ → ℕ) [∀ s, NeZero (MatrixLinearNs972 s)]
    (h_step_hyp_45786 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 10 ≤ MatrixLinearNs972 s)
    (h_log_le_hyp_1220 : ∀ s, lo ≤ Real.log (MatrixLinearNs972 s) ∧ Real.log (MatrixLinearNs972 s) ≤ U - 10 * Real.log sc.T) :
    ∃ Q₀ Q' : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q' α) ∧ ∀ α,
      (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U ∧
      (q α : ℝ) * sc.T ^ 10 ≤ Q' α ∧ lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U ∧
      (Q' α : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧ (MatrixLinearNs972 (Sum.inl α) : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧
      (MatrixLinearNs972 (Sum.inr α) : ℝ) * sc.T ^ 4 ≤ Q' α := by
  have val_fld_6406 := convex_measure_le_lem_1248 hT
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, 1 ≤ k → 2 ≤ sc.T ^ k := fun k hk =>
    val_fld_6406.trans ((pow_one sc.T).symm.le.trans (pow_le_pow_right₀ val_fld_5822 hk))
  have h_step_hyp_61424 : 0 < Real.exp U := Real.exp_pos U
  have val_fld_5458 : 0 < sc.T ^ 5 := pow_pos val_fld_2864 5
  have hY : Real.exp U / sc.T ^ 5 * sc.T ^ 5 = Real.exp U := div_mul_cancel₀ _ val_fld_5458.ne'
  have h_mem_hyp_2608 : 0 ≤ Real.exp U / sc.T ^ 5 := div_nonneg h_step_hyp_61424.le val_fld_5458.le
  have h_step_hyp_32416 : ∀ s, (1 : ℝ) ≤ MatrixLinearNs972 s := fun s => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have polynomial_rings_eq_lem_774 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_step_hyp_16010 : ∀ s, (MatrixLinearNs972 s : ℝ) * sc.T ^ 10 ≤ Real.exp U := fun s => by
    have h0 : (0 : ℝ) < MatrixLinearNs972 s := by linarith [h_step_hyp_32416 s]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos val_fld_2864 10)), Real.log_mul h0.ne' (pow_pos val_fld_2864 10).ne',
      Real.log_pow]
    push_cast
    linarith [(h_log_le_hyp_1220 s).2]
  have hqX : ∀ α, (q α : ℝ) * sc.T ^ 30 ≤ Real.exp U := fun α => by
    have h0 : (0 : ℝ) < q α := by linarith [polynomial_rings_eq_lem_774 α]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos val_fld_2864 30)), Real.log_mul h0.ne' (pow_pos val_fld_2864 30).ne',
      Real.log_pow]
    push_cast
    linarith [h_mem_hyp_3974 α]
  have h_step_hyp_47778 : ∀ s, (MatrixLinearNs972 s : ℝ) * sc.T ^ 5 ≤ Real.exp U / sc.T ^ 5 := fun s => by
    refine le_of_mul_le_mul_right ?_ val_fld_5458
    rw [hY]
    calc (MatrixLinearNs972 s : ℝ) * sc.T ^ 5 * sc.T ^ 5 = MatrixLinearNs972 s * sc.T ^ 10 := by ring
      _ ≤ _ := h_step_hyp_16010 s
  have h_step_hyp_10548 : ∀ α, (q α : ℝ) * sc.T ^ 25 ≤ Real.exp U / sc.T ^ 5 := fun α => by
    refine le_of_mul_le_mul_right ?_ val_fld_5458
    rw [hY]
    calc (q α : ℝ) * sc.T ^ 25 * sc.T ^ 5 = q α * sc.T ^ 30 := by ring
      _ ≤ _ := hqX α
  have h_step_hyp_43328 : ∀ α, (1 : ℝ) ≤ q α * sc.T ^ 10 := fun α => one_le_mul_of_one_le_of_one_le (polynomial_rings_eq_lem_774 α) (one_le_pow₀ val_fld_5822)
  have h_step_hyp_62842 : ∀ s, (1 : ℝ) ≤ MatrixLinearNs972 s * sc.T ^ 4 := fun s => one_le_mul_of_one_le_of_one_le (h_step_hyp_32416 s) (one_le_pow₀ val_fld_5822)
  have hA : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U⌋₊ := fun α =>
    convex_measure_le_lem_362 (h_step_hyp_43328 α) (deriv_coeff_nat_deg_le_lem_6 20 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 20 = q α * sc.T ^ 30 := by ring
            _ ≤ _ := hqX α)
  have hD : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun α =>
    convex_measure_le_lem_362 (h_step_hyp_43328 α) (deriv_coeff_nat_deg_le_lem_6 15 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 15 = q α * sc.T ^ 25 := by ring
            _ ≤ _ := h_step_hyp_10548 α)
  have h_le_hyp_3318 : ∀ s, (MatrixLinearNs972 s : ℝ) ≤ ⌊Real.exp U⌋₊ := fun s =>
    convex_measure_le_lem_362 (h_step_hyp_32416 s) (deriv_coeff_nat_deg_le_lem_6 10 (by norm_num)) (h_step_hyp_16010 s)
  have h_step_hyp_59902 : ∀ s, (MatrixLinearNs972 s : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun s =>
    convex_measure_le_lem_362 (h_step_hyp_32416 s) (deriv_coeff_nat_deg_le_lem_6 5 (by norm_num)) (h_step_hyp_47778 s)
  refine ⟨fun _ => ⌊Real.exp U⌋₊, fun _ => ⌊Real.exp U / sc.T ^ 5⌋₊, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U⌋₊ by linarith [hA α, h_step_hyp_43328 α])
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U / sc.T ^ 5⌋₊ by linarith [hD α, h_step_hyp_43328 α])
  have hX1 : (0 : ℝ) < ⌊Real.exp U⌋₊ := by linarith [hA α, h_step_hyp_43328 α]
  have h_le_hyp_11368 : (1 : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := by linarith [hD α, h_step_hyp_43328 α]
  have h_step_hyp_41574 : Real.exp U / sc.T ^ 5 ≤ Real.exp U := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ val_fld_5822 : (1 : ℝ) ≤ sc.T ^ 5) h_mem_hyp_2608
    linarith
  have h_log_le_hyp_386 : Real.log ⌊Real.exp U⌋₊ ≤ U :=
    (Real.log_le_log hX1 (Nat.floor_le h_step_hyp_61424.le)).trans_eq (Real.log_exp U)
  have h_log_hyp_74 : Real.log ⌊Real.exp U / sc.T ^ 5⌋₊ ≤ U :=
    (Real.log_le_log (by linarith) ((Nat.floor_le h_mem_hyp_2608).trans h_step_hyp_41574)).trans_eq (Real.log_exp U)
  refine ⟨hA α, (h_log_le_hyp_1220 _).1.trans (Real.log_le_log (by linarith [h_step_hyp_32416 (Sum.inl α)]) (h_le_hyp_3318 _)), h_log_le_hyp_386, hD α,
    (h_log_le_hyp_1220 _).1.trans (Real.log_le_log (by linarith [h_step_hyp_32416 (Sum.inl α)]) (h_step_hyp_59902 _)), h_log_hyp_74, ?_, ?_, ?_⟩
  · refine convex_measure_le_lem_362 (one_le_mul_of_one_le_of_one_le h_le_hyp_11368 (one_le_pow₀ val_fld_5822)) val_fld_6406 ?_
    calc (⌊Real.exp U / sc.T ^ 5⌋₊ : ℝ) * sc.T ^ 4 * sc.T = ⌊Real.exp U / sc.T ^ 5⌋₊ * sc.T ^ 5 := by ring
      _ ≤ Real.exp U / sc.T ^ 5 * sc.T ^ 5 := mul_le_mul_of_nonneg_right (Nat.floor_le h_mem_hyp_2608) val_fld_5458.le
      _ = Real.exp U := hY
  · refine convex_measure_le_lem_362 (h_step_hyp_62842 _) (deriv_coeff_nat_deg_le_lem_6 6 (by norm_num)) ?_
    calc (MatrixLinearNs972 (Sum.inl α) : ℝ) * sc.T ^ 4 * sc.T ^ 6 = MatrixLinearNs972 (Sum.inl α) * sc.T ^ 10 := by ring
      _ ≤ _ := h_step_hyp_16010 _
  · refine convex_measure_le_lem_362 (h_step_hyp_62842 _) val_fld_6406 ?_
    calc (MatrixLinearNs972 (Sum.inr α) : ℝ) * sc.T ^ 4 * sc.T = MatrixLinearNs972 (Sum.inr α) * sc.T ^ 5 := by ring
      _ ≤ _ := h_step_hyp_47778 _

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs2092
