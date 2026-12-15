module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs2512

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

set_option maxHeartbeats 800000 in
theorem core_arithmetic_prop_of_log_lem_4 {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)]
    (ha : e.MatrixLinearNs364 a q) (matrix_linear_eq_lem_2406 : a ≤ 2) {Hn lo U : ℝ} (h_le_hyp_10888 : 1 ≤ Hn) (hT : 2 ≤ sc.T)
    (hq : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U)
    (Q' : σ → ℕ) [∀ α, NeZero (Q' α)] (hQ' : ∀ α, (e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10 ≤ Q' α)
    (h_log_le_hyp_238 : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - Real.log Hn - 20 * Real.log sc.T) :
    ∃ (Q₀ : σ → ℕ) (_ : ∀ α, NeZero (Q₀ α)) (_ : ∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q₀ α)),
      e.MatrixLinearNs364 a Q₀ ∧ (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U) ∧
      (∀ α, (Q' α : ℝ) * sc.T ^ 4 ≤ e.matrix_linear_prop_lem_860 a Q₀ α) ∧
      (∀ α, lo ≤ Real.log (e.matrix_linear_prop_lem_860 a Q₀ α) ∧ Real.log (e.matrix_linear_prop_lem_860 a Q₀ α) ≤ U) ∧
      ∀ π, Hn * sc.T ^ 4 * Q₀ (e.lo π) ≤ Q₀ (e.up π) := by
  classical
  have val_fld_2864 : (0:ℝ) < sc.T := by linarith
  have ha0 : 0 < a := ha.1
  have h_le_hyp_3648 : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have h_le_hyp_14508 : (a:ℝ) ≤ 2 := by exact_mod_cast matrix_linear_eq_lem_2406
  have h_lt_hyp_172 : (0:ℝ) < Hn := by linarith
  have hs : (0:ℝ) < sc.T ^ 10 := by positivity
  set u : ℝ := sc.T ^ 4 with hu
  have h_le_hyp_14968 : (16:ℝ) ≤ u := by
    have h : (2:ℝ) ^ 4 ≤ sc.T ^ 4 := by gcongr
    rw [hu]; norm_num at h; linarith
  have h_step_hyp_9322 : ∀ β, (1:ℝ) ≤ Q' β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q' β))
  have polynomial_rings_eq_lem_774 : ∀ β, (1:ℝ) ≤ q β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q β))
  have hbound : ∀ β, (Q' β : ℝ) * Hn * u ^ 5 ≤ Real.exp U := by
    intro β
    have h := (h_log_le_hyp_238 β).2
    have hQp : (0:ℝ) < Q' β := by linarith [h_step_hyp_9322 β]
    have hpos : (0:ℝ) < (Q' β : ℝ) * Hn * u ^ 5 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, hu, Real.log_pow]
    push_cast
    linarith
  have key : ∀ X : ℝ, 0 ≤ X → X * Hn * u ^ 5 ≤ Real.exp U →
      8 * (X * u) ≤ Real.exp U ∧ 40 * (Hn * u ^ 2 * X) ≤ Real.exp U := by
    intro X hX h
    have h4 : (16:ℝ) ^ 4 ≤ u ^ 4 := by gcongr
    have h3 : (16:ℝ) ^ 3 ≤ u ^ 3 := by gcongr
    have h_lt_hyp_562 : 8 ≤ Hn * u ^ 4 := by nlinarith
    have hu3 : 40 ≤ u ^ 3 := by nlinarith
    have h_det_hyp_82 : 0 ≤ X * u := mul_nonneg hX (by linarith)
    have h_mvpoly_poly_ne_zero_hyp_8 : 0 ≤ Hn * u ^ 2 * X := mul_nonneg (by positivity) hX
    constructor
    · calc 8 * (X * u) = (X * u) * 8 := by ring
        _ ≤ (X * u) * (Hn * u ^ 4) := mul_le_mul_of_nonneg_left h_lt_hyp_562 h_det_hyp_82
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
    · calc 40 * (Hn * u ^ 2 * X) = (Hn * u ^ 2 * X) * 40 := by ring
        _ ≤ (Hn * u ^ 2 * X) * u ^ 3 := mul_le_mul_of_nonneg_left hu3 h_mvpoly_poly_ne_zero_hyp_8
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
  have h_step_hyp_40014 : ∀ (x : ℕ) (β : σ), (Q' β : ℝ) ≤ x → (x : ℝ) ≤ Real.exp U →
      lo ≤ Real.log x ∧ Real.log x ≤ U := by
    intro x β h1 h2
    have hx : (0:ℝ) < x := lt_of_lt_of_le (by linarith [h_step_hyp_9322 β]) h1
    refine ⟨le_trans (h_log_le_hyp_238 β).1 (Real.log_le_log (by linarith [h_step_hyp_9322 β]) h1), ?_⟩
    have := Real.log_le_log hx h2
    rwa [Real.log_exp] at this
  have core_arithmetic_dvd_lem_128 : ∀ (r : σ → ℕ) (π : Pl), e.matrix_linear_prop_lem_860 a r (e.up π) = a * r (e.up π) := by
    intro r π; simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.up]
  have core_arithmetic_eq_lem_3734 : ∀ (r : σ → ℕ) (π : Pl), e.matrix_linear_prop_lem_860 a r (e.lo π) = r (e.lo π) / a := by
    intro r π; simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.lo]
  have h_step_hyp_49592 : ∀ (r : σ → ℕ) (j : h_step_hyp_49496), e.matrix_linear_prop_lem_860 a r (e (Sum.inr j)) = r (e (Sum.inr j)) := by
    intro r j; simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860]
  obtain ⟨c, hc⟩ : ∃ c : σ → ℕ, ∀ β, c β = ⌈(Q' β : ℝ) * u⌉₊ := ⟨_, fun _ => rfl⟩
  have polynomial_rings_eq_lem_148 : ∀ β, (Q' β : ℝ) * u ≤ c β := fun β => by rw [hc]; exact Nat.le_ceil _
  have hcu : ∀ β, (c β : ℝ) ≤ 2 * ((Q' β : ℝ) * u) := fun β => by
    have h1 : (1:ℝ) ≤ Q' β * u := by nlinarith [h_step_hyp_9322 β]
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Q' β * u by linarith)
    rw [hc]; linarith
  obtain ⟨d, hd⟩ : ∃ d : Pl → ℕ, ∀ π, d π = ⌈Hn * u * ((a * c (e.lo π) : ℕ) : ℝ)⌉₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q₀, h_step_hyp_43780⟩ : ∃ Q₀ : σ → ℕ, ∀ α, Q₀ α = Sum.elim
      (fun p : Pl × Fin 2 => if p.2 = 0 then c α + d p.1 else a * c α) (fun _ => c α) (e.symm α) :=
    ⟨_, fun _ => rfl⟩
  have h_step_hyp_56302 : ∀ π, Q₀ (e.up π) = c (e.up π) + d π := by
    intro π; rw [h_step_hyp_43780]; simp [CombinatoricsGraphPairNs.up]
  have h_step_hyp_20778 : ∀ π, Q₀ (e.lo π) = a * c (e.lo π) := by
    intro π; rw [h_step_hyp_43780]; simp [CombinatoricsGraphPairNs.lo]
  have h_mem_hyp_3374 : ∀ j, Q₀ (e (Sum.inr j)) = c (e (Sum.inr j)) := by
    intro j; rw [h_step_hyp_43780]; simp
  have core_arithmetic_eq_lem_7230 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ (Q' α : ℝ) ≤ Q₀ α ∧ (Q₀ α : ℝ) ≤ Real.exp U ∧
      (Q' α : ℝ) * u ≤ e.matrix_linear_prop_lem_860 a Q₀ α ∧ (e.matrix_linear_prop_lem_860 a Q₀ α : ℝ) ≤ Real.exp U := by
    have mvpoly_poly_ideal_exists_lem_42 : ∀ π, (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.up π) ∧ (Q' (e.up π) : ℝ) ≤ Q₀ (e.up π) ∧
        (Q₀ (e.up π) : ℝ) ≤ Real.exp U ∧ (Q' (e.up π) : ℝ) * u ≤ e.matrix_linear_prop_lem_860 a Q₀ (e.up π) ∧
        (e.matrix_linear_prop_lem_860 a Q₀ (e.up π) : ℝ) ≤ Real.exp U := by
      intro π
      have h := hQ' (e.up π)
      rw [core_arithmetic_dvd_lem_128] at h
      push_cast at h
      rw [core_arithmetic_dvd_lem_128, h_step_hyp_56302]
      push_cast
      have h_step_hyp_42156 := h_step_hyp_9322 (e.up π)
      have hQl := h_step_hyp_9322 (e.lo π)
      have h_closed_hyp_62 := polynomial_rings_eq_lem_148 (e.up π)
      have h_eq_hyp_514 := hcu (e.up π)
      have h_eq_hyp_8012 := hcu (e.lo π)
      have core_arithmetic_exists_lem_828 : (0:ℝ) ≤ d π := Nat.cast_nonneg _
      have h_step_hyp_43328 : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q' (e.up π) := by
        have : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ a * q (e.up π) * sc.T ^ 10 := by
          have : (0:ℝ) ≤ q (e.up π) * sc.T ^ 10 := by positivity
          nlinarith
        linarith
      have h_le_hyp_12132 : (Q' (e.up π) : ℝ) ≤ Q' (e.up π) * u := by nlinarith
      have hac : (a : ℝ) * c (e.lo π) ≤ 4 * ((Q' (e.lo π) : ℝ) * u) := by
        have : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
        nlinarith
      have h_le_hyp_7622 : (d π : ℝ) ≤ 5 * (Hn * u ^ 2 * Q' (e.lo π)) := by
        have h2 := Nat.ceil_lt_add_one
          (show (0:ℝ) ≤ Hn * u * ((a * c (e.lo π) : ℕ) : ℝ) by positivity)
        rw [← hd] at h2
        push_cast at h2
        have h3 : Hn * u * ((a : ℝ) * c (e.lo π)) ≤ Hn * u * (4 * ((Q' (e.lo π) : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hac (by positivity)
        have h4 : (1:ℝ) ≤ Hn * u ^ 2 * Q' (e.lo π) := by
          have : (1:ℝ) ≤ u ^ 2 := by nlinarith
          have : (1:ℝ) ≤ Hn * u ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have linear_recurrence_eq_lem_486 := (key _ (by linarith) (hbound (e.up π))).1
      have linear_recurrence_eq_lem_500 := (key _ (by linarith) (hbound (e.lo π))).2
      have hsum : (c (e.up π) : ℝ) + d π ≤ Real.exp U / 2 := by nlinarith
      have h_step_hyp_1454 : (0:ℝ) ≤ (c (e.up π) : ℝ) + d π := by positivity
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    have hlo : ∀ π, (q (e.lo π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.lo π) ∧ (Q' (e.lo π) : ℝ) ≤ Q₀ (e.lo π) ∧
        (Q₀ (e.lo π) : ℝ) ≤ Real.exp U ∧ (Q' (e.lo π) : ℝ) * u ≤ e.matrix_linear_prop_lem_860 a Q₀ (e.lo π) ∧
        (e.matrix_linear_prop_lem_860 a Q₀ (e.lo π) : ℝ) ≤ Real.exp U := by
      intro π
      obtain ⟨m, hm⟩ := ha.2 π
      have h := hQ' (e.lo π)
      rw [core_arithmetic_eq_lem_3734, hm, Nat.mul_div_cancel_left m ha0] at h
      rw [core_arithmetic_eq_lem_3734, h_step_hyp_20778, Nat.mul_div_cancel_left _ ha0, hm]
      push_cast
      have hQl := h_step_hyp_9322 (e.lo π)
      have h_closed_hyp_62 := polynomial_rings_eq_lem_148 (e.lo π)
      have h_eq_hyp_514 := hcu (e.lo π)
      have hc0 : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
      have h_le_hyp_12132 : (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      have linear_recurrence_eq_lem_486 := (key _ (by linarith) (hbound (e.lo π))).1
      have hm0 : (0:ℝ) ≤ m * sc.T ^ 10 := by positivity
      have hac : (c (e.lo π) : ℝ) ≤ a * c (e.lo π) := by nlinarith
      refine ⟨?_, by linarith, by nlinarith, h_closed_hyp_62, by linarith⟩
      have : (a : ℝ) * m * sc.T ^ 10 ≤ 2 * (m * sc.T ^ 10) := by nlinarith
      have : 2 * (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      nlinarith
    have coreArithmeticDef_2274 : ∀ j, (q (e (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ (e (Sum.inr j)) ∧
        (Q' (e (Sum.inr j)) : ℝ) ≤ Q₀ (e (Sum.inr j)) ∧ (Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U ∧
        (Q' (e (Sum.inr j)) : ℝ) * u ≤ e.matrix_linear_prop_lem_860 a Q₀ (e (Sum.inr j)) ∧
        (e.matrix_linear_prop_lem_860 a Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U := by
      intro j
      have h := hQ' (e (Sum.inr j))
      rw [h_step_hyp_49592] at h
      rw [h_step_hyp_49592, h_mem_hyp_3374]
      have hQl := h_step_hyp_9322 (e (Sum.inr j))
      have h_closed_hyp_62 := polynomial_rings_eq_lem_148 (e (Sum.inr j))
      have h_eq_hyp_514 := hcu (e (Sum.inr j))
      have h_le_hyp_12132 : (Q' (e (Sum.inr j)) : ℝ) ≤ Q' (e (Sum.inr j)) * u := by nlinarith
      have linear_recurrence_eq_lem_486 := (key _ (by linarith) (hbound (e (Sum.inr j)))).1
      refine ⟨by linarith, by linarith, by linarith, h_closed_hyp_62, by linarith⟩
    intro α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact mvpoly_poly_ideal_exists_lem_42 π
      · exact hlo π
    · exact coreArithmeticDef_2274 j
  refine ⟨Q₀, fun α => ⟨?_⟩, fun α => ⟨?_⟩, ⟨ha.1, fun π => ?_⟩, fun α => (core_arithmetic_eq_lem_7230 α).1,
    fun α => h_step_hyp_40014 _ α (core_arithmetic_eq_lem_7230 α).2.1 (core_arithmetic_eq_lem_7230 α).2.2.1, fun α => (core_arithmetic_eq_lem_7230 α).2.2.2.1,
    fun α => h_step_hyp_40014 _ α (by nlinarith [(core_arithmetic_eq_lem_7230 α).2.2.2.1, h_step_hyp_9322 α]) (core_arithmetic_eq_lem_7230 α).2.2.2.2, fun π => ?_⟩
  · have h1 : (0:ℝ) < Q₀ α := lt_of_lt_of_le (mul_pos (by linarith [polynomial_rings_eq_lem_774 α]) hs) (core_arithmetic_eq_lem_7230 α).1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · have h1 : (0:ℝ) < e.matrix_linear_prop_lem_860 a Q₀ α :=
      lt_of_lt_of_le (mul_pos (by linarith [h_step_hyp_9322 α]) (by linarith)) (core_arithmetic_eq_lem_7230 α).2.2.2.1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · rw [h_step_hyp_20778]; exact dvd_mul_right a _
  · rw [h_step_hyp_20778, h_step_hyp_56302, hd]
    have h1 := Nat.le_ceil (Hn * u * ((a * c (e.lo π) : ℕ) : ℝ))
    have h0 : (0:ℝ) ≤ c (e.up π) := Nat.cast_nonneg _
    push_cast at h1 ⊢
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs2512
