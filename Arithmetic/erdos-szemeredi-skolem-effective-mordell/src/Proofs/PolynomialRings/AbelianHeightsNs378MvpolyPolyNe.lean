module

public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2
public import Proofs.AbelianHeights.AbelianHeightsNs378FinrankLt100
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module Real AbcStatement Corollaries.ArtinGaloisNs490 Corollaries.WittSubspaceNs402

private lemma mvpoly_poly_ne_zero_lem_164 {K : Type} [Field K] {k n : ℕ}
    (G : MvPolynomial (Fin k) K) (hG : G ≠ 0) (IsPolyCoeffNatDegLePred6 : G.totalDegree ≤ n) (s : Finset K)
    (hs : n + 1 ≤ s.card) : ∃ x : Fin k → K, (∀ i, x i ∈ s) ∧ MvPolynomial.eval x G ≠ 0 := by
  by_contra! h
  refine hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ s) (fun i ↦ ?_) h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((G.degreeOf_le_totalDegree i).trans IsPolyCoeffNatDegLePred6)) hs

private lemma card_ne_of_ncard_lem {K : Type} {M n : ℕ} (e : Fin M → K) (T : Set K)
    (hT : ((n + M : ℕ) : ℕ∞) < T.encard) :
    ∃ s : Finset K, n + 1 ≤ s.card ∧ ∀ x ∈ s, x ∈ T ∧ ∀ a, x ≠ e a := by
  classical
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hT)
  obtain ⟨u, rfl⟩ := (Set.finite_of_encard_eq_coe (k := n + M + 1) hU).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hU
  have hu : u.card = n + M + 1 := by exact_mod_cast hU
  have hsub : (u.filter fun x ↦ ¬ ∀ a, x ≠ e a) ⊆ Finset.univ.image e := by
    intro x hx
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    push Not at hx
    obtain ⟨a, rfl⟩ := hx
    exact Finset.mem_image_of_mem e (Finset.mem_univ a)
  have coeff_ne_zero_of_val_lem := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin M).le)
  refine ⟨u.filter fun x ↦ ∀ a, x ≠ e a, ?_, fun x hx ↦ ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := u) fun x ↦ ∀ a, x ≠ e a
    omega
  · obtain ⟨hxu, hxe⟩ := Finset.mem_filter.1 hx
    exact ⟨hUT hxu, hxe⟩

theorem polynomial_rings_eq_lem_7084 : IsPolynomialRingsEqPred1332 := by
  intro h_ne_zero_hyp_538 h_mem_hyp_3230 M d t n C hF K _ _ e e' T hd he matrix_linear_eq_zero_lem_1192 hT
  obtain ⟨G, h_ne_zero_hyp_1506, h_supp_le_hyp_2, h_step_hyp_9454⟩ := hF K hd e he
  obtain ⟨s, hs, h_sum_hyp_338⟩ := card_ne_of_ncard_lem e T hT
  obtain ⟨x, hxs, h_ne_zero_hyp_1812⟩ := mvpoly_poly_ne_zero_lem_164 G h_ne_zero_hyp_1506 h_supp_le_hyp_2 s hs
  have hxe : ∀ i a, x i ≠ e a := fun i ↦ (h_sum_hyp_338 _ (hxs i)).2
  obtain ⟨h_card_hyp_132, h_step_hyp_18460⟩ := h_ne_zero_hyp_538 K M _ e e' x he matrix_linear_eq_zero_lem_1192 hxe
  have h_eq_hyp_1326 := h_step_hyp_9454 x hxe h_ne_zero_hyp_1812
  have hb := h_mem_hyp_3230 K M e he
  have hb' := h_mem_hyp_3230 K M e' matrix_linear_eq_zero_lem_1192
  rw [Finset.sum_sub_distrib] at h_card_hyp_132
  have matrix_eq_zero_lem_168 : 0 ≤ sumDef_416 e := Finset.sum_nonneg fun a _ ↦ log_height_le_lem_88 (e a)
  have hJ' : 0 ≤ sumDef_416 e' := Finset.sum_nonneg fun a _ ↦ log_height_le_lem_88 (e' a)
  have hD : 0 ≤ log |(discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast finrank_pos
  have h_le_hyp_4568 : log |(discr K : ℝ)| / d ≤ log |(discr K : ℝ)| := div_le_self hD core_arithmetic_eq_lem_3242
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t + 1 := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have prop_fld_734 : ε ≤ 1 := by
    rw [hε, div_le_one matrix_linear_exists_lem_1318]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  set X := sumDef_416 e + sumDef_416 e' + log |(discr K : ℝ)| with hX
  set B : ℝ := 4 * M ^ 2 + C with hB
  have hsum : ∑ i, (matrixLinearDef_792 e e' (x i) - ε * ht (x i)) ≤ (4 * M + 3) * X + B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hεp := mul_le_mul_of_nonneg_left h_step_hyp_18460 hε0
    have h_eq_hyp_4386 : ε * sumDef_416 e ≤ sumDef_416 e := mul_le_of_le_one_left matrix_eq_zero_lem_168 prop_fld_734
    have h_step_hyp_43588 : 0 ≤ (M : ℝ) * log |(discr K : ℝ)| := mul_nonneg (Nat.cast_nonneg M) hD
    linarith
  have hk : (1 : ℝ) ≤ ((4 * M + 3) * (t + 1) : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < ((4 * M + 3) * (t + 1) : ℕ) := zero_lt_one.trans_le hk
  have h_eq_hyp_8354 : ∑ _i : Fin ((4 * M + 3) * (t + 1)),
      ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) = (4 * M + 3) * X + B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ core_arithmetic_exists_lem_758.ne']
  have coeff_ne_zero_of_val_lem : (Finset.univ : Finset (Fin ((4 * M + 3) * (t + 1)))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, by positivity⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le coeff_ne_zero_of_val_lem (hsum.trans_eq h_eq_hyp_8354.symm)
  refine ⟨x i, (h_sum_hyp_338 _ (hxs i)).1, hxe i, ?_⟩
  have h_step_hyp_60538 : ε * ((4 * M + 3) * (t + 1) : ℕ) = 4 * M + 3 := by
    rw [hε]
    push_cast
    field_simp
  have h_sum_hyp_130 : B ≤ B * ((4 * M + 3) * (t + 1) : ℕ) := le_mul_of_one_le_right (by positivity) hk
  have hq : ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) ≤ ε * X + B := by
    rw [div_le_iff₀ core_arithmetic_exists_lem_758]
    have matrix_linear_eq_lem_5150 : (ε * X + B) * ((4 * M + 3) * (t + 1) : ℕ) =
        ε * ((4 * M + 3) * (t + 1) : ℕ) * X + B * ((4 * M + 3) * (t + 1) : ℕ) := by ring
    rw [matrix_linear_eq_lem_5150, h_step_hyp_60538]
    linarith
  push_cast
  linarith

end Corollaries.AbelianHeightsNs378
