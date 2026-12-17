module

public import Proofs.NumberField.NumberFieldMvpolyFinrank92
public import Proofs.NumberField.NumberFieldFinrankAlgHomEq4
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Real aux_sym_4157 AuxNs3019.AuxNs1254 AuxNs3019.AuxNs2440

private lemma mvpoly_eval_ne_zero_of_finset_lem {K : Type} [Field K] {k n : ℕ}
    (G : MvPolynomial (Fin k) K) (hG : G ≠ 0) (aux_sym_8921 : G.totalDegree ≤ n) (s : Finset K)
    (hs : n + 1 ≤ s.card) : ∃ x : Fin k → K, (∀ i, x i ∈ s) ∧ MvPolynomial.eval x G ≠ 0 := by
  by_contra! h
  refine hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ s) (fun i ↦ ?_) h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((G.degreeOf_le_totalDegree i).trans aux_sym_8921)) hs

private lemma finset_card_le_lem_37 {K : Type} {M n : ℕ} (e : Fin M → K) (T : Set K)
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
  have aux_sym_8036 := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin M).le)
  refine ⟨u.filter fun x ↦ ∀ a, x ≠ e a, ?_, fun x hx ↦ ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := u) fun x ↦ ∀ a, x ≠ e a
    omega
  · obtain ⟨hxu, hxe⟩ := Finset.mem_filter.1 hx
    exact ⟨hUT hxu, hxe⟩

theorem aux_lem_31792 : auxDef_11290 := by
  intro h_step_15425 h_step_41714 M d t n C hF K _ _ e e' T hd he aux_sym_7719 hT
  obtain ⟨G, h_step_41509, h_step_53182, h_step_8303⟩ := hF K hd e he
  obtain ⟨s, hs, h_step_53037⟩ := finset_card_le_lem_37 e T hT
  obtain ⟨x, hxs, h_step_48548⟩ := mvpoly_eval_ne_zero_of_finset_lem G h_step_41509 h_step_53182 s hs
  have hxe : ∀ i a, x i ≠ e a := fun i ↦ (h_step_53037 _ (hxs i)).2
  obtain ⟨h_step_40890, h_step_16316⟩ := h_step_15425 K M _ e e' x he aux_sym_7719 hxe
  have h_step_7688 := h_step_8303 x hxe h_step_48548
  have hb := h_step_41714 K M e he
  have hb' := h_step_41714 K M e' aux_sym_7719
  rw [Finset.sum_sub_distrib] at h_step_40890
  have aux_sym_5952 : 0 ≤ aux_sym_7000 e := Finset.sum_nonneg fun a _ ↦ aux_sym_6339 (e a)
  have hJ' : 0 ≤ aux_sym_7000 e' := Finset.sum_nonneg fun a _ ↦ aux_sym_6339 (e' a)
  have hD : 0 ≤ log |(discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have aux_sym_1538 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast finrank_pos
  have h_step_16601 : log |(discr K : ℝ)| / d ≤ log |(discr K : ℝ)| := div_le_self hD aux_sym_1538
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have aux_sym_9449 : (0 : ℝ) < t + 1 := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have aux_sym_3785 : ε ≤ 1 := by
    rw [hε, div_le_one aux_sym_9449]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  set X := aux_sym_7000 e + aux_sym_7000 e' + log |(discr K : ℝ)| with hX
  set B : ℝ := 4 * M ^ 2 + C with hB
  have hsum : ∑ i, (aux_sym_5624 e e' (x i) - ε * ht (x i)) ≤ (4 * M + 3) * X + B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hεp := mul_le_mul_of_nonneg_left h_step_16316 hε0
    have h_step_25043 : ε * aux_sym_7000 e ≤ aux_sym_7000 e := mul_le_of_le_one_left aux_sym_5952 aux_sym_3785
    have h_step_38491 : 0 ≤ (M : ℝ) * log |(discr K : ℝ)| := mul_nonneg (Nat.cast_nonneg M) hD
    linarith
  have hk : (1 : ℝ) ≤ ((4 * M + 3) * (t + 1) : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have aux_sym_6142 : (0 : ℝ) < ((4 * M + 3) * (t + 1) : ℕ) := zero_lt_one.trans_le hk
  have h_step_47938 : ∑ _i : Fin ((4 * M + 3) * (t + 1)),
      ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) = (4 * M + 3) * X + B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ aux_sym_6142.ne']
  have aux_sym_8036 : (Finset.univ : Finset (Fin ((4 * M + 3) * (t + 1)))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, by positivity⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le aux_sym_8036 (hsum.trans_eq h_step_47938.symm)
  refine ⟨x i, (h_step_53037 _ (hxs i)).1, hxe i, ?_⟩
  have h_step_53579 : ε * ((4 * M + 3) * (t + 1) : ℕ) = 4 * M + 3 := by
    rw [hε]
    push_cast
    field_simp
  have h_step_23733 : B ≤ B * ((4 * M + 3) * (t + 1) : ℕ) := le_mul_of_one_le_right (by positivity) hk
  have hq : ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) ≤ ε * X + B := by
    rw [div_le_iff₀ aux_sym_6142]
    have aux_sym_4200 : (ε * X + B) * ((4 * M + 3) * (t + 1) : ℕ) =
        ε * ((4 * M + 3) * (t + 1) : ℕ) * X + B * ((4 * M + 3) * (t + 1) : ℕ) := by ring
    rw [aux_sym_4200, h_step_53579]
    linarith
  push_cast
  linarith

end AuxNs3019.AuxNs4487
