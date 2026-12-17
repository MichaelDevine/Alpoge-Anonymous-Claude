module

public import Proofs.Matrix.MatrixDetZmod23

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem exp_le_lem_37 (g : aux_sym_6503) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.fld_2681.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.fld_2271.le

theorem aux_lem_5310 (g : aux_sym_6503) {i i' : ℕ} (h : i ≠ i') : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := exp_le_lem_37 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := exp_le_lem_37 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem aux_lt_lem_876 {g : aux_sym_6503} (s : AuxNs38 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) (m : ℕ) :
    s.aux_sym_3831 m μ = if m < s.f i then s.φ i else 0 := by
  unfold AuxNs38.aux_sym_3831
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_apply, hμ]
  · intro i' _ aux_sym_8036
    have hn : μ ∉ g.aux_sym_2084 i' := fun h' => Set.disjoint_left.1 (aux_lem_5310 g aux_sym_8036) h' hμ
    simp [Set.indicator_apply, hn]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem aux_eq_zero_lem_373 {g : aux_sym_6503} (s : AuxNs38 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) (m : ℕ) :
    s.aux_sym_3831 m μ = 0 := by
  unfold AuxNs38.aux_sym_3831
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, hμ i (Finset.mem_range.1 hi)]

theorem aux_le_lem_5108 {g : aux_sym_6503} (s : AuxNs38 g) (m : ℕ) (μ : ℝ) : s.aux_sym_3831 m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [aux_lt_lem_876 s hi hμ]
    split_ifs
    · exact s.fld_1363 i
    · exact zero_le_one
  · push_neg at h
    rw [aux_eq_zero_lem_373 s h]
    exact zero_le_one

theorem aux_lem_22061 {g : aux_sym_6503} (s : AuxNs38 g) {n : ℕ} (hf : ∀ i, s.f i ≤ n) : AuxNs5949 n s.aux_sym_3831 := by
  refine ⟨fun m => ?_, ⟨1, aux_le_lem_5108 s⟩, fun m μ => ?_, fun m hm => ?_⟩
  · change Measurable fun μ => ∑ i ∈ Finset.range g.K,
      (if m < s.f i then s.φ i * (g.aux_sym_2084 i).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : m < s.f i
    · simp only [h, if_true]
      exact (measurable_one.indicator (by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc)).const_mul _
    · simp only [h, if_false]
      exact measurable_const
  · unfold AuxNs38.aux_sym_3831
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_rfl
  · funext μ
    simp only [AuxNs38.aux_sym_3831, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : ¬ m < s.f i := by have := hf i; omega
    simp [hn]

theorem aux_lem_17854 {g : aux_sym_6503} (s : AuxNs38 g) : g.AuxNs4445 s.aux_sym_3831 := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => aux_eq_zero_lem_373 s hμ m⟩
  rw [aux_lt_lem_876 s hi hμ, aux_lt_lem_876 s hi hμ']

theorem nnreal_le_lem_49 {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact zero_le_one
  · exact le_rfl

theorem nnreal_le_lem_25 {m a b : ℕ} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact zero_le_one
  · exact le_rfl

theorem aux_lem_5388 (h : expNnrealDef_4) : zmodDistExpDef := by
  obtain ⟨c, hc⟩ := aux_sym_4519 h
  refine ⟨c, ?_⟩
  intro w sc g hR q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard S hφ hf l L aux_sym_7472 hout hL N _ h_step_41925 h_step_39495 _ _ _ _ X T₀ T₁ h_step_44881 h_step_49748
    h_step_832 aux_sym_4014 _ U hU hU₀ hU₁ hQb hE hN hN' u u' h_step_22072 hu hu' V₀ V₀' h_step_47763 h_step_15491 hp hp' x x' hx hx'
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_10464 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have h_step_32633 : ∀ i, (S (some (.inr j))).f i ≤ (S none).f i ∧ (S none).f i ≤ (S (some (.inr j))).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + L
    · rw [aux_sym_7472 i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_step_26770 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) :=
    exp_le_lem_37 g (by omega)
  have hhi : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := exp_le_lem_37 g (show min (l + L) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have aux_sym_7858 : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_step_28292 : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      q₀ * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + L) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + L := by
      exact_mod_cast (show min (l + L) g.K ≤ min l g.K + L by omega)
    linarith
  have h_step_7444 : ∀ m μ, (S (some (.inr j))).aux_sym_3831 m μ ≤ (S none).aux_sym_3831 m μ ∧
      (S none).aux_sym_3831 (m + 1) μ ≤ (S (some (.inr j))).aux_sym_3831 m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      have key : ∀ (s : AuxNs38 g) (m : ℕ), s.aux_sym_3831 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => aux_lt_lem_876 s hi h_step_27829 m
      simp only [key, hφ]
      exact ⟨nnreal_le_lem_49 (h_step_32633 i).1, nnreal_le_lem_25 (h_step_32633 i).2⟩
    · push_neg at hμ
      simp only [aux_eq_zero_lem_373 _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S none).aux_sym_3831 m μ : ℝ) - (S (some (.inr j))).aux_sym_3831 m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S none).aux_sym_3831 m μ : ℝ) - (S (some (.inr j))).aux_sym_3831 m μ) ∧
        g.β * (((S none).aux_sym_3831 m μ : ℝ) - (S (some (.inr j))).aux_sym_3831 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
    · obtain ⟨i, hi, h_step_27829⟩ := hμ
      have key : ∀ (s : AuxNs38 g) (m : ℕ), s.aux_sym_3831 m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => aux_lt_lem_876 s hi h_step_27829 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + L
      · have hfi := aux_sym_7472 i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j))).f i := by
          by_contra aux_sym_8036
          rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h1 | h1
          · simp [h1, show m < (S (some (.inr j))).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j))).f i + 1 by omega, show ¬ m < (S (some (.inr j))).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j))).f i)), if_neg (lt_irrefl ((S (some (.inr j))).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_step_27829.1
        have h_step_55639 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_step_27829.2
        have e1 := exp_le_lem_37 g (show min l g.K ≤ i by omega)
        have e2 := exp_le_lem_37 g (show i + 1 ≤ min (l + L) g.K by omega)
        rw [Nat.cast_succ] at e2
        have aux_sym_7858 : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le aux_sym_10464, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [aux_eq_zero_lem_373 _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  exact hc w sc g hR q₀ hq₀ σ₀ σ₁ j hcard (fun α => (S α).aux_sym_3831) (fun α => aux_lem_22061 (S α) (hf α))
    (fun α => aux_lem_17854 (S α)) (fun α => aux_le_lem_5108 (S α)) g.β _ _ le_rfl
    (le_mul_of_one_le_right hβ.le aux_sym_10464) hlo h_step_26770 hhi h_step_28292 h_step_7444 hdiff N h_step_41925 h_step_39495 X T₀ T₁ h_step_44881 h_step_49748 h_step_832 aux_sym_4014 U hU
    hU₀ hU₁ hQb hE hN hN' u u' h_step_22072 hu hu' V₀ V₀' h_step_47763 h_step_15491 hp hp' x x' hx hx'

end aux_sym_9833
