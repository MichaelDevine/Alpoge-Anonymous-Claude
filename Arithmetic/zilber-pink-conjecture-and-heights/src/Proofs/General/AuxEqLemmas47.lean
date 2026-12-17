module
public import Proofs.Finset.FinsetSumEq28

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs4213

open scoped BigOperators

variable {e al aux_sym_4184 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace AuxNs6219

theorem aux_eq_lem_2446 (h : AuxNs327 e al aux_sym_4184 ω n i₀) : max (a' e al aux_sym_4184 ω n 0 - aux_sym_5344 e) 0 = aux_sym_3582 e al aux_sym_4184 ω n 0 := by
  have hq := aux_le_lem_10462 h 0
  have hw := h.fld_2652 0
  have he := h.aux_sym_2272
  have hg := le_max_right (aux_sym_9676 al aux_sym_4184) 0
  have aux_sym_4786 : T e al aux_sym_4184 ω 0 = min ((1 - max (aux_sym_9676 al aux_sym_4184) 0) / 2) (ω 0 + 1 - aux_sym_5344 e) := by
    rw [← aux_eq_lem_7147]
    rfl
  unfold aux_sym_3582 p aux_sym_358 aux_sym_768 AuxNs5789.auxDef_4841 AuxNs5789.aux_sym_8356
  rw [if_pos rfl, aux_sym_4786]
  unfold a' aux_sym_5344
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ω 0 + 1 + q e al aux_sym_4184 ω n 0 - (1 / 2 + e))]
  rcases le_or_gt (ω 0 + max (aux_sym_9676 al aux_sym_4184) 0 / 2 - e) 0 with hc | hc
  · rw [min_eq_right (by linarith : ω 0 + 1 - (1 / 2 + e) ≤ (1 - max (aux_sym_9676 al aux_sym_4184) 0) / 2),
      max_eq_right (by linarith : (ω 0 + max (aux_sym_9676 al aux_sym_4184) 0 + ω 0) / 2 - e ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : (1 - max (aux_sym_9676 al aux_sym_4184) 0) / 2 ≤ ω 0 + 1 - (1 / 2 + e)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (ω 0 + max (aux_sym_9676 al aux_sym_4184) 0 + ω 0) / 2 - e)]
    ring

theorem aux_lt_lem_899 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) (hb : aux_sym_4699 e ω i < aux_sym_768 e al aux_sym_4184 ω i) :
    0 < aux_sym_9676 al aux_sym_4184 ∧ T e al aux_sym_4184 ω i = 1 - al + aux_sym_4184 := by
  have hY : 0 ≤ aux_sym_4699 e ω i := le_max_right _ _
  have hX : 0 < (AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i + ω i) / 2 - e := by
    have h1 : 0 < aux_sym_768 e al aux_sym_4184 ω i := hY.trans_lt hb
    unfold aux_sym_768 AuxNs5789.auxDef_4841 at h1
    rcases lt_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (lt_irrefl 0)
  have hP : 2 * e < AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i + ω i := by linarith
  have he := h.aux_sym_1729
  have hg : 0 < aux_sym_9676 al aux_sym_4184 := by
    by_contra hc
    push_neg at hc
    have hmono : Monotone ω := monotone_nat_of_le_succ fun j => by
      have := h.fld_1655 j
      rw [max_eq_right hc] at this
      linarith
    have hz : ∀ j, ω j = 0 := fun j =>
      le_antisymm ((hmono (Nat.le_add_right j i₀)).trans (h.aux_sym_954 _ (Nat.le_add_left i₀ j)).le)
        (h.fld_2652 j)
    have hp : AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i = 0 := by
      unfold AuxNs5789.aux_sym_8356
      split_ifs
      · rw [hz 0, max_eq_right hc]
        ring
      · exact hz _
    rw [hp, hz i] at hP
    linarith
  have h_step_14244 : auxDef_12267 al aux_sym_4184 = 1 - al + aux_sym_4184 := by
    rw [aux_eq_lem_7147, max_eq_left hg.le]
    unfold aux_sym_9676
    ring
  refine ⟨hg, ?_⟩
  have h0 : e - aux_sym_9676 al aux_sym_4184 / 2 ≤ ω 0 := by
    cases i with
    | zero =>
      unfold AuxNs5789.aux_sym_8356 at hP
      rw [if_pos rfl, max_eq_left hg.le] at hP
      linarith
    | succ j =>
      unfold AuxNs5789.aux_sym_8356 at hP
      rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
      have := h.aux_sym_524 (Nat.zero_le j)
      have := h.aux_sym_524 (Nat.zero_le (j + 1))
      linarith
  have aux_sym_4786 : T e al aux_sym_4184 ω 0 = 1 - al + aux_sym_4184 := by
    have h1 : auxDef_12267 al aux_sym_4184 ≤ ω 0 + 1 - aux_sym_5344 e := by
      rw [h_step_14244]
      unfold aux_sym_9676 at h0
      unfold aux_sym_5344
      linarith
    simp only [T]
    rw [min_eq_left h1, h_step_14244]
  have step : ∀ l, l + 1 ≤ i → 2 * e ≤ ω l + ω (l + 1) := by
    intro l hl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    unfold AuxNs5789.aux_sym_8356 at hP
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
    have := h.aux_sym_524 (show l ≤ j by omega)
    have := h.aux_sym_524 (show l + 1 ≤ j + 1 by omega)
    linarith
  have aux_sym_3246 : ∀ l, l ≤ i → T e al aux_sym_4184 ω l = 1 - al + aux_sym_4184 := by
    intro l
    induction l with
    | zero => exact fun _ => aux_sym_4786
    | succ l ih =>
      intro hl
      have hs := step l hl
      have hc := ih (by omega)
      have h1 : T e al aux_sym_4184 ω l ≤ T e al aux_sym_4184 ω l + ω l + ω (l + 1) - 2 * e := by linarith
      have h2 : (0 : ℝ) ≤ 1 - al + aux_sym_4184 := by
        have := h.aux_sym_7446
        have := h.fld_2558
        linarith
      rw [aux_lem_1602 h l, min_eq_left h1, hc, max_eq_right h2]
  exact aux_sym_3246 i le_rfl

theorem aux_eq_lem_131 (i : ℕ) :
    d e al aux_sym_4184 ω n i = aux_sym_358 e al aux_sym_4184 ω i + 2 * aux_sym_10288 e al aux_sym_4184 ω i + (aux_sym_768 e al aux_sym_4184 ω i - aux_sym_4699 e ω i) := by
  unfold d aux_sym_3582 aux_sym_9477 p
  ring

theorem aux_le_lem_625 {T κ τ Δ al aux_sym_4184 g : ℝ} (hτ : τ = T - κ)
    (hκ : (al - aux_sym_4184 < T ∧ κ = T) ∨ (T ≤ al - aux_sym_4184 ∧ κ = min T aux_sym_4184))
    (h_step_36501 : 0 ≤ Δ) (h_step_51482 : Δ ≤ g) (hg : g = max (2 * al - 1 - 2 * aux_sym_4184) 0)
    (hT : T ≤ 1 - al + aux_sym_4184) (h_step_11726 : 0 < Δ → T = 1 - al + aux_sym_4184) (hd : τ + 2 * κ + Δ ≤ 1) (aux_sym_8854 : al ≤ 1) :
    max (2 * min (τ + 2 * κ + Δ) al - (τ + 2 * κ + Δ) - 2 * aux_sym_4184) 0 = τ + Δ ∧
      (0 < τ → κ = aux_sym_4184 ∧ τ + 2 * κ + Δ ≤ al) := by
  rcases hκ with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have h_step_31128 : τ = 0 := by
      rw [hτ, hk]
      ring
    have h_step_5611 : g ≤ 0 := by
      rw [hg]
      exact max_le (by linarith) le_rfl
    have h_step_22471 : Δ = 0 := by linarith
    have hm := min_le_right (τ + 2 * κ + Δ) al
    refine ⟨(max_eq_right ?_).trans ?_, fun ht => absurd ht (by rw [h_step_31128]; exact lt_irrefl 0)⟩
    · linarith
    · linarith
  · rcases le_or_gt T aux_sym_4184 with h_step_18917 | h_step_18917
    · have hk' : κ = T := by rw [hk, min_eq_left h_step_18917]
      have h_step_31128 : τ = 0 := by
        rw [hτ, hk']
        ring
      have h_step_36627 : τ + 2 * κ + Δ ≤ al := by
        rcases h_step_36501.lt_or_eq with hp | hz
        · have := h_step_11726 hp
          linarith
        · rw [h_step_31128, hk', ← hz]
          linarith
      rw [min_eq_left h_step_36627]
      refine ⟨?_, fun ht => absurd ht (by rw [h_step_31128]; exact lt_irrefl 0)⟩
      rcases h_step_36501.lt_or_eq with hp | hz
      · have := h_step_11726 hp
        refine (max_eq_left ?_).trans ?_
        · linarith
        · linarith
      · refine (max_eq_right ?_).trans ?_
        · linarith
        · linarith
    · have hk' : κ = aux_sym_4184 := by rw [hk, min_eq_right h_step_18917.le]
      have h_step_36627 : τ + 2 * κ + Δ  ≤ al := by
        rcases h_step_36501.lt_or_eq with hp | hz
        · have h1 := h_step_11726 hp
          have h2 : g = 2 * al      - 1 - 2 * aux_sym_4184 := by
            rw [hg]
            exact max_eq_left (by   linarith)
          rw [hτ, hk']
          linarith
        · rw [hτ, hk', ← hz]
          linarith
      rw [min_eq_left h_step_36627]
      refine ⟨(max_eq_left ?_).trans ?_, fun _ => ⟨hk', h_step_36627⟩⟩
      · rw [hτ, hk']
        linarith
      · rw [hτ, hk']
        ring

theorem aux_lem_16506 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) (hd : d e al aux_sym_4184 ω n i ≤ 1) :
    max (2 * min (d e al aux_sym_4184 ω n i) al - d e al aux_sym_4184 ω n i - 2 * aux_sym_4184) 0 =
        aux_sym_358 e al aux_sym_4184 ω i + (aux_sym_768 e al aux_sym_4184 ω i - aux_sym_4699 e ω i) ∧
      (0 < aux_sym_358 e al aux_sym_4184 ω i → aux_sym_10288 e al aux_sym_4184 ω i = aux_sym_4184 ∧ d e al aux_sym_4184 ω n i ≤ al) := by
  rw [aux_eq_lem_131] at hd ⊢
  have hκ : (al - aux_sym_4184 < T e al aux_sym_4184 ω i ∧ aux_sym_10288 e al aux_sym_4184 ω i = T e al aux_sym_4184 ω i) ∨
      (T e al aux_sym_4184 ω i ≤ al - aux_sym_4184 ∧ aux_sym_10288 e al aux_sym_4184 ω i = min (T e al aux_sym_4184 ω i) aux_sym_4184) := by
    unfold aux_sym_10288
    split_ifs with hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨not_lt.mp hc, rfl⟩
  have hT : T e al aux_sym_4184 ω i ≤ 1 - al + aux_sym_4184 := by
    have := aux_sym_10381 h i
    have := le_max_left (aux_sym_9676 al aux_sym_4184) 0
    unfold aux_sym_9676 at *
    linarith
  exact aux_le_lem_625 rfl hκ (sub_nonneg.mpr (aux_le_lem_2357 h i).1) (aux_le_lem_413 h i).1 rfl hT
    (fun hp => (aux_lt_lem_899 h i (by linarith)).2) hd h.aux_sym_7446

end AuxNs6219

end aux_sym_9833.AuxNs4213
