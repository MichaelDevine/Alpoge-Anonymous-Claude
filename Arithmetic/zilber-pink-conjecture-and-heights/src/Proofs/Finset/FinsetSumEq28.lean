module
public import Proofs.Finset.FinsetCardSumEq20

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs4213

open scoped BigOperators

variable {e al aux_sym_4184 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace AuxNs6219

theorem aux_eq_lem_7147 : auxDef_12267 al aux_sym_4184 = (1 - max (aux_sym_9676 al aux_sym_4184) 0) / 2 := by
  unfold auxDef_12267 aux_sym_9676
  rcases le_total (2 * al - 1 - 2 * aux_sym_4184) 0 with hg | hg
  · have h1 : (1 : ℝ) / 2 ≤ 1 - al + aux_sym_4184 := by linarith
    rw [max_eq_right hg, min_eq_left h1]
    norm_num
  · have h1 : 1 - al + aux_sym_4184 ≤ (1 : ℝ) / 2 := by linarith
    rw [max_eq_left hg, min_eq_right h1]
    ring

theorem aux_le_lem_9137 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : 0 ≤ T e al aux_sym_4184 ω i := by
  cases i with
  | zero =>
    have h1 := h.aux_sym_7446
    have h2 := h.fld_2558
    have h3 := h.fld_2652 0
    have h4 := h.aux_sym_2272
    simp only [T, auxDef_12267, aux_sym_5344]
    exact le_min (le_min (by norm_num) (by linarith)) (by linarith)
  | succ i =>
    simp only [T]
    exact le_max_left _ _

theorem aux_sym_10381 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : T e al aux_sym_4184 ω i ≤ (1 - max (aux_sym_9676 al aux_sym_4184) 0) / 2 := by
  rw [← aux_eq_lem_7147]
  induction i with
  | zero =>
    simp only [T]
    exact min_le_left _ _
  | succ i ih =>
    simp only [T]
    exact max_le ((aux_le_lem_9137 h i).trans ih) ((min_le_left _ _).trans ((min_le_left _ _).trans ih))

theorem aux_lem_1602 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    T e al aux_sym_4184 ω (i + 1) = max 0 (min (T e al aux_sym_4184 ω i) (T e al aux_sym_4184 ω i + ω i + ω (i + 1) - 2 * e)) := by
  have hT := aux_sym_10381 h i
  have hs := h.fld_1655 i
  have key : min (T e al aux_sym_4184 ω i) (T e al aux_sym_4184 ω i + ω i + ω (i + 1) - 2 * e) ≤ ω (i + 1) + 1 - aux_sym_5344 e := by
    by_contra hc
    push_neg at hc
    have h1 := hc.trans_le (min_le_left _ _)
    have h2 := hc.trans_le (min_le_right _ _)
    unfold aux_sym_5344 at h1 h2
    linarith
  simp only [T]
  rw [min_right_comm, min_eq_left key]

theorem aux_le_lem_2743 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : T e al aux_sym_4184 ω (i + 1) ≤ T e al aux_sym_4184 ω i := by
  rw [aux_lem_1602 h]
  exact max_le (aux_le_lem_9137 h i) (min_le_left _ _)

theorem aux_le_lem_2314 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    0 ≤ aux_sym_10288 e al aux_sym_4184 ω i ∧ aux_sym_10288 e al aux_sym_4184 ω i ≤ T e al aux_sym_4184 ω i := by
  have h0 := aux_le_lem_9137 h i
  unfold aux_sym_10288
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_min h0 h.fld_2558.le, min_le_left _ _⟩

theorem aux_eq_zero_lem_1997 (h : AuxNs327 e al aux_sym_4184 ω n i₀) {i : ℕ} (hi : T e al aux_sym_4184 ω i = 0) : aux_sym_10288 e al aux_sym_4184 ω i = 0 := by
  have := aux_le_lem_2314 h i
  rw [hi] at this
  exact le_antisymm this.2 this.1

theorem aux_lem_23822 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    q e al aux_sym_4184 ω n i = aux_sym_10288 e al aux_sym_4184 ω i + T e al aux_sym_4184 ω (i + 1) + q e al aux_sym_4184 ω n (i + 1) := by
  unfold q
  by_cases aux_sym_7472 : i + 1 < n
  · have hmem : i + 1 ∈ Finset.Ioo i n := Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i, aux_sym_7472⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have he : (Finset.Ioo i n).erase (i + 1) = Finset.Ioo (i + 1) n := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_Ioo]
      omega
    rw [he]
    ring
  · have hT : T e al aux_sym_4184 ω (i + 1) = 0 := (aux_eq_zero_lem_1415 h).2 _ (by omega)
    have h1 : ∑ l ∈ Finset.Ioo i n, (T e al aux_sym_4184 ω l + aux_sym_10288 e al aux_sym_4184 ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    have h2 : ∑ l ∈ Finset.Ioo (i + 1) n, (T e al aux_sym_4184 ω l + aux_sym_10288 e al aux_sym_4184 ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    rw [h1, h2, hT, aux_eq_zero_lem_1997 h hT]
    ring

theorem aux_le_lem_10462 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : 0 ≤ q e al aux_sym_4184 ω n i := by
  unfold q
  exact add_nonneg (aux_le_lem_2314 h i).1
    (Finset.sum_nonneg fun l _ => add_nonneg (aux_le_lem_9137 h l) (aux_le_lem_2314 h l).1)

theorem aux_eq_zero_lem_1160 (h : AuxNs327 e al aux_sym_4184 ω n i₀) {j : ℕ} (hj : T e al aux_sym_4184 ω j = 0) : q e al aux_sym_4184 ω n j = 0 := by
  have hz : ∀ l, j ≤ l → T e al aux_sym_4184 ω l = 0 := fun l hl =>
    le_antisymm ((antitone_nat_of_succ_le (aux_le_lem_2743 h) hl).trans hj.le) (aux_le_lem_9137 h l)
  unfold q
  rw [aux_eq_zero_lem_1997 h hj, Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Ioo] at hl
    rw [hz l hl.1.le, aux_eq_zero_lem_1997 h (hz l hl.1.le), add_zero], add_zero]

theorem aux_sym_5814 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    aux_sym_181 e al aux_sym_4184 ω n i = q e al aux_sym_4184 ω n (i + 1) + T e al aux_sym_4184 ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al aux_sym_4184 ω i - T e al aux_sym_4184 ω (i + 1)) / 2 := by
  unfold aux_sym_181 a' c' p aux_sym_358
  rw [aux_lem_23822 h i]
  ring

theorem aux_le_lem_9805 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : c' e al aux_sym_4184 ω n i ≤ a' e al aux_sym_4184 ω n (i + 1) := by
  have hT := aux_sym_10381 h i
  have hT' := aux_sym_10381 h (i + 1)
  have hs := h.fld_1655 i
  unfold a' c' p aux_sym_358
  rw [aux_lem_23822 h i]
  linarith

theorem aux_eq_lem_10082 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : auxDef_6884 e al aux_sym_4184 ω n i = aux_sym_181 e al aux_sym_4184 ω n i := by
  have := aux_le_lem_9805 h i
  have hle : c' e al aux_sym_4184 ω n i ≤ aux_sym_181 e al aux_sym_4184 ω n i := by
    unfold aux_sym_181
    linarith
  unfold auxDef_6884
  exact max_eq_right hle

theorem aux_lem_29178 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : auxDef_6431 e al aux_sym_4184 ω n (i + 1) = aux_sym_181 e al aux_sym_4184 ω n i := by
  have := aux_le_lem_9805 h i
  have hle : aux_sym_181 e al aux_sym_4184 ω n i ≤ a' e al aux_sym_4184 ω n (i + 1) := by
    unfold aux_sym_181
    linarith
  simp only [auxDef_6431]
  exact min_eq_right hle

theorem aux_eq_lem_9666 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    max (aux_sym_181 e al aux_sym_4184 ω n i - aux_sym_5344 e) 0 = aux_sym_9477 e al aux_sym_4184 ω n i := by
  have hsucc := aux_lem_1602 h i
  have h0 := aux_le_lem_9137 h i
  have aux_sym_1386 := aux_le_lem_10462 h (i + 1)
  rw [aux_sym_5814 h i]
  unfold aux_sym_9477 aux_sym_4699 AuxNs5789.auxDef_2225 aux_sym_5344
  rw [aux_lem_23822 h i]
  rcases le_or_gt 0 (ω i + ω (i + 1) - 2 * e) with hs | hs
  · have hT : T e al aux_sym_4184 ω (i + 1) = T e al aux_sym_4184 ω i := by
      rw [hsucc, min_eq_left (by linarith : T e al aux_sym_4184 ω i ≤ T e al aux_sym_4184 ω i + ω i + ω (i + 1) - 2 * e),
        max_eq_right h0]
    rw [hT]
    refine (max_eq_left ?_).trans ?_
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (ω i + ω (i + 1)) / 2 - e)]
      ring
  · have hb : max ((ω i + ω (i + 1)) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    rw [hb]
    rcases le_or_gt 0 (T e al aux_sym_4184 ω i + ω i + ω (i + 1) - 2 * e) with ht | ht
    · have hT : T e al aux_sym_4184 ω (i + 1) = T e al aux_sym_4184 ω i + ω i + ω (i + 1) - 2 * e := by
        rw [hsucc, min_eq_right (by linarith : T e al aux_sym_4184 ω i + ω i + ω (i + 1) - 2 * e ≤ T e al aux_sym_4184 ω i),
          max_eq_right ht]
      rw [hT]
      refine (max_eq_left ?_).trans ?_
      · linarith
      · ring
    · have hT : T e al aux_sym_4184 ω (i + 1) = 0 := by
        rw [hsucc, min_eq_right (by linarith : T e al aux_sym_4184 ω i + ω i + ω (i + 1) - 2 * e ≤ T e al aux_sym_4184 ω i),
          max_eq_left ht.le]
      rw [hT, aux_eq_zero_lem_1160 h hT]
      refine (max_eq_right ?_).trans ?_
      · linarith
      · ring

theorem aux_lem_25894 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : aux_sym_3582 e al aux_sym_4184 ω n (i + 1) = aux_sym_9477 e al aux_sym_4184 ω n i := by
  unfold aux_sym_3582 aux_sym_9477 p aux_sym_358 aux_sym_768 aux_sym_4699 AuxNs5789.auxDef_4841 AuxNs5789.auxDef_2225 AuxNs5789.aux_sym_8356
  rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, aux_lem_23822 h i]
  ring

theorem aux_le_lem_4466 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : 1 / 2 ≤ aux_sym_181 e al aux_sym_4184 ω n i := by
  rw [aux_sym_5814 h i]
  have := aux_le_lem_10462 h (i + 1)
  have := aux_le_lem_9137 h (i + 1)
  have := aux_le_lem_2743 h i
  have := h.fld_2652 i
  have := h.fld_2652 (i + 1)
  linarith

theorem aux_le_lem_2985 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : aux_sym_181 e al aux_sym_4184 ω n (i + 1) ≤ aux_sym_181 e al aux_sym_4184 ω n i := by
  rw [aux_sym_5814 h i, aux_sym_5814 h (i + 1), aux_lem_23822 h (i + 1)]
  have := (aux_le_lem_2314 h (i + 1)).1
  have := aux_le_lem_9137 h i
  have := aux_le_lem_9137 h (i + 1 + 1)
  have := h.aux_sym_524 (show i ≤ i + 1 + 1 by omega)
  linarith

theorem aux_le_lem_8169 (h : AuxNs327 e al aux_sym_4184 ω n i₀) : aux_sym_181 e al aux_sym_4184 ω n 0 ≤ a' e al aux_sym_4184 ω n 0 := by
  have := (aux_le_lem_2314 h 0).1
  have := aux_le_lem_9137 h (0 + 1)
  have := aux_sym_10381 h 0
  have := le_max_right (aux_sym_9676 al aux_sym_4184) 0
  have := h.aux_sym_524 (Nat.zero_le (0 + 1))
  unfold aux_sym_181 a' c' p aux_sym_358
  rw [aux_lem_23822 h 0]
  linarith

end AuxNs6219

end aux_sym_9833.AuxNs4213
