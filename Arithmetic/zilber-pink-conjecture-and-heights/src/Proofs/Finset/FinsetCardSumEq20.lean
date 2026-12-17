module
public import Proofs.Finset.FinsetSum37

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs4213

open scoped BigOperators

variable {e al aux_sym_4184 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem aux_eq_lem_11256 (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; ring
  · rw [max_eq_left hu]; ring

theorem aux_le_lem_8885 (a b : ℝ) : max a 0 - max b 0 ≤ max (a - b) 0 := by
  have h1 : a ≤ max (a - b) 0 + max b 0 := by linarith [le_max_left (a - b) 0, le_max_left b 0]
  have h2 : (0 : ℝ) ≤ max (a - b) 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith [max_le h1 h2]

theorem aux_le_lem_5330 (h : AuxNs327 e al aux_sym_4184 ω n i₀) : i₀ + 3 ≤ n := by
  have he := h.aux_sym_1729
  have hp : (0 : ℝ) < 1 / (2 * e) := by positivity
  have : (i₀ : ℝ) + 3 ≤ n := by linarith [h.fld_2754]
  exact_mod_cast this

theorem aux_lem_70 : T e al aux_sym_4184 ω 0 = min (auxDef_12267 al aux_sym_4184) (ω 0 + 1 - aux_sym_5344 e) := rfl

theorem aux_lem_1602 (i : ℕ) : T e al aux_sym_4184 ω (i + 1) =
    max 0 (min (min (T e al aux_sym_4184 ω i) (ω (i + 1) + 1 - aux_sym_5344 e)) (T e al aux_sym_4184 ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem aux_le_lem_9224 : auxDef_12267 al aux_sym_4184 ≤ 1 / 2 := min_le_left _ _

theorem aux_le_lem_9137 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : 0 ≤ T e al aux_sym_4184 ω i := by
  cases i with
  | zero =>
    rw [aux_lem_70]
    refine le_min ?_ ?_
    · unfold auxDef_12267; exact le_min (by norm_num) (by linarith [h.aux_sym_7446, h.fld_2558])
    · unfold aux_sym_5344; linarith [h.fld_2652 0, h.aux_sym_2272]
  | succ i => rw [aux_lem_1602]; exact le_max_left _ _

theorem aux_le_lem_2743 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : T e al aux_sym_4184 ω (i + 1) ≤ T e al aux_sym_4184 ω i := by
  rw [aux_lem_1602]; exact max_le (aux_le_lem_9137 h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem aux_le_lem_7257 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : T e al aux_sym_4184 ω i ≤ auxDef_12267 al aux_sym_4184 := by
  induction i with
  | zero => rw [aux_lem_70]; exact min_le_left _ _
  | succ i ih => exact (aux_le_lem_2743 h i).trans ih

theorem aux_le_lem_5148 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (k : ℕ) :
    T e al aux_sym_4184 ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (aux_le_lem_7257 h _).trans (aux_le_lem_9224.trans (le_max_right _ _))
  | succ k ih =>
    have aux_sym_10234 : ω (i₀ + k + 1) = 0 := h.aux_sym_954 _ (by omega)
    have h_step_18726 : ω (i₀ + k) = 0 := h.aux_sym_954 _ (by omega)
    have h1 : T e al aux_sym_4184 ω (i₀ + k + 1) ≤ max 0 (T e al aux_sym_4184 ω (i₀ + k) - 2 * e) := by
      rw [aux_lem_1602, aux_sym_10234, h_step_18726]
      exact max_le_max le_rfl ((min_le_right _ _).trans (by linarith))
    show T e al aux_sym_4184 ω (i₀ + k + 1) ≤ _
    push_cast
    refine h1.trans (max_le (le_max_left _ _) ?_)
    rcases le_total (1 / 2 - 2 * e * k) 0 with hk | hk
    · rw [max_eq_left hk] at ih
      linarith [h.aux_sym_1729, le_max_left (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]
    · rw [max_eq_right hk] at ih
      linarith [le_max_right (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]

theorem aux_eq_zero_lem_1067 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) (hi : n - 1 ≤ i) : T e al aux_sym_4184 ω i = 0 := by
  have he := h.aux_sym_1729
  have hn3 := aux_le_lem_5330 h
  obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
  have hk : (n : ℝ) ≤ i₀ + k + 1 := by exact_mod_cast (show n ≤ i₀ + k + 1 by omega)
  have hk' : 1 / (2 * e) + 2 ≤ (k : ℝ) := by linarith [h.fld_2754]
  have h2 : 2 * e * (1 / (2 * e) + 2) ≤ 2 * e * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have h1 : 2 * e * (1 / (2 * e) + 2) = 1 + 4 * e := by
    rw [mul_add, mul_one_div_cancel (by linarith : (2 : ℝ) * e ≠ 0)]; ring
  have hT := aux_le_lem_5148 h k
  rw [max_eq_left (by linarith)] at hT
  exact le_antisymm hT (aux_le_lem_9137 h _)

theorem aux_le_lem_2907 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : 0 ≤ aux_sym_10288 e al aux_sym_4184 ω i := by
  unfold aux_sym_10288
  split_ifs
  · exact aux_le_lem_9137 h i
  · exact le_min (aux_le_lem_9137 h i) h.fld_2558.le

theorem aux_le_lem_1350 (i : ℕ) : aux_sym_10288 e al aux_sym_4184 ω i ≤ T e al aux_sym_4184 ω i := by
  unfold aux_sym_10288
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem aux_eq_lem_13506 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    q e al aux_sym_4184 ω n i = aux_sym_10288 e al aux_sym_4184 ω i + T e al aux_sym_4184 ω (i + 1) + q e al aux_sym_4184 ω n (i + 1) := by
  unfold q
  by_cases hi : i + 1 < n
  · have hs : Finset.Ioo i n = insert (i + 1) (Finset.Ioo (i + 1) n) := by
      ext l; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]; ring
  · have h1 : Finset.Ioo i n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (i + 1) n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have hT : T e al aux_sym_4184 ω (i + 1) = 0 := aux_eq_zero_lem_1067 h _ (by omega)
    have aux_sym_6640 : aux_sym_10288 e al aux_sym_4184 ω (i + 1) ≤ T e al aux_sym_4184 ω (i + 1) := aux_le_lem_1350 _
    have hk : aux_sym_10288 e al aux_sym_4184 ω (i + 1) = 0 := le_antisymm (by linarith) (aux_le_lem_2907 h _)
    rw [h1, h2, Finset.sum_empty, hT, hk]; ring

theorem aux_le_lem_4719 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    ω (i + 1) ≤ AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i ∧ ω i ≤ AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i ∧
      AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i - ω i ≤ max (aux_sym_9676 al aux_sym_4184) 0 := by
  unfold AuxNs5789.aux_sym_8356
  split_ifs with hi
  · subst hi
    have aux_sym_3145 := h.aux_sym_524 (Nat.zero_le (0 + 1))
    have hm := le_max_right (aux_sym_9676 al aux_sym_4184) 0
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨h.aux_sym_524 (by omega), h.aux_sym_524 (by omega), ?_⟩
    have hs := h.fld_1655 (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith

theorem aux_eq_lem_10111 (i : ℕ) : aux_sym_768 e al aux_sym_4184 ω (i + 1) = aux_sym_4699 e ω i := by
  simp [aux_sym_768, aux_sym_4699, AuxNs5789.auxDef_4841, AuxNs5789.auxDef_2225, AuxNs5789.aux_sym_8356]

theorem aux_eq_zero_lem_2172 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (hg : aux_sym_9676 al aux_sym_4184 < 0) (i : ℕ) : ω i = 0 := by
  have aux_sym_5024 : ∀ j, ω j ≤ ω (j + 1) := fun j => by
    have := h.fld_1655 j
    rw [max_eq_right hg.le] at this
    linarith
  have hk : ∀ k, ω i ≤ ω (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (aux_sym_5024 (i + k))
  have h1 := hk i₀
  rw [h.aux_sym_954 (i + i₀) (by omega)] at h1
  linarith [h.fld_2652 i]

theorem aux_eq_zero_lem_1415 (h : AuxNs327 e al aux_sym_4184 ω n i₀) :
    Antitone (T e al aux_sym_4184 ω) ∧ ∀ i, n - 1 ≤ i → T e al aux_sym_4184 ω i = 0 :=
  ⟨antitone_nat_of_succ_le (aux_le_lem_2743 h), fun i hi => aux_eq_zero_lem_1067 h i hi⟩

theorem aux_le_lem_2934 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) : aux_sym_358 e al aux_sym_4184 ω i ≤ 1 - al := by
  have hT := aux_le_lem_7257 h i
  have hs : auxDef_12267 al aux_sym_4184 ≤ 1 - al + aux_sym_4184 := min_le_right _ _
  have aux_sym_8854 := h.aux_sym_7446
  unfold aux_sym_358 aux_sym_10288
  split_ifs with hc
  · linarith
  · rcases le_total (T e al aux_sym_4184 ω i) aux_sym_4184 with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; linarith

theorem aux_le_lem_2357 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    aux_sym_4699 e ω i ≤ aux_sym_768 e al aux_sym_4184 ω i ∧ aux_sym_768 e al aux_sym_4184 ω (i + 1) ≤ aux_sym_4699 e ω i := by
  refine ⟨?_, (aux_eq_lem_10111 i).le⟩
  have h1 := (aux_le_lem_4719 h i).1
  unfold aux_sym_768 aux_sym_4699 AuxNs5789.auxDef_4841 AuxNs5789.auxDef_2225
  exact max_le_max (by linarith) le_rfl

theorem aux_le_lem_413 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    aux_sym_768 e al aux_sym_4184 ω i - aux_sym_4699 e ω i ≤ max (aux_sym_9676 al aux_sym_4184) 0 ∧ max (aux_sym_9676 al aux_sym_4184) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold aux_sym_9676; linarith [h.aux_sym_7446, h.fld_2558]) zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := aux_le_lem_4719 h i
  have hs := h.fld_1655 i
  have hm := le_max_right (aux_sym_9676 al aux_sym_4184) 0
  unfold aux_sym_768 aux_sym_4699 AuxNs5789.auxDef_4841 AuxNs5789.auxDef_2225
  refine (aux_le_lem_8885 _ _).trans (max_le ?_ hm)
  linarith

theorem aux_le_lem_4025 (h : AuxNs327 e al aux_sym_4184 ω n i₀) (i : ℕ) :
    0 ≤ q e al aux_sym_4184 ω n i ∧ q e al aux_sym_4184 ω n i ≤ p e al aux_sym_4184 ω n i ∧ p e al aux_sym_4184 ω n i ≤ n ∧
      p e al aux_sym_4184 ω n (i + 1) ≤ q e al aux_sym_4184 ω n i := by
  have h_step_29808 : ∀ l, 0 ≤ aux_sym_10288 e al aux_sym_4184 ω l := aux_le_lem_2907 h
  have h_step_33949 : ∀ l, aux_sym_10288 e al aux_sym_4184 ω l ≤ T e al aux_sym_4184 ω l := fun l => aux_le_lem_1350 l
  have h_step_13495 : ∀ l, 0 ≤ aux_sym_358 e al aux_sym_4184 ω l := fun l => by unfold aux_sym_358; linarith [h_step_33949 l]
  have htT : ∀ l, aux_sym_358 e al aux_sym_4184 ω l ≤ T e al aux_sym_4184 ω l := fun l => by unfold aux_sym_358; linarith [h_step_29808 l]
  have hq : ∀ l, 0 ≤ q e al aux_sym_4184 ω n l := fun l =>
    add_nonneg (h_step_29808 l) (Finset.sum_nonneg fun m _ => add_nonneg (aux_le_lem_9137 h m) (h_step_29808 m))
  have h_step_6520 : ∀ l, T e al aux_sym_4184 ω l ≤ 1 / 2 := fun l => (aux_le_lem_7257 h l).trans aux_le_lem_9224
  refine ⟨hq i, ?_, ?_, ?_⟩
  · unfold p; linarith [h_step_13495 i]
  · have hsum : ∑ l ∈ Finset.Ioo i n, (T e al aux_sym_4184 ω l + aux_sym_10288 e al aux_sym_4184 ω l) ≤ ((Finset.Ioo i n).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l => T e al aux_sym_4184 ω l + aux_sym_10288 e al aux_sym_4184 ω l) 1
        (fun l _ => by linarith [h_step_6520 l, h_step_33949 l])
      simpa using this
    have hn3 := aux_le_lem_5330 h
    have hcard : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by
      have : (Finset.Ioo i n).card + 1 ≤ n := by rw [Nat.card_Ioo]; omega
      exact_mod_cast this
    have hp : p e al aux_sym_4184 ω n i = T e al aux_sym_4184 ω i + ∑ l ∈ Finset.Ioo i n, (T e al aux_sym_4184 ω l + aux_sym_10288 e al aux_sym_4184 ω l) := by
      unfold p q aux_sym_358; ring
    rw [hp]; linarith [h_step_6520 i]
  · show q e al aux_sym_4184 ω n (i + 1) + aux_sym_358 e al aux_sym_4184 ω (i + 1) ≤ q e al aux_sym_4184 ω n i
    rw [aux_eq_lem_13506 h i]; linarith [htT (i + 1), h_step_29808 i]

theorem finset_sum_mem_lem_83 (h : AuxNs327 e al aux_sym_4184 ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * aux_sym_5344 e) * aux_sym_4699 e ω i +
        (ω i + al - aux_sym_4184 - aux_sym_5344 e) * (aux_sym_768 e al aux_sym_4184 ω i - aux_sym_4699 e ω i)) =
      ∑ i ∈ Finset.range n, (aux_sym_768 e al aux_sym_4184 ω i ^ 2 + aux_sym_4699 e ω i ^ 2) := by
  have h_step_12338 : ∀ i, ((2 * ω i + 1 - 2 * aux_sym_5344 e) * aux_sym_4699 e ω i +
      (ω i + al - aux_sym_4184 - aux_sym_5344 e) * (aux_sym_768 e al aux_sym_4184 ω i - aux_sym_4699 e ω i)) - (aux_sym_768 e al aux_sym_4184 ω i ^ 2 + aux_sym_4699 e ω i ^ 2) =
      aux_sym_768 e al aux_sym_4184 ω (i + 1) * ((AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω (i + 1) - ω (i + 1)) / 2 - aux_sym_9676 al aux_sym_4184 / 2) -
      aux_sym_768 e al aux_sym_4184 ω i * ((AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i - ω i) / 2 - aux_sym_9676 al aux_sym_4184 / 2) := by
    intro i
    have hp : AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω (i + 1) = ω i := by simp [AuxNs5789.aux_sym_8356]
    have hx2 : aux_sym_768 e al aux_sym_4184 ω i ^ 2 = aux_sym_768 e al aux_sym_4184 ω i * ((AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i + ω i) / 2 - e) := aux_eq_lem_11256 _
    have hy2 : aux_sym_4699 e ω i ^ 2 = aux_sym_4699 e ω i * ((ω i + ω (i + 1)) / 2 - e) := aux_eq_lem_11256 _
    rw [hp, hx2, hy2, aux_eq_lem_10111]
    unfold aux_sym_5344 aux_sym_9676; ring
  have hF0 : aux_sym_768 e al aux_sym_4184 ω 0 * ((AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω 0 - ω 0) / 2 - aux_sym_9676 al aux_sym_4184 / 2) = 0 := by
    rcases le_or_gt 0 (aux_sym_9676 al aux_sym_4184) with hg | hg
    · have hp0 : AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω 0 = ω 0 + aux_sym_9676 al aux_sym_4184 := by simp [AuxNs5789.aux_sym_8356, max_eq_left hg]
      rw [hp0]; ring
    · have hb : aux_sym_768 e al aux_sym_4184 ω 0 = 0 := by
        have hz := aux_eq_zero_lem_2172 h hg
        unfold aux_sym_768 AuxNs5789.auxDef_4841 AuxNs5789.aux_sym_8356
        rw [hz 0, max_eq_right hg.le]
        simp only [↓reduceIte]
        exact max_eq_right (by linarith [h.aux_sym_1729])
      rw [hb, zero_mul]
  have hFn : aux_sym_768 e al aux_sym_4184 ω n * ((AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω n - ω n) / 2 - aux_sym_9676 al aux_sym_4184 / 2) = 0 := by
    have hn := aux_le_lem_5330 h
    have hb : aux_sym_768 e al aux_sym_4184 ω n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [aux_eq_lem_10111]
      unfold aux_sym_4699 AuxNs5789.auxDef_2225
      rw [h.aux_sym_954 m (by omega), h.aux_sym_954 (m + 1) (by omega)]
      exact max_eq_right (by linarith [h.aux_sym_1729])
    rw [hb, zero_mul]
  have key : ∑ i ∈ Finset.range n, (((2 * ω i + 1 - 2 * aux_sym_5344 e) * aux_sym_4699 e ω i +
      (ω i + al - aux_sym_4184 - aux_sym_5344 e) * (aux_sym_768 e al aux_sym_4184 ω i - aux_sym_4699 e ω i)) - (aux_sym_768 e al aux_sym_4184 ω i ^ 2 + aux_sym_4699 e ω i ^ 2)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => h_step_12338 i),
      Finset.sum_range_sub (fun i => aux_sym_768 e al aux_sym_4184 ω i * ((AuxNs5789.aux_sym_8356 (aux_sym_9676 al aux_sym_4184) ω i - ω i) / 2 - aux_sym_9676 al aux_sym_4184 / 2)) n]
    rw [hFn, hF0, sub_zero]
  rw [Finset.sum_sub_distrib] at key
  linarith

end aux_sym_9833.AuxNs4213
