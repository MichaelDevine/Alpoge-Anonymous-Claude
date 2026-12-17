module
public import Proofs.Measure.MeasureZmodFilter17
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

variable {g : aux_sym_6503} {i₀ kl aux_sym_2565 m : ℕ}

private theorem aux_eq_lem_7828 {g : aux_sym_6503} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.aux_sym_2084 i) (h' : μ ∈ g.aux_sym_2084 i') :
    i = i' := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.aux_sym_2084 a → μ ∈ g.aux_sym_2084 b → False := by
    intro a b hab ha hb
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at ha hb
    have hab' : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.fld_2681.le
    have h1 := Real.exp_le_exp.mpr hab'
    have h2 := mul_le_mul_of_nonneg_left h1 g.fld_2271.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i i' with hlt | heq | hgt
  exacts [(key hlt h h').elim, heq, (key hgt h' h).elim]

private theorem sum_eq_of_nnreal_finset_lem_9 {s : Finset ℕ} {h : ℕ → ℝ≥0} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.aux_sym_2084 i')
    (hz : ∀ i, μ ∉ g.aux_sym_2084 i → h i = 0) : ∑ i ∈ s, h i = if i' ∈ s then h i' else 0 := by
  split_ifs with hs
  · exact Finset.sum_eq_single_of_mem i' hs fun i _ hi => hz i fun hm => hi (aux_eq_lem_7828 hm hμ)
  · exact Finset.sum_eq_zero fun i hi => hz i fun hm => hs ((aux_eq_lem_7828 hm hμ) ▸ hi)

private theorem finset_le_lem_7 {k row j : ℕ} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.aux_sym_2084 i') :
    nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ =
      if i' ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565) ∧ ((i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)) then 1
      else 0 := by
  unfold nnrealFinsetIndicatorDef_4
  rw [sum_eq_of_nnreal_finset_lem_9 hμ (fun i hi => by split_ifs <;> simp [hi])]
  by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565)
  · by_cases h2 : (i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Set.indicator_of_mem hμ]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

private theorem aux_eq_zero_lem_1837 {k row j : ℕ} {μ : ℝ} (hμ : ∀ i, μ ∉ g.aux_sym_2084 i) :
    nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ = 0 := by
  unfold nnrealFinsetIndicatorDef_4
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hμ i]

private theorem aux_sym_3467 (k row j : ℕ) (μ : ℝ) :
    nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ = 0 ∨ nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ = 1 := by
  by_cases hμ : ∃ i', μ ∈ g.aux_sym_2084 i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [finset_le_lem_7 hi']
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · push_neg at hμ
    exact Or.inl (aux_eq_zero_lem_1837 hμ)

private theorem aux_le_lem_2269 (k row j : ℕ) (μ : ℝ) : nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ ≤ 1 := by
  rcases aux_sym_3467 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) k row j μ with h | h <;> rw [h]
  exact zero_le_one

private theorem aux_le_lem_4857 {k k' row j j' : ℕ} (hk : k ≤ k') (hj : j' ≤ j) (μ : ℝ) :
    nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ ≤ nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k' row j' μ := by
  by_cases hμ : ∃ i', μ ∈ g.aux_sym_2084 i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [finset_le_lem_7 hi', finset_le_lem_7 hi']
    split_ifs with h1 h2
    exacts [le_rfl, (h2 ⟨h1.1, by omega⟩).elim, zero_le, le_rfl]
  · push_neg at hμ
    rw [aux_eq_zero_lem_1837 hμ]
    exact zero_le

private theorem aux_eq_lem_6040 {k row j i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) (hμ' : μ' ∈ g.aux_sym_2084 i) :
    nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ = nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ' := by
  rw [finset_le_lem_7 hμ, finset_le_lem_7 hμ']

private theorem measurable_lem_133 (k row j : ℕ) : Measurable (nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j) := by
  unfold nnrealFinsetIndicatorDef_4
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k)
  · simp only [if_pos hc]
    exact measurable_one.indicator measurableSet_Ioc
  · simp only [if_neg hc]
    exact measurable_const

private theorem aux_lt_lem_273 (m k : ℕ) : nnrealDef_127 m k < 1 := by
  unfold nnrealDef_127
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    rw [div_lt_one (by positivity)]
    have : m - k < 5 * m := by omega
    exact_mod_cast this

private theorem aux_eq_lem_8364 (m k : ℕ) : nnrealDef_127 m k + (1 - nnrealDef_127 m k) = 1 :=
  add_tsub_cancel_of_le (aux_lt_lem_273 m k).le

private theorem aux_le_lem_6232 {m k k' : ℕ} (hk : k ≤ k') : nnrealDef_127 m k' ≤ nnrealDef_127 m k := by
  unfold nnrealDef_127
  gcongr

private theorem aux_le_lem_941 (d row j : ℕ) (μ : ℝ) : nnrealDef_218 g i₀ kl aux_sym_2565 m (d + 1) row j μ =
    if row ≤ m - (d + 1) ∧ nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1 then
      nnrealDef_127 m (m - (d + 1)) + (1 - nnrealDef_127 m (m - (d + 1))) * nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 (m - (d + 1)) row j μ
    else nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ := rfl

private theorem aux_le_lem_7021 (d row j : ℕ) (μ : ℝ) :
    nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≤ nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [aux_le_lem_941]
    split_ifs with h
    · calc _ ≤ nnrealDef_127 m (m - (d + 1)) + (1 - nnrealDef_127 m (m - (d + 1))) * 1 := by
            gcongr; exact aux_le_lem_2269 _ _ _ _
        _ = 1 := by rw [mul_one]; exact aux_eq_lem_8364 _ _
        _ = nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ := h.2.symm
        _ ≤ _ := ih
    · exact ih

private theorem aux_le_lem_9192 (d row j : ℕ) (μ : ℝ) : nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≤ 1 :=
  (aux_le_lem_7021 d row j μ).trans (aux_le_lem_2269 _ _ _ _)

private theorem aux_sym_7813 (d row j : ℕ) (μ : ℝ) :
    nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1 ∨ nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≤ nnrealDef_127 m (m - d) := by
  induction d with
  | zero =>
    show nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ = 1 ∨ nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ ≤ nnrealDef_127 m (m - 0)
    rcases aux_sym_3467 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) m row j μ with h | h
    · right; rw [h]; exact zero_le
    · left; exact h
  | succ d ih =>
    rw [aux_le_lem_941]
    split_ifs with h
    · rcases aux_sym_3467 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) (m - (d + 1)) row j μ with hs | hs
      · right; rw [hs, mul_zero, add_zero]
      · left; rw [hs, mul_one]; exact aux_eq_lem_8364 _ _
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h'.trans (aux_le_lem_6232 (by omega)))

private theorem aux_eq_lem_12302 (d row j : ℕ) (μ : ℝ) {k' : ℕ} (hk' : k' ≤ m - d)
    (h : nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k' row j μ = 1) : nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1 := by
  induction d with
  | zero =>
    show nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ = 1
    exact le_antisymm (aux_le_lem_2269 _ _ _ _) (h ▸ aux_le_lem_4857 (by omega) le_rfl μ)
  | succ d ih =>
    have ht := ih (by omega)
    rw [aux_le_lem_941]
    split_ifs with hc
    · have hs : nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 (m - (d + 1)) row j μ = 1 :=
        le_antisymm (aux_le_lem_2269 _ _ _ _) (h ▸ aux_le_lem_4857 hk' le_rfl μ)
      rw [hs, mul_one]; exact aux_eq_lem_8364 _ _
    · exact ht

private theorem aux_le_lem_4775 (d row j : ℕ) (μ : ℝ) :
    nnrealDef_218 g i₀ kl aux_sym_2565 m d row (j + 1) μ ≤ nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ := by
  induction d with
  | zero => exact aux_le_lem_4857 le_rfl (Nat.le_succ j) μ
  | succ d ih =>
    rw [aux_le_lem_941, aux_le_lem_941]
    by_cases hr : row ≤ m - (d + 1)
    · by_cases h1 : nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1
      · by_cases h2 : nnrealDef_218 g i₀ kl aux_sym_2565 m d row (j + 1) μ = 1
        · rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h1⟩]
          gcongr
          exact aux_le_lem_4857 le_rfl (Nat.le_succ j) μ
        · rw [if_neg (fun h => h2 h.2), if_pos ⟨hr, h1⟩]
          rcases aux_sym_7813 d row (j + 1) μ with h | h
          · exact (h2 h).elim
          · exact h.trans ((aux_le_lem_6232 (by omega)).trans le_self_add)
      · have h2 : ¬ nnrealDef_218 g i₀ kl aux_sym_2565 m d row (j + 1) μ = 1 := fun h2 =>
          h1 (le_antisymm (aux_le_lem_9192 _ _ _ _) (calc (1 : ℝ≥0) = _ := h2.symm
            _ ≤ _ := ih))
        rw [if_neg (fun h => h2 h.2), if_neg (fun h => h1 h.2)]
        exact ih
    · rw [if_neg (fun h => hr h.1), if_neg (fun h => hr h.1)]
      exact ih

private theorem measurable_lem_127 (d row j : ℕ) : Measurable (nnrealDef_218 g i₀ kl aux_sym_2565 m d row j) := by
  induction d with
  | zero => exact measurable_lem_133 _ _ _
  | succ d ih =>
    have hs : MeasurableSet {μ | row ≤ m - (d + 1) ∧ nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1} := by
      by_cases hr : row ≤ m - (d + 1)
      · simp only [hr, true_and]
        exact ih (measurableSet_singleton 1)
      · simp only [hr, false_and, Set.ofPred_false]
        exact MeasurableSet.empty
    have he : nnrealDef_218 g i₀ kl aux_sym_2565 m (d + 1) row j = fun μ =>
        if row ≤ m - (d + 1) ∧ nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1 then
          nnrealDef_127 m (m - (d + 1)) + (1 - nnrealDef_127 m (m - (d + 1))) * nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 (m - (d + 1)) row j μ
        else nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ := funext fun μ => aux_le_lem_941 d row j μ
    rw [he]
    exact Measurable.ite hs (measurable_const.add (measurable_const.mul (measurable_lem_133 _ _ _))) ih

private theorem aux_eq_lem_12333 (d row j : ℕ) {i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.aux_sym_2084 i)
    (hμ' : μ' ∈ g.aux_sym_2084 i) : nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ' := by
  induction d with
  | zero => exact aux_eq_lem_6040 hμ hμ'
  | succ d ih => rw [aux_le_lem_941, aux_le_lem_941, ih, aux_eq_lem_6040 hμ hμ']

private theorem lt_of_finset_lem_6 {k row j i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i')
    (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565)) (hh : i₀ ≤ i') :
    nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ = if row + j < k then 1 else 0 := by
  rw [finset_le_lem_7 hμ]
  by_cases h : row + j < k
  · rw [if_pos ⟨hb, Or.inl ⟨hh, h⟩⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ <;> omega

private theorem le_of_finset_lem_122 {i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i') (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565))
    (hh : i₀ ≤ i') (d row j : ℕ) :
    nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ =
      if m ≤ row + j then 0 else if m - d ≤ row + j then nnrealDef_127 m (row + j) else 1 := by
  induction d with
  | zero =>
    show nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ = _
    rw [lt_of_finset_lem_6 hμ hb hh]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [aux_le_lem_941, ih]
    by_cases h0 : m ≤ row + j
    · simp [h0]
    · by_cases h1 : m - d ≤ row + j
      · have hl : nnrealDef_127 m (row + j) ≠ 1 := (aux_lt_lem_273 _ _).ne
        have h_step_48525 : m - (d + 1) ≤ row + j := by omega
        simp only [h0, h1, h_step_48525, if_false, if_true, hl, and_false]
      · have h_step_48525 : ¬ m - (d + 1) ≤ row + j ∨ m - (d + 1) = row + j := by omega
        have hr : row ≤ m - (d + 1) := by omega
        simp only [h0, h1, if_false, hr, true_and, if_true]
        rw [lt_of_finset_lem_6 hμ hb hh]
        by_cases h2 : row + j < m - (d + 1)
        · rw [if_pos h2, mul_one, aux_eq_lem_8364, if_neg (by omega)]
        · have he : m - (d + 1) = row + j := by omega
          rw [if_neg h2, mul_zero, add_zero, if_pos (by omega), he]

theorem aux_eq_zero_lem_104 (hK : i₀ + aux_sym_2565 ≤ g.K) {n k row : ℕ} (hk : k ≤ n) :
    aux_sym_9833.AuxNs5949 n (nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row) ∧ g.AuxNs4445 (nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row) ∧
      ∀ j μ, nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ = 0 ∨ nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ = 1 := by
  refine ⟨⟨fun j => measurable_lem_133 k row j, ⟨1, fun j μ => aux_le_lem_2269 k row j μ⟩,
    fun j μ => aux_le_lem_4857 le_rfl (Nat.le_succ j) μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => aux_eq_lem_6040 hμ hμ', fun j μ hμ => ?_⟩, fun j μ => aux_sym_3467 k row j μ⟩
  · by_cases hμ : ∃ i', μ ∈ g.aux_sym_2084 i'
    · obtain ⟨i', hi'⟩ := hμ
      rw [finset_le_lem_7 hi', if_neg]
      · rfl
      · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> omega
    · push_neg at hμ
      exact aux_eq_zero_lem_1837 hμ
  · unfold nnrealFinsetIndicatorDef_4
    refine Finset.sum_eq_zero fun i hi => ?_
    have h_step_47289 : i < g.K := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    split_ifs <;> simp [hμ i h_step_47289]

theorem aux_le_lem_164 (hK : i₀ + aux_sym_2565 ≤ g.K) {n : ℕ} (hmn : m ≤ n) (d row : ℕ) :
    aux_sym_9833.AuxNs5949 n (nnrealDef_218 g i₀ kl aux_sym_2565 m d row) ∧ g.AuxNs4445 (nnrealDef_218 g i₀ kl aux_sym_2565 m d row) ∧
      ∀ j μ, nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≤ nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ := by
  have hs := aux_eq_zero_lem_104 (kl := kl) (row := row) hK hmn
  refine ⟨⟨fun j => measurable_lem_127 d row j, ⟨1, fun j μ => aux_le_lem_9192 d row j μ⟩,
    fun j μ => aux_le_lem_4775 d row j μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => aux_eq_lem_12333 d row j hμ hμ', fun j μ hμ => ?_⟩,
    fun j μ => aux_le_lem_7021 d row j μ⟩
  · exact le_antisymm ((aux_le_lem_7021 d row j μ).trans (le_of_eq (congrFun (hs.1.2.2.2 j hj) μ)))
      (zero_le)
  · exact le_antisymm ((aux_le_lem_7021 d row j μ).trans (le_of_eq (hs.2.1.2 j μ hμ))) (zero_le)

theorem aux_ne_zero_lem_746 {k d row : ℕ} (aux_sym_5302 : k + (d + 1) = m) (aux_sym_10077 : row ≤ k) :
    nnrealDef_218 g i₀ kl aux_sym_2565 m d row = nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row + (1 - nnrealDef_127 m k) • aux_decl_930 (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row ∧
    nnrealDef_218 g i₀ kl aux_sym_2565 m (d + 1) row =
      nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row + (1 - nnrealDef_127 m k) • nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row ∧
    (∀ j μ, nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ ≤ aux_decl_930 (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row j μ) ∧
    (∀ j μ, nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row j μ ≤ nnrealDef_127 m k) ∧
    (∀ j μ, aux_decl_930 (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row j μ ≠ 0 → nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row j μ = nnrealDef_127 m k) := by
  have hk : m - (d + 1) = k := by omega
  have hS : ∀ j μ, nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 k row j μ = 1 → nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1 :=
    fun j μ h => aux_eq_lem_12302 d row j μ (by omega) h
  have aux_sym_5952 : ∀ j μ, nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≠ 1 → nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≤ nnrealDef_127 m k :=
    fun j μ h => ((aux_sym_7813 d row j μ).resolve_left h).trans (aux_le_lem_6232 (by omega))
  refine ⟨funext fun j => funext fun μ => ?_, funext fun j => funext fun μ => ?_, fun j μ => ?_,
    fun j μ => ?_, fun j μ h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nnrealDef_132, aux_decl_930]
    by_cases ht : nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1
    · rw [if_pos ht, if_pos ht, mul_one, aux_eq_lem_8364]
      exact ht
    · rw [if_neg ht, if_neg ht, mul_zero, add_zero]
  · rw [aux_le_lem_941, hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nnrealDef_132]
    by_cases ht : nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1
    · rw [if_pos ⟨aux_sym_10077, ht⟩, if_pos ht]
    · rw [if_neg (fun h => ht h.2), if_neg ht]
      rcases aux_sym_3467 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) k row j μ with hs | hs
      exacts [by rw [hs, mul_zero, add_zero], (ht (hS j μ hs)).elim]
  · unfold aux_decl_930
    rcases aux_sym_3467 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) k row j μ with hs | hs
    · rw [hs]; exact zero_le
    · rw [hs, if_pos (hS j μ hs)]
  · unfold nnrealDef_132
    split_ifs with ht
    exacts [le_rfl, aux_sym_5952 j μ ht]
  · unfold aux_decl_930 at h
    unfold nnrealDef_132
    split_ifs at h with ht
    · rw [if_pos ht]
    · exact absurd rfl h

theorem aux_eq_lem_10157 {k d row : ℕ} (aux_sym_5302 : k + (d + 1) = m) (aux_sym_10077 : k < row) :
    nnrealDef_218 g i₀ kl aux_sym_2565 m (d + 1) row = nnrealDef_218 g i₀ kl aux_sym_2565 m d row := by
  funext j μ
  rw [aux_le_lem_941, if_neg (fun h => absurd h.1 (by omega))]

theorem aux_le_lem_2750 {κ : ℕ} (α : AuxStruct196 κ m) (j : ℕ) (μ : ℝ) :
    nnrealDef_218 g i₀ kl aux_sym_2565 m m α.2 j μ ≤ nnrealFinsetIndicatorDef_8 g i₀ kl aux_sym_2565 α j μ := by
  by_cases hμ : ∃ i', μ ∈ g.aux_sym_2084 i'
  · obtain ⟨i', hi'⟩ := hμ
    unfold nnrealFinsetIndicatorDef_8
    rw [sum_eq_of_nnreal_finset_lem_9 hi' (fun i hi => by simp [hi])]
    by_cases hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565)
    · rw [if_pos hb, Set.indicator_of_mem hi', Pi.one_apply, mul_one]
      by_cases hh : i₀ ≤ i'
      · rw [if_pos hh, le_of_finset_lem_122 hi' hb hh]
        split_ifs with h1 h2
        · exact zero_le
        · unfold nnrealDef_127
          rw [Nat.sub_sub]
        · omega
      · rw [if_neg hh]
        refine (aux_le_lem_7021 _ _ _ _).trans ?_
        rw [finset_le_lem_7 hi']
        by_cases hj : j < m
        · rw [if_pos hj]
          split_ifs <;> simp
        · rw [if_neg hj, if_neg]
          rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> omega
    · rw [if_neg hb]
      refine (aux_le_lem_7021 _ _ _ _).trans (le_of_eq ?_)
      rw [finset_le_lem_7 hi', if_neg (fun h => hb h.1)]
  · push_neg at hμ
    exact (aux_le_lem_7021 _ _ _ _).trans (le_of_eq (aux_eq_zero_lem_1837 hμ)) |>.trans (zero_le)

end aux_sym_10207.AuxNs77.AuxNs909
