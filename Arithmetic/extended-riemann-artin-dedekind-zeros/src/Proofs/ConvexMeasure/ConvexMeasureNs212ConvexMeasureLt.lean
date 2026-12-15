module
public import Proofs.ConvexMeasure.ConvexMeasureNs212SumLePred24
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 m : ℕ}

private theorem convex_measure_lt_lem_194 {g : CoreArithmeticNs2422} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.absDef_114 i) (h' : μ ∈ g.absDef_114 i') :
    i = i' := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.absDef_114 a → μ ∈ g.absDef_114 b → False := by
    intro a b hab ha hb
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at ha hb
    have hab' : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
    have h1 := Real.exp_le_exp.mpr hab'
    have h2 := mul_le_mul_of_nonneg_left h1 g.val_fld_5168.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i i' with hlt | heq | hgt
  exacts [(key hlt h h').elim, heq, (key hgt h' h).elim]

private theorem sum_mem_lem_1000 {s : Finset ℕ} {h : ℕ → ℝ≥0} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.absDef_114 i')
    (hz : ∀ i, μ ∉ g.absDef_114 i → h i = 0) : ∑ i ∈ s, h i = if i' ∈ s then h i' else 0 := by
  split_ifs with hs
  · exact Finset.sum_eq_single_of_mem i' hs fun i _ hi => hz i fun hm => hi (convex_measure_lt_lem_194 hm hμ)
  · exact Finset.sum_eq_zero fun i hi => hz i fun hm => hs ((convex_measure_lt_lem_194 hm hμ) ▸ hi)

private theorem convex_measure_le_lem_530 {k row j : ℕ} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.absDef_114 i') :
    IsSumLePred24 g i₀ kl val_fld_1420 k row j μ =
      if i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420) ∧ ((i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)) then 1
      else 0 := by
  unfold IsSumLePred24
  rw [sum_mem_lem_1000 hμ (fun i hi => by split_ifs <;> simp [hi])]
  by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420)
  · by_cases h2 : (i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Set.indicator_of_mem hμ]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

private theorem convex_measure_eq_zero_lem_970 {k row j : ℕ} {μ : ℝ} (hμ : ∀ i, μ ∉ g.absDef_114 i) :
    IsSumLePred24 g i₀ kl val_fld_1420 k row j μ = 0 := by
  unfold IsSumLePred24
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hμ i]

private theorem convex_measure_eq_zero_lem_342 (k row j : ℕ) (μ : ℝ) :
    IsSumLePred24 g i₀ kl val_fld_1420 k row j μ = 0 ∨ IsSumLePred24 g i₀ kl val_fld_1420 k row j μ = 1 := by
  by_cases hμ : ∃ i', μ ∈ g.absDef_114 i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [convex_measure_le_lem_530 hi']
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · push_neg at hμ
    exact Or.inl (convex_measure_eq_zero_lem_970 hμ)

private theorem convex_measure_le_lem_982 (k row j : ℕ) (μ : ℝ) : IsSumLePred24 g i₀ kl val_fld_1420 k row j μ ≤ 1 := by
  rcases convex_measure_eq_zero_lem_342 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) k row j μ with h | h <;> rw [h]
  exact zero_le_one

private theorem convex_measure_le_lem_1956 {k k' row j j' : ℕ} (hk : k ≤ k') (hj : j' ≤ j) (μ : ℝ) :
    IsSumLePred24 g i₀ kl val_fld_1420 k row j μ ≤ IsSumLePred24 g i₀ kl val_fld_1420 k' row j' μ := by
  by_cases hμ : ∃ i', μ ∈ g.absDef_114 i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [convex_measure_le_lem_530 hi', convex_measure_le_lem_530 hi']
    split_ifs with h1 h2
    exacts [le_rfl, (h2 ⟨h1.1, by omega⟩).elim, zero_le, le_rfl]
  · push_neg at hμ
    rw [convex_measure_eq_zero_lem_970 hμ]
    exact zero_le

private theorem convex_measure_eq_lem_2780 {k row j i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.absDef_114 i) (hμ' : μ' ∈ g.absDef_114 i) :
    IsSumLePred24 g i₀ kl val_fld_1420 k row j μ = IsSumLePred24 g i₀ kl val_fld_1420 k row j μ' := by
  rw [convex_measure_le_lem_530 hμ, convex_measure_le_lem_530 hμ']

private theorem measurable_le_lem_46 (k row j : ℕ) : Measurable (IsSumLePred24 g i₀ kl val_fld_1420 k row j) := by
  unfold IsSumLePred24
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k)
  · simp only [if_pos hc]
    exact measurable_one.indicator measurableSet_Ioc
  · simp only [if_neg hc]
    exact measurable_const

private theorem abs_lt_lem_120 (m k : ℕ) : convexMeasureDef_508 m k < 1 := by
  unfold convexMeasureDef_508
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    rw [div_lt_one (by positivity)]
    have : m - k < 5 * m := by omega
    exact_mod_cast this

private theorem convex_measure_le_lem_2170 (m k : ℕ) : convexMeasureDef_508 m k + (1 - convexMeasureDef_508 m k) = 1 :=
  add_tsub_cancel_of_le (abs_lt_lem_120 m k).le

private theorem convex_measure_le_lem_2488 {m k k' : ℕ} (hk : k ≤ k') : convexMeasureDef_508 m k' ≤ convexMeasureDef_508 m k := by
  unfold convexMeasureDef_508
  gcongr

private theorem convex_measure_le_lem_414 (d row j : ℕ) (μ : ℝ) : absDef_558 g i₀ kl val_fld_1420 m (d + 1) row j μ =
    if row ≤ m - (d + 1) ∧ absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1 then
      convexMeasureDef_508 m (m - (d + 1)) + (1 - convexMeasureDef_508 m (m - (d + 1))) * IsSumLePred24 g i₀ kl val_fld_1420 (m - (d + 1)) row j μ
    else absDef_558 g i₀ kl val_fld_1420 m d row j μ := rfl

private theorem convex_measure_le_lem_2842 (d row j : ℕ) (μ : ℝ) :
    absDef_558 g i₀ kl val_fld_1420 m d row j μ ≤ IsSumLePred24 g i₀ kl val_fld_1420 m row j μ := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [convex_measure_le_lem_414]
    split_ifs with h
    · calc _ ≤ convexMeasureDef_508 m (m - (d + 1)) + (1 - convexMeasureDef_508 m (m - (d + 1))) * 1 := by
            gcongr; exact convex_measure_le_lem_982 _ _ _ _
        _ = 1 := by rw [mul_one]; exact convex_measure_le_lem_2170 _ _
        _ = absDef_558 g i₀ kl val_fld_1420 m d row j μ := h.2.symm
        _ ≤ _ := ih
    · exact ih

private theorem convex_measure_le_lem_3780 (d row j : ℕ) (μ : ℝ) : absDef_558 g i₀ kl val_fld_1420 m d row j μ ≤ 1 :=
  (convex_measure_le_lem_2842 d row j μ).trans (convex_measure_le_lem_982 _ _ _ _)

private theorem convex_measure_le_lem_3068 (d row j : ℕ) (μ : ℝ) :
    absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1 ∨ absDef_558 g i₀ kl val_fld_1420 m d row j μ ≤ convexMeasureDef_508 m (m - d) := by
  induction d with
  | zero =>
    show IsSumLePred24 g i₀ kl val_fld_1420 m row j μ = 1 ∨ IsSumLePred24 g i₀ kl val_fld_1420 m row j μ ≤ convexMeasureDef_508 m (m - 0)
    rcases convex_measure_eq_zero_lem_342 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) m row j μ with h | h
    · right; rw [h]; exact zero_le
    · left; exact h
  | succ d ih =>
    rw [convex_measure_le_lem_414]
    split_ifs with h
    · rcases convex_measure_eq_zero_lem_342 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) (m - (d + 1)) row j μ with hs | hs
      · right; rw [hs, mul_zero, add_zero]
      · left; rw [hs, mul_one]; exact convex_measure_le_lem_2170 _ _
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h'.trans (convex_measure_le_lem_2488 (by omega)))

private theorem convex_measure_eq_lem_5604 (d row j : ℕ) (μ : ℝ) {k' : ℕ} (hk' : k' ≤ m - d)
    (h : IsSumLePred24 g i₀ kl val_fld_1420 k' row j μ = 1) : absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1 := by
  induction d with
  | zero =>
    show IsSumLePred24 g i₀ kl val_fld_1420 m row j μ = 1
    exact le_antisymm (convex_measure_le_lem_982 _ _ _ _) (h ▸ convex_measure_le_lem_1956 (by omega) le_rfl μ)
  | succ d ih =>
    have ht := ih (by omega)
    rw [convex_measure_le_lem_414]
    split_ifs with hc
    · have hs : IsSumLePred24 g i₀ kl val_fld_1420 (m - (d + 1)) row j μ = 1 :=
        le_antisymm (convex_measure_le_lem_982 _ _ _ _) (h ▸ convex_measure_le_lem_1956 hk' le_rfl μ)
      rw [hs, mul_one]; exact convex_measure_le_lem_2170 _ _
    · exact ht

private theorem convex_measure_le_lem_1944 (d row j : ℕ) (μ : ℝ) :
    absDef_558 g i₀ kl val_fld_1420 m d row (j + 1) μ ≤ absDef_558 g i₀ kl val_fld_1420 m d row j μ := by
  induction d with
  | zero => exact convex_measure_le_lem_1956 le_rfl (Nat.le_succ j) μ
  | succ d ih =>
    rw [convex_measure_le_lem_414, convex_measure_le_lem_414]
    by_cases hr : row ≤ m - (d + 1)
    · by_cases h1 : absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1
      · by_cases h2 : absDef_558 g i₀ kl val_fld_1420 m d row (j + 1) μ = 1
        · rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h1⟩]
          gcongr
          exact convex_measure_le_lem_1956 le_rfl (Nat.le_succ j) μ
        · rw [if_neg (fun h => h2 h.2), if_pos ⟨hr, h1⟩]
          rcases convex_measure_le_lem_3068 d row (j + 1) μ with h | h
          · exact (h2 h).elim
          · exact h.trans ((convex_measure_le_lem_2488 (by omega)).trans le_self_add)
      · have h2 : ¬ absDef_558 g i₀ kl val_fld_1420 m d row (j + 1) μ = 1 := fun h2 =>
          h1 (le_antisymm (convex_measure_le_lem_3780 _ _ _ _) (calc (1 : ℝ≥0) = _ := h2.symm
            _ ≤ _ := ih))
        rw [if_neg (fun h => h2 h.2), if_neg (fun h => h1 h.2)]
        exact ih
    · rw [if_neg (fun h => hr h.1), if_neg (fun h => hr h.1)]
      exact ih

private theorem measurable_abs_le_lem_30 (d row j : ℕ) : Measurable (absDef_558 g i₀ kl val_fld_1420 m d row j) := by
  induction d with
  | zero => exact measurable_le_lem_46 _ _ _
  | succ d ih =>
    have hs : MeasurableSet {μ | row ≤ m - (d + 1) ∧ absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1} := by
      by_cases hr : row ≤ m - (d + 1)
      · simp only [hr, true_and]
        exact ih (measurableSet_singleton 1)
      · simp only [hr, false_and, Set.ofPred_false]
        exact MeasurableSet.empty
    have he : absDef_558 g i₀ kl val_fld_1420 m (d + 1) row j = fun μ =>
        if row ≤ m - (d + 1) ∧ absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1 then
          convexMeasureDef_508 m (m - (d + 1)) + (1 - convexMeasureDef_508 m (m - (d + 1))) * IsSumLePred24 g i₀ kl val_fld_1420 (m - (d + 1)) row j μ
        else absDef_558 g i₀ kl val_fld_1420 m d row j μ := funext fun μ => convex_measure_le_lem_414 d row j μ
    rw [he]
    exact Measurable.ite hs (measurable_const.add (measurable_const.mul (measurable_le_lem_46 _ _ _))) ih

private theorem convex_measure_eq_lem_5622 (d row j : ℕ) {i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.absDef_114 i)
    (hμ' : μ' ∈ g.absDef_114 i) : absDef_558 g i₀ kl val_fld_1420 m d row j μ = absDef_558 g i₀ kl val_fld_1420 m d row j μ' := by
  induction d with
  | zero => exact convex_measure_eq_lem_2780 hμ hμ'
  | succ d ih => rw [convex_measure_le_lem_414, convex_measure_le_lem_414, ih, convex_measure_eq_lem_2780 hμ hμ']

private theorem convex_measure_lt_lem_102 {k row j i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 i')
    (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420)) (hh : i₀ ≤ i') :
    IsSumLePred24 g i₀ kl val_fld_1420 k row j μ = if row + j < k then 1 else 0 := by
  rw [convex_measure_le_lem_530 hμ]
  by_cases h : row + j < k
  · rw [if_pos ⟨hb, Or.inl ⟨hh, h⟩⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ <;> omega

private theorem convex_measure_le_lem_3716 {i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.absDef_114 i') (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420))
    (hh : i₀ ≤ i') (d row j : ℕ) :
    absDef_558 g i₀ kl val_fld_1420 m d row j μ =
      if m ≤ row + j then 0 else if m - d ≤ row + j then convexMeasureDef_508 m (row + j) else 1 := by
  induction d with
  | zero =>
    show IsSumLePred24 g i₀ kl val_fld_1420 m row j μ = _
    rw [convex_measure_lt_lem_102 hμ hb hh]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [convex_measure_le_lem_414, ih]
    by_cases h0 : m ≤ row + j
    · simp [h0]
    · by_cases h1 : m - d ≤ row + j
      · have hl : convexMeasureDef_508 m (row + j) ≠ 1 := (abs_lt_lem_120 _ _).ne
        have h_eq_hyp_8490 : m - (d + 1) ≤ row + j := by omega
        simp only [h0, h1, h_eq_hyp_8490, if_false, if_true, hl, and_false]
      · have h_eq_hyp_8490 : ¬ m - (d + 1) ≤ row + j ∨ m - (d + 1) = row + j := by omega
        have hr : row ≤ m - (d + 1) := by omega
        simp only [h0, h1, if_false, hr, true_and, if_true]
        rw [convex_measure_lt_lem_102 hμ hb hh]
        by_cases h2 : row + j < m - (d + 1)
        · rw [if_pos h2, mul_one, convex_measure_le_lem_2170, if_neg (by omega)]
        · have he : m - (d + 1) = row + j := by omega
          rw [if_neg h2, mul_zero, add_zero, if_pos (by omega), he]

theorem convex_measure_eq_zero_lem_56 (hK : i₀ + val_fld_1420 ≤ g.K) {n k row : ℕ} (hk : k ≤ n) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (IsSumLePred24 g i₀ kl val_fld_1420 k row) ∧ g.CoreArithmeticNs2604 (IsSumLePred24 g i₀ kl val_fld_1420 k row) ∧
      ∀ j μ, IsSumLePred24 g i₀ kl val_fld_1420 k row j μ = 0 ∨ IsSumLePred24 g i₀ kl val_fld_1420 k row j μ = 1 := by
  refine ⟨⟨fun j => measurable_le_lem_46 k row j, ⟨1, fun j μ => convex_measure_le_lem_982 k row j μ⟩,
    fun j μ => convex_measure_le_lem_1956 le_rfl (Nat.le_succ j) μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => convex_measure_eq_lem_2780 hμ hμ', fun j μ hμ => ?_⟩, fun j μ => convex_measure_eq_zero_lem_342 k row j μ⟩
  · by_cases hμ : ∃ i', μ ∈ g.absDef_114 i'
    · obtain ⟨i', hi'⟩ := hμ
      rw [convex_measure_le_lem_530 hi', if_neg]
      · rfl
      · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> omega
    · push_neg at hμ
      exact convex_measure_eq_zero_lem_970 hμ
  · unfold IsSumLePred24
    refine Finset.sum_eq_zero fun i hi => ?_
    have h_step_hyp_53404 : i < g.K := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    split_ifs <;> simp [hμ i h_step_hyp_53404]

theorem convex_measure_le_lem_74 (hK : i₀ + val_fld_1420 ≤ g.K) {n : ℕ} (hmn : m ≤ n) (d row : ℕ) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (absDef_558 g i₀ kl val_fld_1420 m d row) ∧ g.CoreArithmeticNs2604 (absDef_558 g i₀ kl val_fld_1420 m d row) ∧
      ∀ j μ, absDef_558 g i₀ kl val_fld_1420 m d row j μ ≤ IsSumLePred24 g i₀ kl val_fld_1420 m row j μ := by
  have hs := convex_measure_eq_zero_lem_56 (kl := kl) (row := row) hK hmn
  refine ⟨⟨fun j => measurable_abs_le_lem_30 d row j, ⟨1, fun j μ => convex_measure_le_lem_3780 d row j μ⟩,
    fun j μ => convex_measure_le_lem_1944 d row j μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => convex_measure_eq_lem_5622 d row j hμ hμ', fun j μ hμ => ?_⟩,
    fun j μ => convex_measure_le_lem_2842 d row j μ⟩
  · exact le_antisymm ((convex_measure_le_lem_2842 d row j μ).trans (le_of_eq (congrFun (hs.1.2.2.2 j hj) μ)))
      (zero_le)
  · exact le_antisymm ((convex_measure_le_lem_2842 d row j μ).trans (le_of_eq (hs.2.1.2 j μ hμ))) (zero_le)

theorem convex_measure_le_lem_2666 {k d row : ℕ} (abs_exists_lem_270 : k + (d + 1) = m) (artin_galois_le_lem_3434 : row ≤ k) :
    absDef_558 g i₀ kl val_fld_1420 m d row = zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) row + (1 - convexMeasureDef_508 m k) • combinatorics_graph_le_lem_2652 (absDef_558 g i₀ kl val_fld_1420 m d) row ∧
    absDef_558 g i₀ kl val_fld_1420 m (d + 1) row =
      zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) row + (1 - convexMeasureDef_508 m k) • IsSumLePred24 g i₀ kl val_fld_1420 k row ∧
    (∀ j μ, IsSumLePred24 g i₀ kl val_fld_1420 k row j μ ≤ combinatorics_graph_le_lem_2652 (absDef_558 g i₀ kl val_fld_1420 m d) row j μ) ∧
    (∀ j μ, zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) row j μ ≤ convexMeasureDef_508 m k) ∧
    (∀ j μ, combinatorics_graph_le_lem_2652 (absDef_558 g i₀ kl val_fld_1420 m d) row j μ ≠ 0 → zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) row j μ = convexMeasureDef_508 m k) := by
  have hk : m - (d + 1) = k := by omega
  have hS : ∀ j μ, IsSumLePred24 g i₀ kl val_fld_1420 k row j μ = 1 → absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1 :=
    fun j μ h => convex_measure_eq_lem_5604 d row j μ (by omega) h
  have matrix_eq_zero_lem_168 : ∀ j μ, absDef_558 g i₀ kl val_fld_1420 m d row j μ ≠ 1 → absDef_558 g i₀ kl val_fld_1420 m d row j μ ≤ convexMeasureDef_508 m k :=
    fun j μ h => ((convex_measure_le_lem_3068 d row j μ).resolve_left h).trans (convex_measure_le_lem_2488 (by omega))
  refine ⟨funext fun j => funext fun μ => ?_, funext fun j => funext fun μ => ?_, fun j μ => ?_,
    fun j μ => ?_, fun j μ h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zmodDef_234, combinatorics_graph_le_lem_2652]
    by_cases ht : absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1
    · rw [if_pos ht, if_pos ht, mul_one, convex_measure_le_lem_2170]
      exact ht
    · rw [if_neg ht, if_neg ht, mul_zero, add_zero]
  · rw [convex_measure_le_lem_414, hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zmodDef_234]
    by_cases ht : absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1
    · rw [if_pos ⟨artin_galois_le_lem_3434, ht⟩, if_pos ht]
    · rw [if_neg (fun h => ht h.2), if_neg ht]
      rcases convex_measure_eq_zero_lem_342 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) k row j μ with hs | hs
      exacts [by rw [hs, mul_zero, add_zero], (ht (hS j μ hs)).elim]
  · unfold combinatorics_graph_le_lem_2652
    rcases convex_measure_eq_zero_lem_342 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) k row j μ with hs | hs
    · rw [hs]; exact zero_le
    · rw [hs, if_pos (hS j μ hs)]
  · unfold zmodDef_234
    split_ifs with ht
    exacts [le_rfl, matrix_eq_zero_lem_168 j μ ht]
  · unfold combinatorics_graph_le_lem_2652 at h
    unfold zmodDef_234
    split_ifs at h with ht
    · rw [if_pos ht]
    · exact absurd rfl h

theorem convex_measure_eq_lem_4554 {k d row : ℕ} (abs_exists_lem_270 : k + (d + 1) = m) (artin_galois_le_lem_3434 : k < row) :
    absDef_558 g i₀ kl val_fld_1420 m (d + 1) row = absDef_558 g i₀ kl val_fld_1420 m d row := by
  funext j μ
  rw [convex_measure_le_lem_414, if_neg (fun h => absurd h.1 (by omega))]

theorem convex_measure_le_lem_1136 {κ : ℕ} (α : MatrixLinearNs1586 κ m) (j : ℕ) (μ : ℝ) :
    absDef_558 g i₀ kl val_fld_1420 m m α.2 j μ ≤ IsSumLePred86 g i₀ kl val_fld_1420 α j μ := by
  by_cases hμ : ∃ i', μ ∈ g.absDef_114 i'
  · obtain ⟨i', hi'⟩ := hμ
    unfold IsSumLePred86
    rw [sum_mem_lem_1000 hi' (fun i hi => by simp [hi])]
    by_cases hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420)
    · rw [if_pos hb, Set.indicator_of_mem hi', Pi.one_apply, mul_one]
      by_cases hh : i₀ ≤ i'
      · rw [if_pos hh, convex_measure_le_lem_3716 hi' hb hh]
        split_ifs with h1 h2
        · exact zero_le
        · unfold convexMeasureDef_508
          rw [Nat.sub_sub]
        · omega
      · rw [if_neg hh]
        refine (convex_measure_le_lem_2842 _ _ _ _).trans ?_
        rw [convex_measure_le_lem_530 hi']
        by_cases hj : j < m
        · rw [if_pos hj]
          split_ifs <;> simp
        · rw [if_neg hj, if_neg]
          rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> omega
    · rw [if_neg hb]
      refine (convex_measure_le_lem_2842 _ _ _ _).trans (le_of_eq ?_)
      rw [convex_measure_le_lem_530 hi', if_neg (fun h => hb h.1)]
  · push_neg at hμ
    exact (convex_measure_le_lem_2842 _ _ _ _).trans (le_of_eq (convex_measure_eq_zero_lem_970 hμ)) |>.trans (zero_le)

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212
