module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasureExpLog19
public import Proofs.Measure.MeasureZmodPrimeNeZero6
public import Proofs.Measure.MeasureDistSqrtLe
public import Proofs.Measure.MeasureZmodCoprimeLe2
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Measure.MeasureZmodPrimeEq51
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.General.LogLt4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1335

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem aux_eq_lem_7828 {g : aux_sym_6503} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.aux_sym_2084 i) (h' : μ ∈ g.aux_sym_2084 i') : i = i' := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h h'
  have hβ := g.fld_2271
  have hη := g.fld_2681
  by_contra aux_sym_8036
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with hlt | hlt
  · have hle : ((i : ℝ) + 1) * g.η ≤ (i' : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h.2, h'.1]
  · have hle : ((i' : ℝ) + 1) * g.η ≤ (i : ℝ) * g.η := by
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h'.2, h.1]

private theorem finset_le_lem_5 {g : aux_sym_6503} {κ m : ℕ} {i₀ kl aux_sym_2565 : ℕ} (α : AuxStruct196 κ m) (j : ℕ) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.aux_sym_2084 i) :
    nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j μ = if i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565) ∧
      ((i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)) then 1 else 0 := by
  unfold nnrealFinsetIndicatorDef_5
  by_cases hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases hc : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)
      · rw [if_pos hc, if_pos ⟨hi, hc⟩, Set.indicator_of_mem hμ]; rfl
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro b _ hb
      split_ifs
      · exact Set.indicator_of_notMem (fun h => hb (aux_eq_lem_7828 h hμ)) _
      · rfl
  · rw [if_neg (fun h => hi h.1)]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    split_ifs
    · exact Set.indicator_of_notMem (fun h => hi (aux_eq_lem_7828 h hμ ▸ hb)) _
    · rfl

private theorem aux_le_lem_8767 {g : aux_sym_6503} {κ m : ℕ} {i₀ kl aux_sym_2565 : ℕ} (α : AuxStruct196 κ m) (j : ℕ) (μ : ℝ) :
    nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j μ ≤ 1 := by
  by_cases h : ∃ i, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi⟩ := h
    rw [finset_le_lem_5 α j hi]
    split_ifs <;> simp
  · push_neg at h
    unfold nnrealFinsetIndicatorDef_5
    rw [Finset.sum_eq_zero (fun b _ => by split_ifs <;> simp [Set.indicator_of_notMem (h b)])]
    exact zero_le_one

private theorem aux_lem_10102 {g : aux_sym_6503} {κ m : ℕ} {i₀ kl aux_sym_2565 : ℕ} (α : AuxStruct196 κ m) :
    AuxNs5949 m (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => aux_le_lem_8767 α j μ⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold nnrealFinsetIndicatorDef_5
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold nnrealFinsetIndicatorDef_5
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
    · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold nnrealFinsetIndicatorDef_5
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (by omega)]

private theorem aux_lem_24259 {g : aux_sym_6503} {κ m : ℕ} {i₀ kl aux_sym_2565 : ℕ} (hK : i₀ + aux_sym_2565 ≤ g.K) (α : AuxStruct196 κ m) :
    g.AuxNs4445 (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => by rw [finset_le_lem_5 α j hμ, finset_le_lem_5 α j hμ'], fun j μ h => ?_⟩
  unfold nnrealFinsetIndicatorDef_5
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have h_step_47289 : i < g.K := by
    have := (Finset.mem_Ico.1 hi).2
    omega
  split_ifs
  · exact Set.indicator_of_notMem (h i h_step_47289) _
  · rfl

private theorem finset_mem_lem_31 {g : aux_sym_6503} {κ m : ℕ} {i₀ kl aux_sym_2565 : ℕ} (aux_sym_8910 : kl ≤ i₀) (α : AuxStruct196 κ m) (j : ℕ) (μ : ℝ)
    (h : nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + aux_sym_2565)), μ ∈ g.aux_sym_2084 i := by
  unfold nnrealFinsetIndicatorDef_5 at h
  obtain ⟨i, hi, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i₀ - kl + (kl + aux_sym_2565) = i₀ + aux_sym_2565 := by omega
  refine ⟨i, heq ▸ hi, ?_⟩
  split_ifs at aux_sym_8036
  · by_contra hμ
    exact aux_sym_8036 (Set.indicator_of_notMem hμ _)
  · exact absurd rfl aux_sym_8036

private theorem exp_le_lem_9 : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h1 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < (5 / 4 : ℝ) ^ 5 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  by_contra hlt
  push_neg at hlt
  have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hlt.le 5
  linarith

theorem of_prime_nnreal_lem_4 {C c c₀ : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} (hE : aux_sym_6649 c sc g) {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl aux_sym_2565 : ℕ} (hS : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565) (hC : 10 ≤ C) (hc : c₀ + 2 ≤ c) {q₀ : ℕ}
    (hq₀ : q₀.Prime) (h_step_50341 : 4 / ε ≤ q₀) (h_step_50826 : (q₀ : ℝ) ≤ 10 / ε) (α : AuxStruct196 κ m) :
    aux_sym_10207.AuxNs4430.AuxNs1802 c₀ sc g q₀ (i₀ - kl) (kl + aux_sym_2565) m (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) N := by
  obtain ⟨hR, h_step_34892, -, -⟩ := hE
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hε := hS.ε_pos
  have h_step_35997 := hS.aux_sym_4997
  have hΘ := hS.aux_sym_1209
  have hcc : c₀ ≤ c := by omega
  have h_step_8675 : Θ ^ 2 ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Θ := by linarith
    exact (pow_le_pow_right₀ h1 (by omega : 2 ≤ c)).trans hS.fld_748
  have aux_sym_7601 : 10 * Θ ≤ sc.T := by nlinarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hR.2.2.2.1
  have h_step_26731 : (q₀ : ℝ) ≤ sc.T := by
    have : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.fld_1960 (by norm_num)
    linarith
  have aux_sym_8910 := hS.aux_sym_6709
  have h_step_44527 := hS.fld_750
  refine ⟨AuxNs1240.mono hcc hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ aux_sym_9572) hcc).trans h_step_34892, hq₀,
    h_step_26731, by omega, ?_, hS.fld_1062.trans hS.r_le_n, aux_lem_10102 α, aux_le_lem_8767 α, aux_lem_24259 h_step_44527 α,
    finset_mem_lem_31 aux_sym_8910 α, ?_, ?_⟩
  ·
    have hη := g.fld_2681
    have h_step_45079 := hS.fld_1681
    have h_step_46413 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hε]; linarith)
    have h_step_9585 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [hS.aux_sym_9750]; exact Nat.ceil_lt_add_one (div_nonneg h_step_46413 hη.le)
    have h_step_31036 : (aux_sym_2565 : ℝ) < Real.log 2 / g.η + 1 := by
      rw [hS.log_fld_28]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
    have hL : ((kl + aux_sym_2565 : ℕ) : ℝ) * g.η ≤ Real.log ε⁻¹ + Real.log 2 + 1 / 5 := by
      push_cast
      have e1 : (kl : ℝ) * g.η ≤ Real.log ε⁻¹ + g.η := by
        have := mul_le_mul_of_nonneg_right h_step_9585.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      have e2 : (aux_sym_2565 : ℝ) * g.η ≤ Real.log 2 + g.η := by
        have := mul_le_mul_of_nonneg_right h_step_31036.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      nlinarith
    calc Real.exp (((kl + aux_sym_2565 : ℕ) : ℝ) * g.η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 1 / 5) :=
          Real.exp_le_exp.2 hL
      _ = ε⁻¹ * 2 * Real.exp (1 / 5) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * (5 / 4) := by gcongr; exact exp_le_lem_9
      _ ≤ q₀ * (1 - 1 / sc.T) := by
          have h1 : 1 - 1 / sc.T ≥ 99 / 100 := by
            rw [ge_iff_le, le_sub_comm, div_le_iff₀ (by linarith)]; nlinarith
          have h2 : 4 * ε⁻¹ ≤ q₀ := by rw [← div_eq_mul_inv]; exact h_step_50341
          have h3 : 0 ≤ ε⁻¹ := by positivity
          nlinarith
  ·
    have aux_sym_1386 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
    have h_step_10439 : (q₀ : ℝ) ≤ C / ε := by
      refine h_step_50826.trans (div_le_div_of_nonneg_right ?_ hε.le)
      exact_mod_cast hC
    have h_step_9419 : (1 : ℝ) ≤ C / ε := aux_sym_1386.trans h_step_10439
    calc (q₀ : ℝ) ^ m * sc.T ^ c₀ ≤ (C / ε) ^ r * sc.T ^ c := by
          gcongr
          · exact (pow_le_pow_left₀ (by linarith) h_step_10439 m).trans (pow_le_pow_right₀ h_step_9419 hS.fld_1062)
      _ ≤ N := hS.aux_sym_3267
  · have := hS.log_fld_41
    nlinarith


theorem card_sum_le_lem_4 {ι : Type} [Fintype ι] {T e' τ H : ℝ} (y : ι → ℝ) (hT : (10 : ℝ) ^ 12 ≤ T)
    (he'0 : 0 ≤ e') (aux_sym_7719 : e' ≤ (T ^ 21)⁻¹) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ (T ^ 84)⁻¹) (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, y i ≤ (T ^ 100)⁻¹) (hM : (Fintype.card ι : ℝ) ≤ T) (hH : H ≤ T ^ 2) :
    2 * (∑ i, (70 * e' + 20 * aux_sym_2300 (2 * y i + 2 * τ) (4 * T)) +
      √(2 * ((Fintype.card ι : ℝ) * (T ^ 100)⁻¹) +
        (2 * ∑ i, (70 * e' + 20 * aux_sym_2300 (2 * y i + 2 * τ) (4 * T))) * √H)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le one_pos aux_sym_9572
  set u := T⁻¹ with h_step_24134
  have hu0 : 0 < u := inv_pos.2 aux_sym_4786
  have h_step_3958 : u * T = 1 := inv_mul_cancel₀ aux_sym_4786.ne'
  have hu1 : u ≤ ((10 : ℝ) ^ 12)⁻¹ := by
    rw [h_step_24134]
    exact inv_anti₀ (by positivity) hT
  have hu : u ≤ 1 / 1000 := by
    refine hu1.trans ?_
    norm_num
  have aux_sym_5406 : ∀ k : ℕ, (T ^ k)⁻¹ = u ^ k := fun k => by rw [h_step_24134, inv_pow]
  simp only [aux_sym_5406] at aux_sym_7719 hτ hy
  have hgoal : u ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have h1 : T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact h1
  refine le_trans ?_ hgoal
  have h_step_26612 : ∀ i, aux_sym_2300 (2 * y i + 2 * τ) (4 * T) ≤ 3 * u ^ 21 := by
    intro i
    have hx0 : 0 ≤ 2 * y i + 2 * τ := by linarith [hy0 i]
    have h_step_29704 : u ^ 100 ≤ u ^ 84 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx : 2 * y i + 2 * τ ≤ 4 * u ^ 84 := by linarith [hy i]
    have h_step_41738 : 4 * u ^ 84 ≤ 1 / 2 := by
      have : u ^ 84 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
      linarith
    have hb := aux_sym_9833.aux_le_lem_1358 hx0 (hx.trans h_step_41738)
    have hsq : √(2 * y i + 2 * τ) ≤ 2 * u ^ 42 := by
      rw [Real.sqrt_le_left (by positivity)]
      · nlinarith [hx]
    have h_step_14262 : (2 * y i + 2 * τ) * (4 * T) ≤ u ^ 42 := by
      have h1 : (2 * y i + 2 * τ) * (4 * T) ≤ 4 * u ^ 84 * (4 * T) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      have h2 : 4 * u ^ 84 * (4 * T) = 16 * u ^ 83 := by
        have : u ^ 84 = u ^ 83 * u := pow_succ u 83
        rw [this]
        calc 4 * (u ^ 83 * u) * (4 * T) = 16 * u ^ 83 * (u * T) := by ring
          _ = 16 * u ^ 83 := by rw [h_step_3958, mul_one]
      have h3 : 16 * u ^ 83 ≤ u ^ 42 := by
        have h5 : u ^ 83 = u ^ 42 * u ^ 41 := by rw [← pow_add]
        have aux_sym_10106 : u ^ 41 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
        have h7 : 0 ≤ u ^ 42 := by positivity
        rw [h5]
        nlinarith
      linarith
    unfold aux_sym_2300
    rw [Real.sqrt_le_left (by positivity)]
    · have : (3 * u ^ 21) ^ 2 = 9 * u ^ 42 := by ring
      rw [this]
      have h_step_21241 : 0 ≤ u ^ 42 := by positivity
      linarith
  have h_step_46587 : u ≤ 1 := by linarith
  have h_step_705 : ∀ i, 0 ≤ aux_sym_2300 (2 * y i + 2 * τ) (4 * T) := fun i => by unfold aux_sym_2300; positivity
  set E := ∑ i, (70 * e' + 20 * aux_sym_2300 (2 * y i + 2 * τ) (4 * T)) with h_step_50942
  have h_step_4308 : 0 ≤ E := Finset.sum_nonneg (fun i _ => by have := h_step_705 i; positivity)
  have h_step_19339 : (Fintype.card ι : ℝ) * u ≤ 1 := by
    calc (Fintype.card ι : ℝ) * u ≤ T * u := mul_le_mul_of_nonneg_right hM hu0.le
      _ = 1 := by rw [mul_comm]; exact h_step_3958
  have aux_sym_7333 : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hE : E ≤ 130 * u ^ 20 := by
    have h1 : E ≤ ∑ _i : ι, 130 * u ^ 21 := Finset.sum_le_sum (fun i _ => by
      have := h_step_26612 i
      linarith)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (130 * u ^ 21) = 130 * u ^ 20 * ((Fintype.card ι : ℝ) * u) := by ring
    have h3 : 0 ≤ 130 * u ^ 20 := by positivity
    nlinarith
  have h_step_53213 : √H ≤ T := by
    rw [Real.sqrt_le_left aux_sym_4786.le]
    exact hH
  rw [aux_sym_5406 100]
  have aux_sym_7472 : 2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H ≤ u ^ 18 := by
    have h1 : E * √H ≤ 130 * u ^ 20 * T := mul_le_mul hE h_step_53213 (Real.sqrt_nonneg _) (by positivity)
    have h2 : 130 * u ^ 20 * T = 130 * u ^ 19 := by
      calc 130 * u ^ 20 * T = 130 * u ^ 19 * (u * T) := by ring
        _ = 130 * u ^ 19 := by rw [h_step_3958, mul_one]
    have h3 : (Fintype.card ι : ℝ) * u ^ 100 ≤ u ^ 99 := by
      have : (Fintype.card ι : ℝ) * u ^ 100 = u ^ 99 * ((Fintype.card ι : ℝ) * u) := by ring
      rw [this]
      have : 0 ≤ u ^ 99 := by positivity
      nlinarith
    have h4 : u ^ 99 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le h_step_46587 (by norm_num)
    have h5 : u ^ 19 = u ^ 18 * u := pow_succ u 18
    have aux_sym_10106 : 0 ≤ u ^ 18 := by positivity
    have h7 : u ^ 18 * u ≤ u ^ 18 * (1 / 1000) := mul_le_mul_of_nonneg_left hu aux_sym_10106
    nlinarith
  have hs : √(2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H) ≤ u ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ u ^ 18 := aux_sym_7472
      _ = (u ^ 9) ^ 2 := by ring
  have h_step_256 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le h_step_46587 (by norm_num)
  have h_step_41701 : u ^ 20 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le h_step_46587 (by norm_num)
  have h2 : u ^ 2 ≤ u * (1 / 1000) := by
    have : u ^ 2 = u * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hu hu0.le
  nlinarith

end aux_sym_10207.AuxNs1335
