module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableMeasureIntegrableMem4
public import Proofs.Measure.MeasurableMeasureIntegrable65

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs3637

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.Filter

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_eq_lem_10664 {Γ : Type} [Fintype Γ] (u v : AuxStruct302 w Γ) (X X' : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (hX' : AuxNs2909 X') :
    aux_sym_6129 (u.Y X) (v.Y X) = aux_sym_6129 (u.Y X') (v.Y X') := by
  have h1 := aux_eq_lem_15214 (u.Y X) (v.Y X)
  have h2 := aux_eq_lem_15214 (u.Y X') (v.Y X')
  have e1 := AuxNs207.aux_eq_lem_7095 u X X' hX hX'
  have e2 := AuxNs207.aux_eq_lem_7095 v X X' hX hX'
  have aux_sym_7858 : aux_sym_2804 (u.Y X ⊞₂ v.Y X) = aux_sym_2804 (u.Y X' ⊞₂ v.Y X') := AuxNs207.aux_eq_lem_7095 (AuxStruct302.auxDef_12680 u v) X X' hX hX'
  rw [e1, e2, aux_sym_7858] at h1
  linarith

theorem finset_le_lem_5 {g : aux_sym_6503} {κ m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 κ m) (j i' : ℕ) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i') :
    nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j μ = if i' ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565) ∧
      ((i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) then 1 else 0 := by
  unfold nnrealFinsetIndicatorDef_5
  rw [Finset.sum_congr rfl (g := fun i => if i' = i then
      (if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (1 : ℝ≥0) else 0) else 0)]
  · rw [Finset.sum_ite_eq]
    by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565) <;>
      by_cases h2 : (i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) <;> simp [h1, h2]
  · intro i _
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · have hn : μ ∉ g.aux_sym_2084 i := fun h => Set.disjoint_left.1 (g.aux_lem_23971 hi) hμ h
      simp [hi, Set.indicator_of_notMem hn]

theorem aux_le_lem_8767 {g : aux_sym_6503} {κ m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 κ m) (j : ℕ) (μ : ℝ) :
    nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j μ ≤ 1 := by
  by_cases hμ : ∃ i', μ ∈ g.aux_sym_2084 i'
  · obtain ⟨i', h⟩ := hμ
    rw [finset_le_lem_5 i₀ kl aux_sym_2565 α j i' h]
    split_ifs <;> simp
  · push_neg at hμ
    have h0 : nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j μ = 0 := by
      unfold nnrealFinsetIndicatorDef_5
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · exact Set.indicator_of_notMem (hμ i) _
      · rfl
    rw [h0]
    exact zero_le_one

theorem aux_eq_zero_lem_1289 {g : aux_sym_6503} {κ m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 κ m) {j : ℕ} (hj : m ≤ j) (μ : ℝ) :
    nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j μ = 0 := by
  unfold nnrealFinsetIndicatorDef_5
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  omega

theorem measurable_lem_36 {g : aux_sym_6503} {κ m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (α : AuxStruct196 κ m) (j : ℕ) :
    Measurable (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α j) := by
  unfold nnrealFinsetIndicatorDef_5
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (MeasurableSet.const _) (measurable_const.indicator measurableSet_Ioc) measurable_const

def expDef_23 (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) : aux_sym_6503 where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + aux_sym_2565
  fld_2271 := mul_pos g.fld_2271 (Real.exp_pos _)
  fld_2681 := g.fld_2681
  fld_1681 := g.fld_1681

theorem aux_eq_lem_4579 (g : aux_sym_6503) (i₀ kl aux_sym_2565 i : ℕ) :
    (expDef_23 g i₀ kl aux_sym_2565).aux_sym_2084 i = g.aux_sym_2084 (i + (i₀ - kl)) := by
  unfold aux_sym_6503.aux_sym_2084 expDef_23
  dsimp only
  congr 1
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem aux_lem_10496 {g : aux_sym_6503} {κ m : ℕ} (i₀ kl aux_sym_2565 : ℕ) (aux_sym_8910 : kl ≤ i₀) (α : AuxStruct196 κ m) :
    (expDef_23 g i₀ kl aux_sym_2565).AuxNs4445 (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [aux_eq_lem_4579] at hμ hμ'
    rw [finset_le_lem_5 i₀ kl aux_sym_2565 α j _ hμ, finset_le_lem_5 i₀ kl aux_sym_2565 α j _ hμ']
  · unfold nnrealFinsetIndicatorDef_5
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · refine Set.indicator_of_notMem ?_ _
      have hi' := Finset.mem_Ico.1 hi
      have h := hμ (i - (i₀ - kl)) (by
        show i - (i₀ - kl) < kl + aux_sym_2565
        omega)
      rwa [aux_eq_lem_4579, Nat.sub_add_cancel (by omega)] at h
    · rfl

theorem le_of_log_lem_2 {g : aux_sym_6503} {κ m n : ℕ} {i₀ kl aux_sym_2565 : ℕ} {ε : ℝ} (α : AuxStruct196 κ m) (hmn : m ≤ n)
    (aux_sym_8910 : kl ≤ i₀) (hε : 0 < ε) (aux_sym_3785 : ε ≤ 1 / 10) (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / g.η⌉₊)
    (h_step_9585 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    integralNnrealFinsetDef n (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) ≤ m * ε⁻¹ := by
  have aux_sym_6778 : integralNnrealFinsetDef n (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) =
      integralNnrealFinsetDef m (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α) := by
    unfold integralNnrealFinsetDef
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    simp [aux_eq_zero_lem_1289 i₀ kl aux_sym_2565 α hj']
  rw [aux_sym_6778]
  refine (le_of_measurable_nnreal_lem_7 (aux_lem_10496 i₀ kl aux_sym_2565 aux_sym_8910 α) (aux_le_lem_8767 i₀ kl aux_sym_2565 α)
    (measurable_lem_36 i₀ kl aux_sym_2565 α)).trans ?_
  have hη := g.fld_2681
  have h_step_21851 := g.fld_1681
  have h_step_28972 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have h_step_17229 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have aux_sym_2961 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have aux_sym_7560 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_step_42120 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [h_step_9585]
    exact Nat.ceil_lt_add_one (div_nonneg h_step_17229 hη.le)
  have aux_sym_514 : (aux_sym_2565 : ℝ) < Real.log 2 / g.η + 1 := by
    rw [h_step_22961]
    exact Nat.ceil_lt_add_one (div_nonneg h_step_42120 hη.le)
  have hK : ((expDef_23 g i₀ kl aux_sym_2565).K : ℝ) * (expDef_23 g i₀ kl aux_sym_2565).η ≤ ε⁻¹ := by
    show ((kl + aux_sym_2565 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left hK hm0

theorem le_of_nnreal_lem_16 {sc : AuxStruct286} {g : aux_sym_6503} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0} {i₀ kl aux_sym_2565 : ℕ}
    (hT : aux_sym_7357.auxDef_12108 sc) (hS : AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : AuxStruct196 κ m, w.AuxNs3805 sc (Q α.2) (nnrealFinsetIndicatorDef_5 g i₀ kl aux_sym_2565 α))
    (B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q) (hB : AuxNs2909 B) :
    aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y B) ≤ Θ ^ 4 := by
  classical
  obtain ⟨h_step_962, -, h_step_14050⟩ := hT
  have aux_sym_4595 := (aux_sym_7357.aux_sym_7504.small sc.T sc.e h_step_962 h_step_14050).1
  have hBc := (aux_iff_lem_1763 (E := fun α ω => B ω α)).1 hB
  have h_step_20234 : ∀ α, (J α).Y (fun o => B o α) ∈ auxDef_11741 w.A (fun o => B o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y B) ^ 2 =
      ∑ α, aux_sym_2804 ((J α).Y fun o => B o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7357.aux_sym_7504.finset_sum_eq_lem_75 hBc.2 h_step_20234 h_step_20234
  have hΘ := hS.aux_sym_1209
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.fld_1062) hS.r_le
  have hκ := hS.fld_2473
  have hmn : m ≤ sc.n := hS.fld_1062.trans hS.r_le_n
  have aux_sym_805 : ∀ α : AuxStruct196 κ m, aux_sym_2804 ((J α).Y fun o => B o α) ^ 2 ≤ Θ ^ 2 + 1 := by
    intro α
    have h1 := (abs_le.1 ((J α).le_of_nnreal_lem_24 w (hBc.1 α))).2
    have h2 := le_of_log_lem_2 (n := sc.n) α hmn hS.aux_sym_6709 hS.ε_pos hS.aux_sym_4997 hS.log_fld_28 hS.aux_sym_9750
    have h3 : (m : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
      rw [sq]
      exact mul_le_mul hm hS.fld_1960 (inv_nonneg.2 hS.ε_pos.le) (by linarith)
    linarith
  have hsum : ∑ α : AuxStruct196 κ m, aux_sym_2804 ((J α).Y fun o => B o α) ^ 2 ≤ (κ * (m + 1) : ℝ) * (Θ ^ 2 + 1) := by
    refine (Finset.sum_le_sum fun α _ => aux_sym_805 α).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_step_24126 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_step_34892 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ (Θ ^ 4) ^ 2 := by
    have a1 : Θ + 1 ≤ 2 * Θ := by linarith
    have a2 : Θ ^ 2 + 1 ≤ 2 * Θ ^ 2 := by nlinarith
    have a3 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by
      have h_step_23845 : 0 ≤ Θ := by linarith
      gcongr
    have aux_sym_6135 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    have aux_sym_1912 : 4 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at aux_sym_6135; linarith) (by positivity)
    calc Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := a3
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ ^ 4 * Θ ^ 4 := aux_sym_1912
      _ = (Θ ^ 4) ^ 2 := by ring
  have hsq : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y B) ^ 2 ≤ (Θ ^ 4) ^ 2 := by
    rw [P]
    refine hsum.trans ((mul_le_mul_of_nonneg_right h_step_24126 (by positivity)).trans h_step_34892)
  have h0 := aux_sym_6881 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y B)
  have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
  nlinarith

theorem aux_le_lem_9867 (sc : AuxStruct286) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 2 * aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h_step_10748 : (2 : ℝ) ^ (122 : ℕ) ≤ sc.T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 122)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 122 ≤ 5000))) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (2 / 243 : ℝ) := by
    have e : ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) = (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ) ≤ 122 * (2 / 243) by norm_num)
      simpa using this
    calc (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := h3
      _ = ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) := e.symm
      _ ≤ sc.T ^ (2 / 243 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_10748 (by norm_num)
  have hsplit : aux_sym_7357.aux_decl_302 sc 5 = aux_sym_7357.aux_decl_302 sc 4 * sc.T ^ (2 / 243 : ℝ) := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_add aux_sym_4786]
    norm_num
  rw [hsplit]
  have h_step_51153 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.aux_decl_302
    positivity
  nlinarith

end aux_sym_10207.Filter.AuxNs3637
