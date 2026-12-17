module

public import Proofs.Measure.MeasurableMeasureFilterEq14
public import Proofs.Measure.MeasurePrimeFilterLe6
public import Proofs.Measure.MeasureZmodDist61

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem of_log_nnreal_lem_11 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {i₀ kl aux_sym_2565 m Q : ℕ} [NeZero Q] (hT : aux_sym_7357.auxDef_12108 sc)
    (h_step_4520 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (hmn : m ≤ sc.n)
    (hK : i₀ + aux_sym_2565 ≤ g.K) (h_step_1917 : AuxNs2680 w sc g i₀ kl aux_sym_2565 m Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ)) (d row : ℕ)
    {a a' : ℕ → ℝ → ℝ≥0} (ha : a = nnrealDef_218 g i₀ kl aux_sym_2565 m d row) (aux_sym_9233 : a' = a) (z : ZmodDistLogStruct2 w sc Q a)
    (z' : ZmodDistLogStruct2 w sc Q a') : AuxNs207.aux_sym_7087 z.toAuxStruct302 z'.toAuxStruct302 (2 / sc.T) := by
  subst aux_sym_9233
  subst ha
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)))
      hT.1
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_step_18713
  have hs0 : 0 ≤ s := Real.rpow_nonneg aux_sym_4786.le _
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈s / Real.log 2⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have h_step_4378 : s ≤ (A : ℝ) * Real.log 2 := by
    have h := Nat.le_ceil (s / Real.log 2)
    rw [← hA] at h
    exact (div_le_iff₀ aux_sym_7560).1 h
  have h_step_4148 : (A : ℝ) * Real.log 2 ≤ s + Real.log 2 := by
    have h := Nat.ceil_lt_add_one (div_nonneg hs0 aux_sym_7560.le)
    rw [← hA] at h
    have h2 := mul_le_mul_of_nonneg_right h.le aux_sym_7560.le
    rwa [add_mul, div_mul_cancel₀ _ aux_sym_7560.ne', one_mul] at h2
  have h_step_29988 : sc.T ≤ (B : ℝ) := hB ▸ Nat.le_ceil _
  have h_step_2940 : (B : ℝ) ≤ 2 * sc.T := by
    have h := Nat.ceil_lt_add_one aux_sym_4786.le
    rw [← hB] at h
    linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have h_step_16614 : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have h_step_20324 : Real.log B ≤ Real.log 2 + Real.log sc.T := by
    rw [← Real.log_mul (by norm_num) aux_sym_4786.ne']
    exact Real.log_le_log hB0 h_step_2940
  have h_step_34751 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) aux_sym_10464
  obtain ⟨aux_sym_6486, h_step_21208⟩ : ∃ aux_sym_6486 : ℕ, aux_sym_6486 = 2 ^ A * B ^ 10 := ⟨_, rfl⟩
  have h_step_13285 : 0 < B := by exact_mod_cast hB0
  have h_step_29856 : 0 < aux_sym_6486 := by rw [h_step_21208]; positivity
  haveI : NeZero aux_sym_6486 := ⟨h_step_29856.ne'⟩
  have h_step_22598 : (aux_sym_6486 : ℝ) = 2 ^ A * (B : ℝ) ^ 10 := by rw [h_step_21208]; push_cast; ring
  have h_step_49379 : Real.log aux_sym_6486 = A * Real.log 2 + 10 * Real.log B := by
    rw [h_step_22598, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlo : s ≤ Real.log aux_sym_6486 := by rw [h_step_49379]; linarith
  have hhi : Real.log aux_sym_6486 ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [h_step_49379]; linarith
  have h_step_34892 : (Q : ℝ) * sc.T ^ 10 ≤ aux_sym_6486 := by
    have h_step_18664 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h1 : (Q : ℝ) ≤ 2 ^ A := by
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log h_step_18664).symm
        _ ≤ Real.exp (A * Real.log 2) := Real.exp_le_exp.2 (hQ.trans h_step_4378)
        _ = 2 ^ A := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have h2 : sc.T ^ 10 ≤ (B : ℝ) ^ 10 := pow_le_pow_left₀ aux_sym_4786.le h_step_29988 10
    rw [h_step_22598]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  obtain ⟨hst, aux_sym_3877, hle⟩ :=
    aux_le_lem_164 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) (m := m) hK (n := m) le_rfl d row
  have h_step_7331 : ∀ j μ, nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ = 0 ∨ nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ = 1 :=
    (aux_eq_zero_lem_104 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) hK (n := m) (k := m) (row := row) le_rfl).2.2
  have h_step_22516 : ∀ j μ, nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≤ 1 := fun j μ =>
    (hle j μ).trans (by rcases h_step_7331 j μ with h | h <;> simp [h])
  have hsupp : ∀ j μ, nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≠ 0 →
      ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + aux_sym_2565), μ ∈ g.aux_sym_2084 i := by
    intro j μ h0
    have hs : nnrealFinsetIndicatorDef_4 g i₀ kl aux_sym_2565 m row j μ ≠ 0 := fun h =>
      h0 (le_antisymm ((hle j μ).trans h.le) (by positivity))
    simp only [nnrealFinsetIndicatorDef_4] at hs
    obtain ⟨i, hi, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    split_ifs at aux_sym_8036 with hc
    · exact aux_sym_8036 (Set.indicator_apply_eq_zero.2 fun h => absurd h hμ)
    · exact aux_sym_8036 rfl
  obtain ⟨J⟩ := (h_step_1917 _ hst aux_sym_3877 h_step_22516 hsupp).1 aux_sym_6486 hlo hhi
  exact aux_sym_10207.aux_sym_7357.of_log_lem_32 h_step_34892 hhi J z z'

end aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077
