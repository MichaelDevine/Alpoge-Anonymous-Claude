module
public import Proofs.General.ExpLog5

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open aux_sym_9833.AuxNs5789 MeasureTheory Set
open scoped ENNReal

def aux_sym_10891 (B₁ : ℕ) : ℕ := 4 * (B₁ + 1)

def aux_sym_3595 (B : ℕ) : ℝ := 1 / (2 * B + 2)

def auxDef_7040 (B : ℕ) : ℝ := ((B : ℝ) + 5) / ((B : ℝ) + 1)

def aux_sym_9000 (B₁ B : ℕ) (μ : ℝ) : ℝ := max (auxDef_7040 B - 4 * B * μ / aux_sym_10891 B₁) 0

def logFinsetSumDef_7 (B₁ : ℕ) (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 B₁,
    Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) * aux_sym_338 (aux_sym_9000 B₁ B μ) (aux_sym_3595 B) (aux_sym_5742 B) i

def logDef_8 (B₁ : ℕ) : ℝ := 6 * Real.log (aux_sym_10891 B₁)

private lemma aux_eq_lem_4509 (B₁ : ℕ) : (aux_sym_10891 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold aux_sym_10891; push_cast; ring

private lemma aux_lt_lem_359 (B₁ : ℕ) : (0 : ℝ) < aux_sym_10891 B₁ := by
  rw [aux_eq_lem_4509]; positivity

private lemma aux_lt_lem_354 (B : ℕ) : 0 < aux_sym_3595 B := by
  unfold aux_sym_3595; positivity

private lemma aux_lt_lem_1269 (B : ℕ) : 0 < auxDef_7040 B := by
  unfold auxDef_7040; positivity

private lemma aux_le_lem_4625 {B : ℕ} (hB : 2 ≤ B) : auxDef_7040 B ≤ 7 / 3 := by
  have h_step_46061 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold auxDef_7040
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma aux_le_lem_6342 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) := by
  apply mul_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have := aux_lt_lem_354 B
    linarith

private lemma aux_le_lem_8440 (B₁ B : ℕ) {μ ν : ℝ} (h : μ ≤ ν) :
    aux_sym_9000 B₁ B ν ≤ aux_sym_9000 B₁ B μ := by
  unfold aux_sym_9000
  apply max_le_max _ le_rfl
  have : 4 * (B : ℝ) * μ / aux_sym_10891 B₁ ≤ 4 * B * ν / aux_sym_10891 B₁ := by gcongr
  linarith

private lemma log_sum_le_lem_75 (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num)]
      simp only [Finset.sum_empty]
      apply Real.log_nonneg
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : Real.log ((n : ℝ) + 1) + Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.log_mul h1.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

private lemma log_finset_le_lem_28 (B₁ : ℕ) :
    ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log (aux_sym_10891 B₁) := by
  refine (log_sum_le_lem_75 B₁).trans (Real.log_le_log (by positivity) ?_)
  rw [aux_eq_lem_4509]
  have : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
  linarith

private lemma aux_sym_5917 (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) *
        aux_sym_338 (aux_sym_9000 B₁ B μ) (aux_sym_3595 B) (aux_sym_5742 B) i ≤ Real.log (1 + 1 / (B : ℝ)) * 6 := by
  have he := aux_lt_lem_354 B
  have h_step_29846 : 0 ≤ aux_sym_9000 B₁ B μ := le_max_right _ _
  have h_step_15608 : aux_sym_9000 B₁ B μ ≤ auxDef_7040 B := by
    unfold aux_sym_9000
    apply max_le _ (aux_lt_lem_1269 B).le
    have : 0 ≤ 4 * (B : ℝ) * μ / aux_sym_10891 B₁ :=
      div_nonneg (mul_nonneg (by positivity) hμ) (Nat.cast_nonneg _)
    linarith
  have hτ := aux_le_lem_4625 hB
  have h1 := aux_le_lem_7108 h_step_29846 he (aux_sym_5742 B) i
  have h2 := aux_le_lem_7409 h_step_29846 he i
  have h_step_40045 : 0 ≤ 4 * aux_sym_3595 B * (i : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg i)
  have h3 : max (aux_sym_9000 B₁ B μ - 4 * aux_sym_3595 B * i) 0 ≤ aux_sym_9000 B₁ B μ :=
    max_le (by linarith) h_step_29846
  have h5 : (max (aux_sym_9000 B₁ B μ - 4 * aux_sym_3595 B * i) 0) ^ 2 ≤ 6 := by
    have := pow_le_pow_left₀ (le_max_right _ _) h3 2
    nlinarith
  have aux_sym_10106 : 8 * aux_sym_3595 B * aux_sym_338 (aux_sym_9000 B₁ B μ) (aux_sym_3595 B) (aux_sym_5742 B) i ≤ 6 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * aux_sym_3595 B)
    linarith
  have aux_sym_5417 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left aux_sym_10106 aux_sym_5417

theorem aux_lem_4661 (B₁ : ℕ) (μ : ℝ) : Antitone (logFinsetSumDef_7 B₁ μ) := by
  intro i j hij
  unfold logFinsetSumDef_7
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (aux_lem_23031 _ _ _ hij) (aux_le_lem_6342 B)

theorem aux_lem_14786 (B₁ i : ℕ) : Antitone fun μ : ℝ => logFinsetSumDef_7 B₁ μ i := by
  intro μ ν hμν
  unfold logFinsetSumDef_7
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (aux_mono_lem_154 _ _ (aux_le_lem_8440 B₁ B hμν) i) (aux_le_lem_6342 B)

theorem aux_le_lem_8402 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    logFinsetSumDef_7 B₁ μ i ≤ logDef_8 B₁ := by
  unfold logFinsetSumDef_7 logDef_8
  calc ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) *
          aux_sym_338 (aux_sym_9000 B₁ B μ) (aux_sym_3595 B) (aux_sym_5742 B) i
      ≤ ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * 6 := by
        apply Finset.sum_le_sum
        intro B hB
        exact aux_sym_5917 B₁ (Finset.mem_Icc.mp hB).1 hμ i
    _ = 6 * ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ ≤ 6 * Real.log (aux_sym_10891 B₁) := by
        have := log_finset_le_lem_28 B₁
        linarith

theorem aux_eq_zero_lem_664 {B₁ : ℕ} {μ : ℝ} (hμ : (aux_sym_10891 B₁ : ℝ) / 3 ≤ μ) (i : ℕ) :
    logFinsetSumDef_7 B₁ μ i = 0 := by
  unfold logFinsetSumDef_7
  apply Finset.sum_eq_zero
  intro B hB
  have aux_sym_4104 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hm := aux_lt_lem_359 B₁
  have hγ : aux_sym_9000 B₁ B μ = 0 := by
    unfold aux_sym_9000
    apply max_eq_right
    have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / aux_sym_10891 B₁ := by
      rw [le_div_iff₀ hm]
      have : (0 : ℝ) ≤ 4 * B := by positivity
      nlinarith
    have h2 : auxDef_7040 B ≤ 4 * (B : ℝ) / 3 := by
      unfold auxDef_7040
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hγ, aux_eq_zero_lem_623 le_rfl (aux_lt_lem_354 B).le]
  simp

theorem aux_eq_zero_lem_151 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i : ℕ}
    (hi : (aux_sym_10891 B₁ : ℝ) / 8 + 2 ≤ i) : logFinsetSumDef_7 B₁ μ i = 0 := by
  unfold logFinsetSumDef_7
  apply Finset.sum_eq_zero
  intro B hB
  have aux_sym_4104 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have h_step_45557 : (B : ℝ) ≤ B₁ := by exact_mod_cast (Finset.mem_Icc.mp hB).2
  have hm := aux_lt_lem_359 B₁
  have he := aux_lt_lem_354 B
  have h_step_29846 : 0 ≤ aux_sym_9000 B₁ B μ := le_max_right _ _
  have hτ := aux_lt_lem_1269 B
  have h_step_15608 : aux_sym_9000 B₁ B μ < auxDef_7040 B := by
    unfold aux_sym_9000
    have : 0 < 4 * (B : ℝ) * μ / aux_sym_10891 B₁ := by positivity
    exact max_lt (by linarith) hτ
  have h_step_41235 : aux_sym_9000 B₁ B μ / (4 * aux_sym_3595 B) = aux_sym_9000 B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold aux_sym_3595
    field_simp
    ring
  have h_step_10938 : auxDef_7040 B * ((B : ℝ) + 1) = B + 5 := by
    unfold auxDef_7040
    field_simp
  have hx : aux_sym_9000 B₁ B μ / (4 * aux_sym_3595 B) + 1 / 2 < ((i + 1 : ℕ) : ℝ) := by
    rw [h_step_41235]
    push_cast
    rw [aux_eq_lem_4509] at hi
    have : aux_sym_9000 B₁ B μ * ((B : ℝ) + 1) < B + 5 := by
      rw [← h_step_10938]
      exact mul_lt_mul_of_pos_right h_step_15608 (by positivity)
    linarith
  have hfix : aux_sym_7688 (aux_sym_9000 B₁ B μ) (aux_sym_3595 B) ≤ i := by
    unfold aux_sym_7688
    have := (Nat.floor_lt (by positivity)).mpr hx
    omega
  rw [aux_eq_zero_lem_305 h_step_29846 he _ hfix]
  simp

end aux_sym_9833.AuxNs38
