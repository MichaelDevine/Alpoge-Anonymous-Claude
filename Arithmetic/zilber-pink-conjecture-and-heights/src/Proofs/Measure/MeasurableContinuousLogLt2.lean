module
public import Proofs.Measure.MeasureExpLogDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833

open aux_sym_9833.AuxNs38

theorem aux_lt_lem_829 (B : ℕ) : 0 < auxDef_7040 B := by
  unfold auxDef_7040
  positivity

theorem aux_le_lem_3267 (B : ℕ) : 1 ≤ auxDef_7040 B := by
  unfold auxDef_7040
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem aux_le_lem_6248 {B : ℕ} (hB : 2 ≤ B) : auxDef_7040 B ≤ 7 / 3 := by
  unfold auxDef_7040
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem aux_lt_lem_173 (B : ℕ) : 0 < aux_sym_3595 B := by
  unfold aux_sym_3595
  positivity

theorem aux_eq_lem_1525 (B : ℕ) : auxDef_7040 B * (1 / (2 * ((B : ℝ) + 5))) = aux_sym_3595 B := by
  unfold auxDef_7040 aux_sym_3595
  rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem aux_lt_lem_507 (B₁ : ℕ) : (0 : ℝ) < aux_sym_10891 B₁ := by
  unfold aux_sym_10891
  positivity

theorem aux_lt_lem_376 (m : ℕ) {wd r : ℝ} (h_step_40688 : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < auxDef_8941 m wd r B := by
  unfold auxDef_8941
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (mul_pos (mul_pos (mul_pos (aux_lt_lem_829 B) (aux_lt_lem_507 _)) hr) h_step_40688) (by positivity)

theorem aux_eq_lem_8689 (m : ℕ) {wd r : ℝ} (h_step_40688 : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    auxDef_7040 B * (2 * μ / auxDef_8941 m wd r B) = 4 * B * (μ / (r * wd)) / aux_sym_10891 (aux_sym_6783 m) := by
  unfold auxDef_8941
  have hg := (aux_lt_lem_829 B).ne'
  have hW := (aux_lt_lem_507 (aux_sym_6783 m)).ne'
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem aux_eq_lem_1693 (γ e : ℝ) (N : ℕ) : AuxNs5789.aux_sym_338 (max γ 0) e N = AuxNs5789.aux_sym_338 γ e N := by
  unfold AuxNs5789.aux_sym_338
  rw [show AuxNs5789.aux_sym_153 (max γ 0) e = AuxNs5789.aux_sym_153 γ e from funext (aux_eq_lem_16163 γ e)]

theorem aux_eq_lem_3151 (γ : ℝ) (B N i : ℕ) :
    auxDef_7040 B * AuxNs5789.aux_sym_338 γ (1 / (2 * ((B : ℝ) + 5))) N i = AuxNs5789.aux_sym_338 (auxDef_7040 B * γ) (aux_sym_3595 B) N i := by
  rw [← aux_eq_lem_1525 B, aux_eq_lem_12237 (aux_lt_lem_829 B)]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem log_le_lem_349 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * aux_sym_3595 B) :=
  mul_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
                                  linarith))
    (by linarith [aux_lt_lem_173 B])

theorem aux_le_lem_5860 (k : ℕ) (lam μ : ℝ) : auxDef_1231 k lam μ ≤ 1 - 2 * μ / lam := by
  unfold auxDef_1231
  have := min_le_left 1 (μ * k / lam)
  linarith

theorem aux_le_lem_903 (m k : ℕ) {wd r : ℝ} (h_step_40688 : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    logFinsetSumDef_17 m k wd r μ i ≤ logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r * wd)) i := by
  unfold logFinsetSumDef_17 logFinsetSumDef_7
  apply Finset.sum_le_sum
  intro B hB
  have hB1 : 1 ≤ B := le_trans (by norm_num) (Finset.mem_Icc.1 hB).1
  rw [mul_assoc, aux_eq_lem_3151]
  apply mul_le_mul_of_nonneg_left _ (log_le_lem_349 B)
  apply aux_mono_lem_154 _ _ _ i
  unfold aux_sym_9000
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (aux_le_lem_5860 k (auxDef_8941 m wd r B) μ) (aux_lt_lem_829 B).le
  rw [mul_sub, mul_one, aux_eq_lem_8689 m h_step_40688 hr hB1] at h1
  exact h1

theorem aux_eq_lem_7449 {m k : ℕ} {wd r j₀ μ : ℝ} (h_step_40688 : 0 < wd) (hr : 0 < r) (aux_sym_4352 : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    logFinsetSumDef_17 m k wd r μ i = logFinsetSumDef_7 (aux_sym_6783 m) (μ / (r * wd)) i := by
  unfold logFinsetSumDef_17 logFinsetSumDef_7
  apply Finset.sum_congr rfl
  intro B hB
  have aux_sym_4104 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) aux_sym_4104
  have aux_sym_6184 : B ≤ aux_sym_6783 m := (Finset.mem_Icc.1 hB).2
  have aux_sym_6910 := aux_lt_lem_376 m h_step_40688 hr hB1
  have hW : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by
    have h3 : 1 ≤ m / 4 := by unfold aux_sym_6783 at aux_sym_6184; omega
    have : aux_sym_10891 (aux_sym_6783 m) ≤ m := by
      unfold aux_sym_10891 aux_sym_6783
      have := Nat.mul_div_le m 4
      omega
    exact_mod_cast this
  have h_step_21305 : auxDef_8941 m wd r B ≤ μ * k := by
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast aux_sym_4104
    have hg := aux_le_lem_6248 aux_sym_4104
    have hg0 := (aux_lt_lem_829 B).le
    have h1 : auxDef_8941 m wd r B ≤ 2 * ((m : ℝ) * wd) := by
      unfold auxDef_8941
      rw [div_le_iff₀ (by positivity)]
      have h_step_30850 : (0 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m) := (aux_lt_lem_507 _).le
      have e1 : auxDef_7040 B * aux_sym_10891 (aux_sym_6783 m) ≤ 7 / 3 * m :=
        mul_le_mul hg hW h_step_30850 (by norm_num)
      have e2 : auxDef_7040 B * aux_sym_10891 (aux_sym_6783 m) * r ≤ 7 / 3 * m * 2 :=
        mul_le_mul e1 aux_sym_4352 hr.le (by positivity)
      have aux_sym_7858 := mul_le_mul_of_nonneg_right e2 h_step_40688.le
      have hmw : 0 ≤ (m : ℝ) * wd := by positivity
      have aux_sym_755 := mul_le_mul_of_nonneg_left hB' hmw
      linarith
    have h2 : (k : ℝ) * j₀ ≤ k * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith
  have aux_sym_2099 : min 1 (μ * k / auxDef_8941 m wd r B) = 1 :=
    min_eq_left ((one_le_div aux_sym_6910).2 h_step_21305)
  have h_step_3006 : max (auxDef_7040 B * auxDef_1231 k (auxDef_8941 m wd r B) μ) 0 =
      aux_sym_9000 (aux_sym_6783 m) B (μ / (r * wd)) := by
    unfold aux_sym_9000 auxDef_1231
    rw [aux_sym_2099]
    congr 1
    rw [show 2 * (1 : ℝ) - 1 - 2 * μ / auxDef_8941 m wd r B = 1 - 2 * μ / auxDef_8941 m wd r B by ring, mul_sub,
      mul_one, aux_eq_lem_8689 m h_step_40688 hr hB1]
  rw [mul_assoc, aux_eq_lem_3151, ← aux_eq_lem_1693, h_step_3006]

theorem aux_eq_zero_lem_216 {m k : ℕ} {wd r μ : ℝ} (h_step_40688 : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : logFinsetSumDef_17 m k wd r μ i = 0 := by
  unfold logFinsetSumDef_17
  apply Finset.sum_eq_zero
  intro B hB
  have aux_sym_4104 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) aux_sym_4104
  have aux_sym_6184 : B ≤ aux_sym_6783 m := (Finset.mem_Icc.1 hB).2
  have aux_sym_6910 := aux_lt_lem_376 m h_step_40688 hr hB1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_21305 : 2 * (r * wd) ≤ auxDef_8941 m wd r B := by
    unfold auxDef_8941
    have hB' : (0 : ℝ) < B := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hW : 4 * ((B : ℝ) + 1) ≤ aux_sym_10891 (aux_sym_6783 m) := by
      unfold aux_sym_10891
      have : (B : ℝ) ≤ aux_sym_6783 m := by exact_mod_cast aux_sym_6184
      push_cast
      linarith
    have hg := aux_le_lem_3267 B
    have hrw : 0 < r * wd := mul_pos hr h_step_40688
    have e1 : 4 * ((B : ℝ) + 1) ≤ auxDef_7040 B * aux_sym_10891 (aux_sym_6783 m) := by
      nlinarith [(aux_lt_lem_507 (aux_sym_6783 m)).le]
    nlinarith
  have hneg : auxDef_1231 k (auxDef_8941 m wd r B) μ ≤ 0 := by
    unfold auxDef_1231
    have hm1 := min_le_right 1 (μ * k / auxDef_8941 m wd r B)
    rcases le_or_gt μ 0 with h0 | h0
    · have e1 : μ * k / auxDef_8941 m wd r B ≤ μ / auxDef_8941 m wd r B := by
        apply div_le_div_of_nonneg_right _ aux_sym_6910.le
        nlinarith
      have e2 : μ / auxDef_8941 m wd r B ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 aux_sym_6910.le
      have aux_sym_7858 : 2 * μ / auxDef_8941 m wd r B = 2 * (μ / auxDef_8941 m wd r B) := by ring
      linarith
    · have e1 : μ * k ≤ r * wd / 2 := by
        have h_step_17142 : (0 : ℝ) < k := by linarith
        rw [le_div_iff₀ (by positivity), mul_comm] at hμ
        nlinarith
      have e2 : μ * k / auxDef_8941 m wd r B ≤ 1 / 4 := by
        rw [div_le_iff₀ aux_sym_6910]
        linarith
      have aux_sym_7858 : 0 ≤ 2 * μ / auxDef_8941 m wd r B := div_nonneg (by linarith) aux_sym_6910.le
      linarith
  have hle : auxDef_7040 B * auxDef_1231 k (auxDef_8941 m wd r B) μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (aux_lt_lem_829 B).le hneg
  rw [mul_assoc, aux_eq_lem_3151, aux_eq_zero_lem_623 hle (aux_lt_lem_173 B).le]
  simp

theorem aux_le_lem_7427 (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ logFinsetSumDef_17 m k wd r μ i := by
  unfold logFinsetSumDef_17
  apply Finset.sum_nonneg
  intro B _
  exact mul_nonneg (mul_nonneg (log_le_lem_349 B) (aux_lt_lem_829 B).le) (aux_le_lem_8776 _ _ _ i)

theorem aux_lem_9194 (m k : ℕ) (wd r μ : ℝ) : Antitone (logFinsetSumDef_17 m k wd r μ) := by
  intro i j hij
  unfold logFinsetSumDef_17
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (aux_lem_23031 _ _ _ hij) (mul_nonneg (log_le_lem_349 B) (aux_lt_lem_829 B).le)

theorem measurable_lem_77 (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => logFinsetSumDef_17 m k wd r μ i := by
  unfold logFinsetSumDef_17
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (continuous_lem_55 _ _ _).comp
  unfold auxDef_1231
  fun_prop

end aux_sym_9833
