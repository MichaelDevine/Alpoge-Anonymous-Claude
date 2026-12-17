module
public import Proofs.Measure.MeasurableMeasureExp16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_9833.AuxNs38

def auxDef_385 (m : ℕ) : ℝ := aux_sym_10891 (aux_sym_6783 m) / (96 * logDef_8 (aux_sym_6783 m))

private theorem aux_le_lem_9573 {m : ℕ} (hm : 12 ≤ m) :
    12 ≤ aux_sym_10891 (aux_sym_6783 m) ∧ aux_sym_10891 (aux_sym_6783 m) ≤ m ∧ 3 * m ≤ 4 * aux_sym_10891 (aux_sym_6783 m) := by
  unfold aux_sym_10891 aux_sym_6783
  omega

private theorem log_lt_lem_24 {m : ℕ} (hm : 12 ≤ m) : 1 < Real.log (aux_sym_10891 (aux_sym_6783 m)) := by
  have h12 : (12 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m) := by exact_mod_cast (aux_le_lem_9573 hm).1
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

private theorem aux_le_lem_3157 {m : ℕ} (hm : 12 ≤ m) : 1 ≤ logDef_8 (aux_sym_6783 m) := by
  unfold logDef_8
  linarith [log_lt_lem_24 hm]

private theorem aux_le_lem_7983 {m : ℕ} (hm : 12 ≤ m) : 0 ≤ auxDef_385 m := by
  unfold auxDef_385
  have := aux_le_lem_3157 hm
  positivity

private theorem aux_le_lem_7400 (B₁ : ℕ) (c μ : ℝ) (hB : 1 ≤ aux_sym_10891 B₁) :
    aux_sym_217 B₁ c μ ≤ aux_sym_10891 B₁ := by
  unfold aux_sym_217 aux_sym_10931
  refine max_le hB ?_
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

private theorem finset_sum_eq_lem_54 (f : ℕ → ℝ) (A : ℕ) :
    ∑ a ∈ Finset.range A, f (a + 1) = ∑ a ∈ Finset.Icc 1 A, f a := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

private theorem aux_le_lem_5549 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ aux_sym_6783 m := by
  unfold aux_sym_6783; omega

private theorem aux_le_lem_2158 {m : ℕ} (hm : 12 ≤ m) :
    (2 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m) ∧ (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by
  have h1 : 2 ≤ aux_sym_10891 (aux_sym_6783 m) := by unfold aux_sym_10891 aux_sym_6783; omega
  have h2 : aux_sym_10891 (aux_sym_6783 m) ≤ m := by unfold aux_sym_10891 aux_sym_6783; omega
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem aux_lt_lem_491 {m : ℕ} (hm : 12 ≤ m) : 1 < logDef_8 (aux_sym_6783 m) := by
  unfold logDef_8
  have h2 := (aux_le_lem_2158 hm).1
  have hl : Real.log 2 ≤ Real.log (aux_sym_10891 (aux_sym_6783 m)) := Real.log_le_log (by norm_num) h2
  have := Real.log_two_gt_d9
  linarith

private theorem aux_lem_28301 (g : aux_sym_6503) {x : ℝ} {i j : ℕ} (hij : i < j) (hi : x ∈ g.aux_sym_2084 i)
    (hj : x ∈ g.aux_sym_2084 j) : False := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi hj
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) g.fld_2681.le
  have h2 : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) g.fld_2271.le
  linarith [hi.2, hj.1]

private theorem finset_indicator_le_lem (g : aux_sym_6503) {x C : ℝ} (hC : 0 ≤ C) (S : ℕ → ℝ)
    (hS : ∀ i < g.K, x ∈ g.aux_sym_2084 i → S i ≤ C) :
    ∑ i ∈ Finset.range g.K, S i * (g.aux_sym_2084 i).indicator 1 x ≤ C := by
  by_cases hex : ∃ i ∈ Finset.range g.K, x ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hx⟩ := hex
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact hS i (Finset.mem_range.1 hi) hx
    · intro j _ hji
      have hxj : x ∉ g.aux_sym_2084 j := by
        intro hxj
        rcases lt_or_gt_of_ne hji with h' | h'
        · exact aux_lem_28301 g h' hxj hx
        · exact aux_lem_28301 g h' hx hxj
      rw [Set.indicator_of_notMem hxj, mul_zero]
  · push Not at hex
    rw [Finset.sum_eq_zero]
    · exact hC
    · intro i hi
      rw [Set.indicator_of_notMem (hex i hi), mul_zero]

variable {g : aux_sym_6503} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA aux_sym_6470 : ℕ → ℕ} (h : ExpStruct4 g L m A k wd r iA aux_sym_6470)
include h

theorem log_le_lem_844 : (m : ℝ) / (2000 * Real.log m) ≤ auxDef_385 m ∧ auxDef_385 m ≤ m := by
  have hm := h.m_ge
  obtain ⟨h12, hle, aux_sym_4030⟩ := aux_le_lem_9573 hm
  have h_step_45684 : (12 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m) := by exact_mod_cast h12
  have h_step_52881 : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ m := by exact_mod_cast hle
  have h_step_41647 : 3 * (m : ℝ) ≤ 4 * aux_sym_10891 (aux_sym_6783 m) := by exact_mod_cast aux_sym_4030
  have aux_sym_9303 := log_lt_lem_24 hm
  have h_step_36174 : Real.log (aux_sym_10891 (aux_sym_6783 m)) ≤ Real.log m := Real.log_le_log (by linarith) h_step_52881
  have hm0 : (0 : ℝ) < m := by linarith
  unfold auxDef_385 logDef_8
  constructor
  · have h_step_27957 : 0 < Real.log m := by linarith
    rw [div_le_div_iff₀ (by positivity)  (by positivity)]
    have h1 : (m : ℝ) * (96 * (6 * Real.log (aux_sym_10891 (aux_sym_6783 m)))) ≤
        m * (96 * (6 * Real.log m)) :=   by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h_step_41647 (by linarith : (0 : ℝ) ≤ Real.log m)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem finset_sum_le_lem_98 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.auxDef_4211 L ≤ μ) :
    A * auxDef_385 m * auxDef_2503 (μ / wd) - 100 * A ≤
      ∑ a ∈ Finset.range A, auxDef_2757 m A wd (r α) a (r α * μ) := by
  have hm := h.m_ge
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast h.aux_sym_8143
  have h_step_52638 : (m : ℝ) ≤ A := by exact_mod_cast h.fld_2690
  have h_step_40688 := h.aux_sym_6118
  have hr := h.aux_sym_1025 α hα
  have hr0 : r α ≠ 0 := by have := hr.1; intro h0; rw [h0] at this; norm_num at this
  have hj : 0 < g.auxDef_4211 L := by
    unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36; exact mul_pos g.fld_2271 (Real.exp_pos _)
  have hy : 0 < μ / wd := div_pos (by linarith) h_step_40688
  have hB := aux_le_lem_5549 hm
  have hM := aux_le_lem_2158 hm
  have h_step_54887 := aux_lt_lem_491 hm
  have h_step_53560 := finset_sum_le_lem_26 (B₁ := aux_sym_6783 m) (A := A) hB (by have := h.aux_sym_8143; omega) hy
  set M : ℝ := (aux_sym_10891 (aux_sym_6783 m) : ℝ) with h_step_20107
  set Ω : ℝ := logDef_8 (aux_sym_6783 m) with h_step_54041
  set G : ℝ := auxDef_2503 (μ / wd) with h_step_15761
  have h_step_12338 : ∀ a, auxDef_2757 m A wd (r α) a (r α * μ) =
      depth (aux_sym_10891 (aux_sym_6783 m)) (auxDef_1323 (aux_sym_6783 m) A (a + 1)) (μ / wd) / (μ / wd) := by
    intro a
    unfold auxDef_2757
    rw [mul_div_mul_left μ wd hr0]
  simp_rw [h_step_12338]
  rw [finset_sum_eq_lem_54 (fun a => depth (aux_sym_10891 (aux_sym_6783 m)) (auxDef_1323 (aux_sym_6783 m) A a) (μ / wd) / (μ / wd)) A]
  set S : ℝ := ∑ a ∈ Finset.Icc 1 A,
    depth (aux_sym_10891 (aux_sym_6783 m)) (auxDef_1323 (aux_sym_6783 m) A a) (μ / wd) / (μ / wd) with h_step_38171
  have aux_sym_2099 : (1 + M * Ω / A) * min 1 (1 / (μ / wd)) ≤ 1 + M * Ω / A :=
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have h1 : M / 96 * G - (1 + M * Ω / A) ≤ Ω / A * S := by
    have := (abs_le.mp (h_step_53560.trans aux_sym_2099)).1
    linarith
  have h_step_16064 : 0 < Ω := by linarith
  have h_step_37854 : (0 : ℝ) < A := by linarith
  have h_step_32257 : (A : ℝ) / Ω ≤ A := div_le_self h_step_37854.le h_step_54887.le
  have key : (A : ℝ) * (M / (96 * Ω)) * G - A / Ω - M = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := by
    field_simp
    ring
  have aux_sym_4295 : S = (A / Ω) * (Ω / A * S) := by field_simp
  have hk : auxDef_385 m = M / (96 * Ω) := rfl
  rw [hk]
  calc (A : ℝ) * (M / (96 * Ω)) * G - 100 * A ≤ A * (M / (96 * Ω)) * G - A / Ω - M := by linarith
    _ = (A / Ω) * (M / 96 * G - (1 + M * Ω / A)) := key
    _ ≤ (A / Ω) * (Ω / A * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = S := aux_sym_4295.symm

theorem finset_sum_le_lem_37 {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : 2 * g.auxDef_4211 L ≤ μ) :
    ∑ a ∈ Finset.range A, (auxDef_5223 h α a hα).finsetIndicatorSumDef (r α * μ) ≤
      A * auxDef_385 m * auxDef_2503 (μ / wd) + 100 * A := by
  classical
  set B₁ := aux_sym_6783 m with h_step_20692
  have hm := h.m_ge
  have hB₁ : 2 ≤ B₁ := by simp only [h_step_20692, aux_sym_6783]; omega
  have hmw : aux_sym_10891 B₁ ≤ m := by simp only [h_step_20692, aux_sym_6783, aux_sym_10891]; omega
  have h_step_5790 : 12 ≤ aux_sym_10891 B₁ := by simp only [h_step_20692, aux_sym_6783, aux_sym_10891]; omega
  have h_step_4910 : aux_sym_10891 B₁ ≤ A := hmw.trans h.fld_2690
  have h_step_12600 : 1 ≤ logDef_8 B₁ := by
    unfold logDef_8
    have h12 : (12 : ℝ) ≤ aux_sym_10891 B₁ := by exact_mod_cast h_step_5790
    have he : Real.exp 1 ≤ aux_sym_10891 B₁ := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  have h_step_54887 : 0 < logDef_8 B₁ := by linarith
  have hr := h.aux_sym_1025 α hα
  have h_step_54435 : 0 < r α := by linarith [hr.1]
  have hβ := g.fld_2271
  have hη := g.fld_2681
  have aux_sym_1391 : g.β ≤ g.auxDef_4211 L := by
    unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36
    have : 1 ≤ Real.exp (L * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le)
    nlinarith
  have h_step_40290 : 0 < μ := by linarith
  have hxj : g.auxDef_4211 L < r α * μ := by nlinarith [hr.1]
  have h_step_18680 : ¬ r α * μ ≤ g.β := by linarith
  have h_step_37854 : (0 : ℝ) < A := by exact_mod_cast h.aux_sym_8143
  have h_step_40688 := h.aux_sym_6118
  have hypos : 0 < μ / wd := div_pos h_step_40290 h_step_40688
  have h_step_41509 : 0 ≤ auxDef_2503 (μ / wd) := aux_le_lem_8137 hypos
  have aux_sym_4670 : auxDef_2503 (μ / wd) ≤ 4 := aux_le_lem_7961 hypos
  have h_step_12747 : (0 : ℝ) ≤ aux_sym_10891 B₁ := Nat.cast_nonneg _
  have h_step_27772 : auxDef_385 m = aux_sym_10891 B₁ / (96 * logDef_8 B₁) := rfl
  have h_step_18868 : 0 ≤ auxDef_385 m := by rw [h_step_27772]; positivity
  have h_step_24126 : auxDef_385 m ≤ m / 96 := by
    rw [h_step_27772]
    have h_step_46451 : (aux_sym_10891 B₁ : ℝ) ≤ m := by exact_mod_cast hmw
    calc (aux_sym_10891 B₁ : ℝ) / (96 * logDef_8 B₁) ≤ aux_sym_10891 B₁ / 96 :=
          div_le_div_of_nonneg_left h_step_12747 (by norm_num) (by linarith)
      _ ≤ m / 96 := by linarith
  have aux_sym_9176 : 0 ≤ A * auxDef_385 m * auxDef_2503 (μ / wd) + 100 * A := by positivity
  simp only [AuxStruct14.finsetIndicatorSumDef, h_step_18680, ↓reduceIte]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  refine finset_indicator_le_lem g aux_sym_9176 _ ?_
  intro i _ hxi
  have h_step_44406 := hxi
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at h_step_44406
  have h_step_26368 : L ≤ i := by
    by_contra hc
    push Not at hc
    have h1 : ((i : ℝ) + 1) * g.η ≤ L * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc) hη.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) hβ.le
    unfold aux_sym_6503.auxDef_4211 aux_sym_6503.expDef_36 at hxj
    linarith [h_step_44406.2]
  have hft : ∀ a, ((auxDef_5223 h α a hα).aux_sym_8806 i : ℝ) = aux_sym_7386 g L m A k wd (r α) (aux_sym_6470 α) a i :=
    fun a => rfl
  simp only [hft, aux_sym_7386, not_lt.2 h_step_26368, ↓reduceIte, ← h_step_20692]
  by_cases aux_sym_6565 : i < aux_sym_6470 α
  · simp only [aux_sym_6565, ↓reduceIte]
    set yi := g.β * Real.exp (i * g.η) / (r α * wd) with hyi
    have hrw : 0 < r α * wd := mul_pos h_step_54435 h_step_40688
    have h_step_29650 : 0 < yi := div_pos (mul_pos hβ (Real.exp_pos _)) hrw
    have aux_sym_4921 : μ / wd = r α * μ / (r α * wd) := (mul_div_mul_left μ wd h_step_54435.ne').symm
    have h_step_38923 : yi ≤ μ / wd := by
      rw [aux_sym_4921]; exact div_le_div_of_nonneg_right h_step_44406.1.le hrw.le
    have aux_sym_2936 : μ / wd ≤ Real.exp g.η * yi := by
      rw [aux_sym_4921, hyi, mul_div_assoc', ← mul_assoc, mul_comm (Real.exp g.η) g.β, mul_assoc, ← Real.exp_add]
      apply div_le_div_of_nonneg_right _ hrw.le
      have : (i : ℝ) * g.η + g.η = ((i : ℝ) + 1) * g.η := by ring
      rw [add_comm, this]; exact h_step_44406.2
    have hmono := aux_mono_lem_52 h_step_38923
    simp only at hmono
    have h_step_28050 : auxDef_2503 yi ≤ Real.exp g.η * auxDef_2503 (μ / wd) := by
      have h3 : μ / wd * auxDef_2503 (μ / wd) ≤ Real.exp g.η * yi * auxDef_2503 (μ / wd) :=
        mul_le_mul_of_nonneg_right aux_sym_2936 h_step_41509
      have h4 : yi * auxDef_2503 yi ≤ yi * (Real.exp g.η * auxDef_2503 (μ / wd)) := by nlinarith
      exact le_of_mul_le_mul_left h4 h_step_29650
    have aux_sym_4200 : Real.exp g.η - 1 ≤ 2 * g.η := by
      have := Real.abs_exp_sub_one_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.fld_1681])
      rw [abs_of_pos hη] at this
      exact (le_abs_self _).trans this
    have h_step_12418 : auxDef_2503 yi ≤ auxDef_2503 (μ / wd) + 8 * g.η := by
      have : (Real.exp g.η - 1) * auxDef_2503 (μ / wd) ≤ (2 * g.η) * 4 :=
        mul_le_mul aux_sym_4200 aux_sym_4670 h_step_41509 (by linarith)
      nlinarith
    rw [finset_sum_eq_lem_54 (fun a => (aux_sym_217 B₁ (auxDef_1323 B₁ A a) yi : ℝ)) A]
    have hk := (abs_le.1 (finset_sum_le_lem_50 hB₁ h_step_4910 h_step_29650)).2
    set S := ∑ a ∈ Finset.Icc 1 A, (aux_sym_217 B₁ (auxDef_1323 B₁ A a) yi : ℝ) with hS
    have hS1 : S ≤ A / logDef_8 B₁ *
        (aux_sym_10891 B₁ / 96 * auxDef_2503 yi + 7 * logDef_8 B₁ + 1) := by
      have e : S = A / logDef_8 B₁ * (logDef_8 B₁ / A * S) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : A / logDef_8 B₁ * (aux_sym_10891 B₁ / 96 * auxDef_2503 yi + 7 * logDef_8 B₁ + 1) =
        A * auxDef_385 m * auxDef_2503 yi + 7 * A + A / logDef_8 B₁ := by
      rw [h_step_27772]; field_simp
    have e2 : (A : ℝ) / logDef_8 B₁ ≤ A := div_le_self h_step_37854.le h_step_12600
    have aux_sym_755 : auxDef_385 m * (8 * g.η) ≤ 1 := by
      have := h.fld_1439
      calc auxDef_385 m * (8 * g.η) ≤ m / 96 * (8 * g.η) :=
            mul_le_mul_of_nonneg_right h_step_24126 (by linarith)
        _ ≤ 1 := by nlinarith
    have aux_sym_6595 : A * auxDef_385 m * auxDef_2503 yi ≤
        A * auxDef_385 m * auxDef_2503 (μ / wd) + A * (auxDef_385 m * (8 * g.η)) := by
      have := mul_le_mul_of_nonneg_left h_step_12418 (mul_nonneg h_step_37854.le h_step_18868)
      linarith
    have aux_sym_8197 : A * (auxDef_385 m * (8 * g.η)) ≤ A * 1 := mul_le_mul_of_nonneg_left aux_sym_755 h_step_37854.le
    linarith
  · simp only [aux_sym_6565, ↓reduceIte, Nat.cast_zero, Finset.sum_const_zero]
    exact aux_sym_9176

theorem finset_sum_le_lem_104 : ∑ a ∈ Finset.range A, (auxDef_1915 m A k a : ℝ) ≤ 4 * A * auxDef_385 m + 100 * A := by
  have hm := h.m_ge
  obtain ⟨h12, hle, -⟩ := aux_le_lem_9573 hm
  have hB : 2 ≤ aux_sym_6783 m := by unfold aux_sym_6783; omega
  have h_step_40153 : aux_sym_10891 (aux_sym_6783 m) ≤ A := hle.trans h.fld_2690
  have h_step_32794 : (aux_sym_10891 (aux_sym_6783 m) : ℝ) ≤ A := by exact_mod_cast h_step_40153
  have h_step_54887 := aux_le_lem_3157 hm
  have hκ := aux_le_lem_7983 hm
  have h_step_37854 : (0 : ℝ) < A := by exact_mod_cast h.aux_sym_8143
  have hk : (0 : ℝ) < k := by exact_mod_cast h.k_pos
  set μs : ℝ := 1 / (2 * (k : ℝ)) with h_step_28742
  have hμs : 0 < μs := by positivity
  set f : ℕ → ℝ := fun a => (aux_sym_217 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A a) μs : ℝ) with hf
  have hsplit : ∑ a ∈ Finset.range A, (auxDef_1915 m A k a : ℝ) ≤ f 0 + ∑ a ∈ Finset.Icc 1 A, f a := by
    have hsub : Finset.range A ⊆ insert 0 (Finset.Icc 1 A) := by
      intro a ha
      simp only [Finset.mem_range] at ha
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    calc ∑ a ∈ Finset.range A, (auxDef_1915 m A k a : ℝ) = ∑ a ∈ Finset.range A, f a := by
          simp only [hf, auxDef_1915, h_step_28742]
      _ ≤ ∑ a ∈ insert 0 (Finset.Icc 1 A), f a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = f 0 + ∑ a ∈ Finset.Icc 1 A, f a := Finset.sum_insert (by simp)
  have aux_sym_706 : f 0 ≤ A := by
    have := aux_le_lem_7400 (aux_sym_6783 m) (auxDef_1323 (aux_sym_6783 m) A 0) μs (by omega)
    have h' : (f 0 : ℝ) ≤ aux_sym_10891 (aux_sym_6783 m) := by simp only [hf]; exact_mod_cast this
    linarith
  have key := finset_sum_le_lem_50 hB h_step_40153 hμs
  have hG := aux_le_lem_7961 hμs
  set S := ∑ a ∈ Finset.Icc 1 A, f a with hS
  set Ω := logDef_8 (aux_sym_6783 m) with h_step_54041
  have h_step_16064 : 0 < Ω := by linarith
  have h_step_17066 : Ω / A * S ≤ aux_sym_10891 (aux_sym_6783 m) / 96 * auxDef_2503 μs + 7 * Ω + 1 := by
    have := (abs_le.mp key).2
    simp only [hS, hf]
    linarith
  have h_step_49971 : S ≤ A * auxDef_385 m * auxDef_2503 μs + 7 * A + A / Ω := by
    have e1 : S = A / Ω * (Ω / A * S) := by field_simp
    have e2 : A / Ω * (aux_sym_10891 (aux_sym_6783 m) / 96 * auxDef_2503 μs + 7 * Ω + 1) =
        A * auxDef_385 m * auxDef_2503 μs + 7 * A + A / Ω := by
      unfold auxDef_385
      rw [← h_step_54041]
      field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left h_step_17066 (by positivity)
  have h_step_32257 : (A : ℝ) / Ω ≤ A := div_le_self h_step_37854.le h_step_54887
  have h_step_52158 : (A : ℝ) * auxDef_385 m * auxDef_2503 μs ≤ A * auxDef_385 m * 4 :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  linarith

end aux_sym_9833
