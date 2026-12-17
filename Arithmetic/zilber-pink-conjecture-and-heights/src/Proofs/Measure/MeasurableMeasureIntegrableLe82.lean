module

public import Proofs.Measure.MeasureZmodPrime181
public import Proofs.Measure.MeasurableMeasureIntegrable164

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs4172
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a c : ℕ → ℝ → ℝ≥0}

omit [Fact (Nat.Prime p)] in
private theorem nnreal_card_le_lem_5 (hk : 1 ≤ N.card) (m : ℕ) (μ : ℝ) :
    (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ - c m μ : ℝ≥0) : ℝ) := by
  unfold zmodNnrealFinsetDef_13
  simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
  set D : ℝ := ((a m μ - c m μ : ℝ≥0) : ℝ) with hD
  have hD0 : 0 ≤ D := NNReal.coe_nonneg _
  have aux_sym_6142 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have aux_sym_7472 : N.card * (2 * min D μ - D) - 2 * μ ≤ N.card * D := by
    rcases le_or_gt 0 μ with h | h
    · have : 2 * min D μ - D ≤ D := by have := min_le_left D μ; linarith
      nlinarith
    · have hm : min D μ = μ := min_eq_right (by linarith)
      rw [hm]
      have h1 : (1 : ℝ) ≤ N.card := by exact_mod_cast hk
      nlinarith
  rcases le_total 0 (N.card * (2 * min D μ - D) - 2 * μ) with h | h
  · rw [Real.coe_toNNReal _ h]; exact aux_sym_7472
  · rw [Real.toNNReal_of_nonpos h]; simp only [NNReal.coe_zero]; positivity

omit [Fact (Nat.Prime p)] in
private theorem aux_lem_27505 (hk : 3 ≤ N.card) {aux_sym_1872 lo hi : ℝ} (m : ℕ) (μ : ℝ) (aux_sym_6184 : (a m μ : ℝ) ≤ aux_sym_1872)
    (hca : c m μ ≤ a m μ)
    (aux_sym_3898 : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) :
    N.card * lo * (a m μ : ℝ) - aux_sym_1872 ^ 2 ≤
      lo * ((((∑ _v ∈ N, (a m μ + c m μ)) - zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ) / 2 : ℝ≥0) : ℝ) +
        (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ) * ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) := by
  have aux_sym_6640 : 1 ≤ N.card := by omega
  have h_step_20869 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_step_17122 : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca
  have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
  have hsum : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) = N.card * ((a m μ : ℝ) + c m μ) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  by_cases hd : (a m μ : ℝ) - c m μ = 0
  · have hac : a m μ = c m μ := by
      have : (a m μ : ℝ) = c m μ := by linarith
      exact_mod_cast this
    have hG : zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ = 0 := by
      have h := nnreal_card_le_lem_5 (N := N) (a := a) (c := c) aux_sym_6640 m μ
      rw [hac, tsub_self, NNReal.coe_zero, mul_zero] at h
      exact_mod_cast le_antisymm h (NNReal.coe_nonneg _)
    rw [hG, tsub_zero, NNReal.coe_zero, zero_mul, add_zero, NNReal.coe_div, hsum, hac]
    have hB : 0 ≤ aux_sym_1872 ^ 2 := sq_nonneg _
    norm_num
    nlinarith
  · obtain ⟨⟨h_step_32383, h_step_27654⟩, aux_sym_1538, aux_sym_5488⟩ := aux_sym_3898 hd
    have hμ0 : 0 < μ := lt_of_lt_of_le hlo h_step_32383
    set D : ℝ := (a m μ : ℝ) - c m μ with hD
    have h_step_3241 : ((a m μ - c m μ : ℝ≥0) : ℝ) = D := NNReal.coe_sub hca
    have h_step_19852 : 2 * μ ≤ N.card * D := by
      have h_step_17142 : (0 : ℝ) < N.card := by linarith
      rw [div_le_iff₀ h_step_17142] at aux_sym_1538
      linarith
    have hG : (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ) = N.card * D - 2 * μ := by
      unfold zmodNnrealFinsetDef_13
      simp only [Pi.sub_apply, Finset.sum_const, nsmul_eq_mul]
      rw [h_step_3241, min_eq_left aux_sym_5488]
      rw [Real.coe_toNNReal _ (by nlinarith)]
      ring
    have h_step_51441 : zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ ≤ ∑ _v ∈ N, (a m μ + c m μ) := by
      rw [← NNReal.coe_le_coe, hG, hsum]
      nlinarith
    have aux_sym_2099 : ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) = lo := by
      rw [min_eq_left (Real.toNNReal_le_toNNReal h_step_32383), Real.coe_toNNReal _ hlo.le]
    rw [aux_sym_2099, NNReal.coe_div, NNReal.coe_sub h_step_51441, hG, hsum]
    norm_num
    have h_step_50404 : lo * μ ≤ aux_sym_1872 ^ 2 := by nlinarith
    nlinarith

private theorem measurable_lem_90 : MeasurableSet (aux_decl_165 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (aux_lem_31020 (p := p)).1.1

private theorem integrable_lem_31 {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ} (hfb : ∀ μ, (f μ : ℝ) ≤ B) :
    Integrable (fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ)) (measureEnnrealDef p) := by
  have := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  have hm : Measurable fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ) := (hf.indicator measurable_lem_90).coe_nnreal_real
  refine Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall fun μ => ?_)
  have h0 : (0 : ℝ) ≤ aux_sym_9833.aux_sym_23 p f μ := NNReal.coe_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact hfb μ
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero]
    exact (NNReal.coe_nonneg _).trans (hfb μ)

private theorem integrable_of_measurable_nnreal_lem_7 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B C : ℝ}
    (hfb : ∀ μ, (f μ : ℝ) ≤ B) (hgb : ∀ μ, (g μ : ℝ) ≤ C) :
    Integrable (fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p g μ) (measureEnnrealDef p) := by
  have := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  have hm : Measurable fun μ => (aux_sym_9833.aux_sym_23 p f μ : ℝ) * aux_sym_9833.aux_sym_23 p g μ :=
    ((hf.indicator measurable_lem_90).coe_nnreal_real).mul ((hg.indicator measurable_lem_90).coe_nnreal_real)
  have hB : 0 ≤ B := (NNReal.coe_nonneg _).trans (hfb 0)
  have hC : 0 ≤ C := (NNReal.coe_nonneg _).trans (hgb 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (B * C) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (aux_sym_9833.aux_sym_23 p f μ : ℝ) ≤ B := by
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact hfb μ
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, hB]
  have h2 : (aux_sym_9833.aux_sym_23 p g μ : ℝ) ≤ C := by
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact hgb μ
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, hC]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) hB

omit [Fact (Nat.Prime p)] in
private theorem measurable_lem_50 (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m) := by
  unfold zmodNnrealFinsetDef_13
  simp only [Pi.sub_apply]
  have hd : Measurable fun μ => ((a m μ - c m μ : ℝ≥0) : ℝ) := ((ha m).sub (hc m)).coe_nnreal_real
  fun_prop

omit [Fact (Nat.Prime p)] in
private theorem measurable_sum_mem_lem (ha : ∀ m, Measurable (a m)) (hc : ∀ m, Measurable (c m)) (m : ℕ) :
    Measurable fun μ => ((∑ _v ∈ N, (a m μ + c m μ)) - zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ) / 2 := by
  have hg := measurable_lem_50 (N := N) ha hc m
  have hs : Measurable fun μ => ∑ _v ∈ N, (a m μ + c m μ) :=
    Finset.measurable_sum N fun _ _ => (ha m).add (hc m)
  exact (hs.sub hg).div_const _

private theorem aux_le_lem_2981 (aux_sym_10627 : ∀ m, Measurable (a m)) (aux_sym_2239 : ∀ m, Measurable (c m)) (hk : 3 ≤ N.card)
    {aux_sym_1872 lo hi : ℝ} (aux_sym_6184 : ∀ m μ, (a m μ : ℝ) ≤ aux_sym_1872) (hca : ∀ m μ, c m μ ≤ a m μ)
    (aux_sym_3898 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) (m : ℕ) :
    N.card * lo * integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (a m)) - aux_sym_1872 ^ 2 * Real.log p ≤
      lo * integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c) m)) +
        integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m)) (aux_sym_9833.aux_sym_23 p fun μ => min lo.toNNReal μ.toNNReal) := by
  have := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  have aux_sym_6640 : 1 ≤ N.card := by omega
  have h_step_20869 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have h_step_19939 : 0 ≤ aux_sym_1872 := (NNReal.coe_nonneg _).trans (aux_sym_6184 0 0)
  have hG : ∀ μ, (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * aux_sym_1872 := fun μ => by
    refine (nnreal_card_le_lem_5 aux_sym_6640 m μ).trans (mul_le_mul_of_nonneg_left ?_ h_step_20869)
    rw [NNReal.coe_sub (hca m μ)]
    have := NNReal.coe_nonneg (c m μ)
    linarith [aux_sym_6184 m μ]
  have hS : ∀ μ, (zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c) m μ : ℝ) ≤ N.card * (2 * aux_sym_1872) := fun μ => by
    unfold zmodNnrealFinsetDef_26
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
      rw [NNReal.coe_div]
      have h1 : ((∑ _v ∈ N, (a m μ + c m μ)) - zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) ≤
          ∑ _v ∈ N, (a m μ + c m μ) := tsub_le_self
      have h2 : ((∑ _v ∈ N, (a m μ + c m μ) : ℝ≥0) : ℝ) ≤ N.card * (2 * aux_sym_1872) := by
        simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add]
        have := aux_sym_6184 m μ
        have : (c m μ : ℝ) ≤ a m μ := by exact_mod_cast hca m μ
        nlinarith
      have h3 : (((∑ _v ∈ N, (a m μ + c m μ)) - zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ : ℝ≥0) : ℝ) ≤
          N.card * (2 * aux_sym_1872) := (NNReal.coe_le_coe.2 h1).trans h2
      have h4 := NNReal.coe_nonneg ((∑ _v ∈ N, (a m μ + c m μ)) - zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m μ)
      rw [NNReal.coe_ofNat]
      linarith
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero]; positivity
  have hM : ∀ μ : ℝ, ((min lo.toNNReal μ.toNNReal : ℝ≥0) : ℝ) ≤ lo := fun μ => by
    have := NNReal.coe_le_coe.2 (min_le_left lo.toNNReal μ.toNNReal)
    rwa [Real.coe_toNNReal _ hlo.le] at this
  have h_step_19773 : Measurable (zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c) m) :=
    (measurable_sum_mem_lem (N := N) aux_sym_10627 aux_sym_2239 m).indicator measurable_lem_90
  have hmM : Measurable fun μ : ℝ => min lo.toNNReal μ.toNNReal := by fun_prop
  have aux_sym_7635 := integrable_lem_31 (p := p) (aux_sym_10627 m) (aux_sym_6184 m)
  have aux_sym_4725 := integrable_lem_31 (p := p) h_step_19773 hS
  have aux_sym_5959 := integrable_of_measurable_nnreal_lem_7 (p := p) (measurable_lem_50 (N := N) aux_sym_10627 aux_sym_2239 m) hmM hG hM
  have hconst : ∫ _μ, aux_sym_1872 ^ 2 ∂measureEnnrealDef p = aux_sym_1872 ^ 2 * Real.log p := by
    simp only [integral_const, smul_eq_mul, aux_sym_9833.AuxNs257.log_eq_lem_102]
    ring
  unfold integralPrimeNnrealDef_3 integralPrimeNnrealDef
  calc N.card * lo * ∫ μ, (aux_sym_9833.aux_sym_23 p (a m) μ : ℝ) ∂measureEnnrealDef p - aux_sym_1872 ^ 2 * Real.log p
      = ∫ μ, (N.card * lo * (aux_sym_9833.aux_sym_23 p (a m) μ : ℝ) - aux_sym_1872 ^ 2) ∂measureEnnrealDef p := by
        rw [integral_sub (aux_sym_7635.const_mul _) (integrable_const _), integral_const_mul, hconst]
    _ ≤ ∫ μ, (lo * (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c) m) μ : ℝ) +
          (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
            aux_sym_9833.aux_sym_23 p (fun μ => min lo.toNNReal μ.toNNReal) μ) ∂measureEnnrealDef p := by
        refine integral_mono ((aux_sym_7635.const_mul _).sub (integrable_const _)) ((aux_sym_4725.const_mul _).add aux_sym_5959) fun μ => ?_
        by_cases hμ : μ ∈ aux_decl_165 p
        · simp only [zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
          exact aux_lem_27505 hk m μ (aux_sym_6184 m μ) (hca m μ) (aux_sym_3898 m μ) hlo hlh hhi
        · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero, mul_zero, add_zero]
          nlinarith [sq_nonneg aux_sym_1872]
    _ = _ := by rw [integral_add (aux_sym_4725.const_mul _) aux_sym_5959, integral_const_mul]

private theorem le_of_nnreal_lem_204 {f : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p f) ≤ B * Real.log p := by
  have := aux_sym_9833.AuxNs257.aux_lem_18775 (p := p)
  have hc : ∫ _μ, B ∂measureEnnrealDef p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, aux_sym_9833.AuxNs257.log_eq_lem_102]
    ring
  unfold integralPrimeNnrealDef_3
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]; exact hf μ
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, hB]

theorem finset_card_le_of_log_lem_5 {n : ℕ} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {T aux_sym_1872 lo hi : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (aux_sym_6184 : ∀ m μ, (a m μ : ℝ) ≤ aux_sym_1872)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hk : 3 ≤ N.card)
    (aux_sym_3898 : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ aux_sym_1872) :
    N.card * lo * aux_sym_127 p n a - 10 * aux_sym_1872 ^ 2 * T ≤
      (lo.toNNReal : ℝ) * aux_sym_127 p n (zmodNnrealFinsetDef_26 N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m))
          (aux_sym_9833.aux_sym_23 p fun μ => min lo.toNNReal μ.toNNReal) -
        3 * (lo.toNNReal : ℝ) * zmodPrimeNnrealDef_3 p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have aux_sym_6640 : 1 ≤ N.card := by omega
  have h_step_20869 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_step_19939 : 0 ≤ aux_sym_1872 := (NNReal.coe_nonneg _).trans (aux_sym_6184 0 0)
  have aux_sym_5417 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [Real.coe_toNNReal _ hlo.le]
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range n) =>
    aux_le_lem_2981 (N := N) (p := p) ha.1 hc.1 hk aux_sym_6184 hca aux_sym_3898 hlo hlh hhi m
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have h_step_42243 : aux_sym_127 p n a = ∑ i ∈ Finset.range n, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (a i)) := rfl
  have h_step_52326 : aux_sym_127 p n (zmodNnrealFinsetDef_26 N (fun _ => a) fun _ => c) =
      ∑ i ∈ Finset.range n, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c) i)) := rfl
  have aux_sym_9303 : (n : ℝ) * (aux_sym_1872 ^ 2 * Real.log p) ≤ aux_sym_1872 ^ 2 * T := by nlinarith [sq_nonneg aux_sym_1872]
  have h_step_56129 : zmodPrimeNnrealDef_3 p n N (fun _ => a) (fun _ => c) ≤ N.card * aux_sym_1872 * T := by
    unfold zmodPrimeNnrealDef_3
    calc ∑ m ∈ Finset.range n, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_13 N ((fun _ => a) - fun _ => c) m))
        ≤ ∑ _m ∈ Finset.range n, N.card * aux_sym_1872 * Real.log p := Finset.sum_le_sum fun m _ =>
          le_of_nnreal_lem_204 (by positivity) fun μ => (nnreal_card_le_lem_5 aux_sym_6640 m μ).trans (by
            rw [NNReal.coe_sub (hca m μ)]
            have := NNReal.coe_nonneg (c m μ)
            nlinarith [aux_sym_6184 m μ])
      _ = N.card * aux_sym_1872 * (n * Real.log p) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ N.card * aux_sym_1872 * T := by gcongr
  have hL2 : 3 * lo * zmodPrimeNnrealDef_3 p n N (fun _ => a) (fun _ => c) / (N.card - 2) ≤ 9 * aux_sym_1872 ^ 2 * T := by
    have aux_sym_969 : (0 : ℝ) < N.card - 2 := by linarith
    rw [div_le_iff₀ aux_sym_969]
    have h1 : 3 * lo * zmodPrimeNnrealDef_3 p n N (fun _ => a) (fun _ => c) ≤ 3 * lo * (N.card * aux_sym_1872 * T) := by
      gcongr
    have h2 : lo * N.card ≤ 3 * aux_sym_1872 * (N.card - 2) := by nlinarith
    have h_step_34827 : 0 ≤ aux_sym_1872 * T := by positivity
    nlinarith
  have hC : ∑ x ∈ Finset.range n, lo * integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N (fun _ => a) (fun _ => c) x)) =
      lo * aux_sym_127 p n (zmodNnrealFinsetDef_26 N (fun _ => a) fun _ => c) := by rw [h_step_52326, Finset.mul_sum]
  rw [hC, ← h_step_42243] at hsum
  linarith

end aux_sym_9833.AuxNs4172
