module
public import Proofs.Topology.ZmodFilterExp
public import Proofs.Measure.MeasureZmodFilter25

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.Filter aux_sym_10207.AuxNs77 aux_sym_10207.aux_sym_142 aux_sym_10207.AuxNs259

variable {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (kl aux_sym_2565 : ℕ)

private theorem log_iff_lem_2 {i : ℕ} {μ : ℝ} :
    μ ∈ (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).aux_sym_2084 i ↔ 0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 + kl = i := by
  have e1 : h * Real.exp (-(kl * η)) * Real.exp (i * η) = h * Real.exp (((i : ℝ) - kl) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have e2 : h * Real.exp (-(kl * η)) * Real.exp ((i + 1) * η) = h * Real.exp (((i : ℝ) - kl + 1) * η) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [aux_sym_6503.aux_sym_2084, expDef_50, Set.mem_Ioc, e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ : 0 < μ := lt_trans (by positivity) h1
    refine ⟨hμ, ?_⟩
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 : ((i : ℝ) - kl) * η < Real.log (μ / h) := by
      rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
      linarith
    have aux_sym_1247 : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η := by
      rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
      linarith
    have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor
      · rw [lt_div_iff₀ hη]
        linarith
      · rw [div_le_iff₀ hη]
        linarith
    omega
  · rintro ⟨hμ, hc⟩
    have hc' : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) - kl + 1 := by omega
    rw [Int.ceil_eq_iff] at hc'
    push_cast at hc'
    obtain ⟨c1, c2⟩ := hc'
    rw [lt_div_iff₀ hη] at c1
    rw [div_le_iff₀ hη] at c2
    have hq : 0 < μ / h := div_pos hμ hh
    have l1 := (Real.lt_log_iff_exp_lt hq).1 (by linarith : ((i : ℝ) - kl) * η < Real.log (μ / h))
    have aux_sym_1247 := (Real.log_le_iff_le_exp hq).1 (by linarith : Real.log (μ / h) ≤ ((i : ℝ) - kl + 1) * η)
    rw [lt_div_iff₀ hh] at l1
    rw [div_le_iff₀ hh] at aux_sym_1247
    constructor <;> linarith

private theorem indicator_sum_eq_zero_of_nnreal_lem_2 (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ}
    (h0 : ∀ i ∈ S, μ ∉ (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).aux_sym_2084 i) :
    ∑ i ∈ S, F i * ((expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).aux_sym_2084 i).indicator 1 μ = 0 := by
  classical
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Set.indicator_apply, if_neg (h0 i hi), mul_zero]

private theorem indicator_sum_eq_of_log_lem (S : Finset ℕ) (F : ℕ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (n : ℕ)
    (hn : ⌈Real.log (μ / h) / η⌉ - 1 + kl = n) :
    ∑ i ∈ S, F i * ((expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).aux_sym_2084 i).indicator 1 μ = if n ∈ S then F n else 0 := by
  classical
  by_cases hnS : n ∈ S
  · rw [if_pos hnS, Finset.sum_eq_single n]
    · rw [Set.indicator_apply, if_pos ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).2 ⟨hμ, hn⟩), Pi.one_apply, mul_one]
    · intro i _ aux_sym_7472
      rw [Set.indicator_apply, if_neg, mul_zero]
      intro hm
      have := ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).1 hm).2
      exact aux_sym_7472 (by omega)
    · intro h
      exact absurd hnS h
  · rw [if_neg hnS]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Set.indicator_apply, if_neg, mul_zero]
    intro hm
    have := ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).1 hm).2
    have aux_sym_7472 : i = n := by omega
    exact hnS (aux_sym_7472 ▸ hi)

def auxDef_10359 (f : ℕ → ℕ) : aux_sym_2427 := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + aux_sym_2565 ∧ j < f (k + kl).toNat then 1 else 0

def nnrealFinsetDef_2 (U : Finset ℕ) (r l : ℕ) : aux_sym_2427 := fun j k =>
  if 0 ≤ k + kl ∧ k + kl < kl + aux_sym_2565 ∧ (k + kl).toNat ∈ U then ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) else 0

def nnrealDef_30 (m i : ℕ) : aux_sym_2427 := fun j k =>
  if 0 ≤ k ∧ k < aux_sym_2565 then ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0)
  else if -(kl : ℤ) ≤ k ∧ k < 0 then (if j < m then 1 else 0) else 0

theorem aux_eq_lem_16605 (f : ℕ → ℕ) :
    nnrealFinsetIndicatorDef_6 (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565) f = aux_sym_2427.aux_sym_3831 (auxDef_10359 kl aux_sym_2565 f) h η := by
  funext j μ
  have hF : ∀ i, (if j < f i then ((expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).aux_sym_2084 i).indicator 1 μ else 0 : ℝ≥0) =
      (if j < f i then 1 else 0) * ((expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).aux_sym_2084 i).indicator 1 μ := by
    intro i
    split_ifs <;> simp
  have hK : (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).K = kl + aux_sym_2565 := rfl
  simp only [nnrealFinsetIndicatorDef_6, aux_sym_2427.aux_sym_3831, auxDef_10359]
  rw [Finset.sum_congr rfl fun i _ => hF i, hK]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [indicator_sum_eq_zero_of_nnreal_lem_2 hh hη aux_sym_600 kl aux_sym_2565 _ _ fun i _ hm => by
        have := ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [indicator_sum_eq_of_log_lem hh hη aux_sym_600 kl aux_sym_2565 _ _ hμ n hn, hn]
      simp only [Finset.mem_range, Int.toNat_natCast]
      by_cases h1 : n < kl + aux_sym_2565
      · rw [if_pos h1]
        by_cases h2 : j < f n
        · rw [if_pos h2, if_pos ⟨by omega, by omega, h2⟩]
        · rw [if_neg h2, if_neg fun h => h2 h.2.2]
      · rw [if_neg h1, if_neg fun h => h1 (by omega)]
  · rw [if_neg hμ]
    exact indicator_sum_eq_zero_of_nnreal_lem_2 hh hη aux_sym_600 kl aux_sym_2565 _ _ fun i _ hm => hμ ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).1 hm).1

theorem eq_of_finset_lem_143 (U : Finset ℕ) (r l : ℕ) :
    nnrealFinsetIndicatorDef_2 (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565) U r l = aux_sym_2427.aux_sym_3831 (nnrealFinsetDef_2 kl aux_sym_2565 U r l) h η := by
  funext j μ
  have hK : (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).K = kl + aux_sym_2565 := rfl
  have hF : ∀ i, (((r - (l + j) : ℕ) : ℝ≥0) / ((r : ℝ≥0) * ((expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).aux_sym_2084 i).indicator 1 μ) :
      ℝ≥0) = ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) * ((expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565).aux_sym_2084 i).indicator 1 μ := by
    intro i
    classical
    rw [Set.indicator_apply]
    split_ifs <;> simp
  simp only [nnrealFinsetIndicatorDef_2, aux_sym_2427.aux_sym_3831, nnrealFinsetDef_2, smul_eq_mul, hK]
  rw [Finset.sum_congr rfl fun i _ => hF i]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [indicator_sum_eq_zero_of_nnreal_lem_2 hh hη aux_sym_600 kl aux_sym_2565 _ _ fun i _ hm => by
        have := ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).1 hm).2
        omega]
      rw [if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [indicator_sum_eq_of_log_lem hh hη aux_sym_600 kl aux_sym_2565 _ (fun _ => ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0)) hμ n hn, hn]
      simp only [Finset.mem_filter, Int.toNat_natCast]
      by_cases h1 : n ∈ U ∧ n < kl + aux_sym_2565
      · rw [if_pos h1, if_pos ⟨by omega, by omega, h1.1⟩]
      · rw [if_neg h1, if_neg fun h => h1 ⟨h.2.2, by omega⟩]
  · rw [if_neg hμ]
    exact indicator_sum_eq_zero_of_nnreal_lem_2 hh hη aux_sym_600 kl aux_sym_2565 _ _ fun i _ hm => hμ ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).1 hm).1

theorem aux_eq_lem_8100 {κ m : ℕ} (α : AuxStruct196 κ m) :
    nnrealFinsetIndicatorDef_8 (expDef_50 h η hh hη aux_sym_600 kl aux_sym_2565) kl kl aux_sym_2565 α = aux_sym_2427.aux_sym_3831 (nnrealDef_30 kl aux_sym_2565 m α.2) h η := by
  funext j μ
  simp only [nnrealFinsetIndicatorDef_8, aux_sym_2427.aux_sym_3831, nnrealDef_30, Nat.sub_self]
  by_cases hμ : 0 < μ
  · rw [if_pos hμ]
    rcases lt_or_ge (⌈Real.log (μ / h) / η⌉ - 1 + kl) 0 with hz | hz
    · rw [indicator_sum_eq_zero_of_nnreal_lem_2 hh hη aux_sym_600 kl aux_sym_2565 _ _ fun i _ hm => by
        have := ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).1 hm).2
        omega]
      rw [if_neg (by omega), if_neg (by omega)]
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz
      rw [indicator_sum_eq_of_log_lem hh hη aux_sym_600 kl aux_sym_2565 _ _ hμ n hn]
      generalize ⌈Real.log (μ / h) / η⌉ - 1 = c at hn ⊢
      simp only [Finset.mem_Ico]
      split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg hμ]
    exact indicator_sum_eq_zero_of_nnreal_lem_2 hh hη aux_sym_600 kl aux_sym_2565 _ _ fun i _ hm => hμ ((log_iff_lem_2 hh hη aux_sym_600 kl aux_sym_2565).1 hm).1

theorem nnreal_eq_lem_45 {r : ℕ} (hr : 1 ≤ r) (l j : ℕ) (k : ℤ) :
    ((r - (l + j) : ℕ) : ℝ≥0) / (r : ℝ≥0) = aux_sym_165 r l j k := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [aux_sym_165]
  rw [← NNReal.coe_inj, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast, NNReal.coe_natCast]
  rcases le_or_gt (l + j) r with h | h
  · rw [Nat.cast_sub h, max_eq_left]
    · push_cast
      rw [sub_div, div_self hr'.ne']
    · rw [sub_nonneg, div_le_one hr']
      exact_mod_cast h
  · rw [show r - (l + j) = 0 by omega, Nat.cast_zero, zero_div, max_eq_right]
    rw [sub_nonpos, le_div_iff₀ hr', one_mul]
    exact_mod_cast h.le

theorem le_of_log_lem_34 {m : ℕ} (hm : 1 ≤ m) (h_step_22961 : aux_sym_2565 = ⌈Real.log 2 / η⌉₊) (i j : ℕ) (k : ℤ) :
    (0 ≤ k → k < aux_sym_2565 → nnrealDef_30 kl aux_sym_2565 m i j k = aux_sym_165 m i j k / 5) ∧
      min 1 (5 * nnrealDef_30 kl aux_sym_2565 m i j k) = auxDef_13334 m η (-(kl : ℤ)) i j k := by
  have aux_sym_2075 : ((m - i - j : ℕ) : ℝ≥0) / (5 * m : ℝ≥0) = aux_sym_165 m i j k / 5 := by
    rw [← nnreal_eq_lem_45 hm i j k, Nat.sub_sub, div_div, mul_comm (5 : ℝ≥0)]
  have hK : (0 ≤ k ∧ k < (aux_sym_2565 : ℤ)) ↔ (0 ≤ k ∧ k < ⌈Real.log 2 / η⌉) := by
    constructor
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil]
      have : k < ⌈Real.log 2 / η⌉₊ := by rw [← h_step_22961]; exact_mod_cast h1
      exact_mod_cast Nat.lt_ceil.1 this
    · rintro ⟨h0, h1⟩
      lift k to ℕ using h0
      refine ⟨by omega, ?_⟩
      rw [Int.lt_ceil] at h1
      have : k < ⌈Real.log 2 / η⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
      rw [← h_step_22961] at this
      exact_mod_cast this
  have hom : aux_sym_165 m i j k ≤ 1 := by
    simp only [aux_sym_165]
    rw [Real.toNNReal_le_one]
    have : 0 ≤ ((i : ℝ) + j) / m := by positivity
    linarith
  refine ⟨fun h0 h1 => ?_, ?_⟩
  · simp only [nnrealDef_30]
    rw [if_pos ⟨h0, h1⟩, aux_sym_2075]
  · simp only [nnrealDef_30, auxDef_13334]
    by_cases hA : 0 ≤ k ∧ k < (aux_sym_2565 : ℤ)
    · rw [if_pos hA, if_pos (hK.1 hA), aux_sym_2075, mul_div_cancel₀ _ (by norm_num : (5 : ℝ≥0) ≠ 0)]
      exact min_eq_right hom
    · rw [if_neg hA, if_neg fun h => hA (hK.2 h)]
      split_ifs <;> simp

end aux_sym_10207.Base
