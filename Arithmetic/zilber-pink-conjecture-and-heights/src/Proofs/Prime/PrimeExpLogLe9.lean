module
public import Proofs.Topology.FilterExpLogLe20
public import Proofs.Prime.PrimeLogFinsetEq2
public import Proofs.Measure.MeasurableMeasureIntegralEq44

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped BigOperators
namespace aux_sym_9833.AuxNs1021
open aux_sym_4249

private theorem aux_le_lem_3433 {g : aux_sym_6503} {i j : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) (hμ' : μ' ∈ g.aux_sym_2084 j)
    (h : μ ≤ μ') : i ≤ j := by
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ hμ'
  have h1 : g.β * Real.exp (i * g.η) < g.β * Real.exp ((j + 1) * g.η) := by linarith [hμ.1, hμ'.2]
  have h2 : Real.exp (i * g.η) < Real.exp ((j + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.fld_2271.le
  rw [Real.exp_lt_exp] at h2
  have h3 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h2 g.fld_2681.le
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)

private theorem aux_lem_30667 {g : aux_sym_6503} {μ : ℝ} (hμ : g.β < μ) : ∃ i : ℕ, μ ∈ g.aux_sym_2084 i := by
  have hpos : 0 < Real.log (μ / g.β) / g.η :=
    div_pos (Real.log_pos ((one_lt_div g.fld_2271).mpr hμ)) g.fld_2681
  set x := Real.log (μ / g.β) / g.η with hx
  have hn : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⌈x⌉₊ - 1, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hlt : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hpos.le]
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have aux_sym_5417 : Real.log (μ / g.β) = x * g.η := by rw [hx]; field_simp [g.fld_2681.ne']
  have h_step_23756 : μ = g.β * Real.exp (x * g.η) := by
    rw [← aux_sym_5417, Real.exp_log (div_pos (g.fld_2271.trans hμ) g.fld_2271)]; field_simp [g.fld_2271.ne']
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc, hcast]
  constructor
  · rw [h_step_23756]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt g.fld_2681)) g.fld_2271
  · rw [h_step_23756]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ g.fld_2681.le))
      g.fld_2271.le
    linarith

private theorem aux_eq_lem_12448 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {i : ℕ} {μ : ℝ} (hβ : g.β < μ)
    (hμ : μ ∈ g.aux_sym_2084 i) : t.finsetIndicatorSumDef μ = t.aux_sym_8806 i := by
  unfold AuxStruct14.finsetIndicatorSumDef
  simp only [show ¬μ ≤ g.β from not_le.mpr hβ, ↓reduceIte]
  by_cases hi : i < g.K
  · rw [Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hμ]
    · intro j _ hji
      have : μ ∉ g.aux_sym_2084 j := fun hj =>
        hji (le_antisymm (aux_le_lem_3433 hj hμ le_rfl) (aux_le_lem_3433 hμ hj le_rfl))
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [t.zero i (not_lt.mp hi), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : μ ∉ g.aux_sym_2084 j := fun hmem => by
      have := le_antisymm (aux_le_lem_3433 hmem hμ le_rfl) (aux_le_lem_3433 hμ hmem le_rfl)
      exact hi (this ▸ Finset.mem_range.mp hj)
    simp [Set.indicator_of_notMem this]

private theorem aux_lt_lem_604 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) (μ : ℝ) :
    ∃ i : ℕ, t.finsetIndicatorSumDef μ = t.aux_sym_8806 i ∧ (g.β < μ → μ ∈ g.aux_sym_2084 i) := by
  by_cases hβ : μ ≤ g.β
  · exact ⟨0, by simp [AuxStruct14.finsetIndicatorSumDef, hβ], fun h => absurd hβ (not_le.mpr h)⟩
  · obtain ⟨i, hi⟩ := aux_lem_30667 (not_le.mp hβ)
    exact ⟨i, aux_eq_lem_12448 t (not_le.mp hβ) hi, fun _ => hi⟩

theorem aux_lem_20343 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) : Antitone t.finsetIndicatorSumDef := by
  intro μ μ' h
  obtain ⟨j, hj, hj'⟩ := aux_lt_lem_604 t μ'
  rw [hj]
  by_cases hβ : μ ≤ g.β
  · rw [show t.finsetIndicatorSumDef μ = t.aux_sym_8806 0 by simp [AuxStruct14.finsetIndicatorSumDef, hβ]]
    exact_mod_cast t.anti (Nat.zero_le j)
  · have hβ' : g.β < μ := not_le.mp hβ
    obtain ⟨i, hi⟩ := aux_lem_30667 hβ'
    rw [aux_eq_lem_12448 t hβ' hi]
    exact_mod_cast t.anti (aux_le_lem_3433 hi (hj' (hβ'.trans_le h)) h)

theorem aux_le_lem_1570 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) (μ : ℝ) :
    0 ≤ t.finsetIndicatorSumDef μ ∧ t.finsetIndicatorSumDef μ ≤ t.n := by
  obtain ⟨i, hi, -⟩ := aux_lt_lem_604 t μ
  rw [hi]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast t.anti (Nat.zero_le i)⟩

theorem eq_zero_of_exp_lem {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {aux_sym_6470 : ℕ} (htA : aux_sym_6470 < g.K)
    (h0 : ∀ i, aux_sym_6470 ≤ i → t.aux_sym_8806 i = 0) {μ : ℝ} (hμ : g.β * Real.exp (g.K * g.η) ≤ μ) : t.finsetIndicatorSumDef μ = 0 := by
  have hK : 1 ≤ g.K := by omega
  have hβ : g.β < μ := by
    refine lt_of_lt_of_le ?_ hμ
    have : 1 < Real.exp (g.K * g.η) :=
      by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (mul_pos (by exact_mod_cast hK) g.fld_2681)
    nlinarith [g.fld_2271]
  obtain ⟨i, hi⟩ := aux_lem_30667 hβ
  rw [aux_eq_lem_12448 t hβ hi]
  have aux_sym_3241 := hi.2
  have h2 : g.β * Real.exp (g.K * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.trans aux_sym_3241
  have h3 : Real.exp (g.K * g.η) ≤ Real.exp ((i + 1) * g.η) := le_of_mul_le_mul_left h2 g.fld_2271
  rw [Real.exp_le_exp] at h3
  have h4 : (g.K : ℝ) ≤ i + 1 := le_of_mul_le_mul_right h3 g.fld_2681
  have h5 : g.K ≤ i + 1 := by exact_mod_cast h4
  rw [h0 i (by omega), Nat.cast_zero]


theorem prime_log_le_lem_4 (N : ℕ) {Z : ℝ} (aux_sym_5944 : 1 ≤ Z) :
    ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * Real.log Z + 2 := by
  have hsub : ((Finset.Icc N ⌊Z⌋₊).filter Nat.Prime) ⊆ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ)),
    Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))]
  constructor
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (prime_log_le_lem_2 (by linarith))
    intro p hp _
    exact Real.log_natCast_nonneg p
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (prime_log_le_lem aux_sym_5944)
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

theorem prime_log_le_lem_6 {c m vr Z : ℝ} (hc : 0 < c) (hm : 1 ≤ m) (h_step_714 : 0 < vr) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (integralDef_11 (m ^ 2 / p) / m ^ 2 - integralDef_11 (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) *
        (integralDef_11 (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          integralDef_11 (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := integralDef_11 with h_step_27772
  set N := ⌈8 * c * m⌉₊ with hN
  have aux_sym_3668 : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have h_step_41736 := prime_log_le_lem_16 (κ := κ)
    (fun y hy => ⟨aux_le_lem_3000 hy.le, log_le_lem_809 hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (Real.log_natCast_nonneg p)
      exact div_nonneg (aux_le_lem_3000 (by positivity)) (by positivity)
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (aux_le_lem_3000 (by positivity)) aux_sym_3668.le)
  linarith


end aux_sym_9833.AuxNs1021
