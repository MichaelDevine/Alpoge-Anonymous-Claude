module
public import Proofs.Measure.MeasurableMeasureZmod67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249

def aux_sym_6503.aux_sym_4361 (g : aux_sym_6503) (i₀ i₁ : ℕ) : AuxNs38 g where
  φ := fun _ => 1
  f := fun i => if i₀ ≤ i ∧ i < i₁ then 1 else 0
  fld_1363 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def AuxStruct14.auxDef_13255 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) (iA : ℕ) : AuxNs38 g where
  φ := fun _ => 1
  f := fun i => if i < iA then t.aux_sym_8131 i else 0
  fld_1363 := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem aux_sym_6503.aux_lem_21761 (g : aux_sym_6503) {i j : ℕ} (h : i ≠ j) : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hx hx'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    apply mul_le_mul_of_nonneg_right _ g.fld_2681.le
    exact_mod_cast hij
  have : g.β * Real.exp (((i : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.fld_2271.le
  linarith [hx.2, hx'.1]

theorem aux_sym_6503.finset_indicator_eq_of_nnreal_lem (g : aux_sym_6503) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {i₀ : ℕ}
    (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i₀) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.aux_sym_2084 i).indicator 1 μ else 0) = if p i₀ then c i₀ else 0 := by
  rw [Finset.sum_eq_single i₀]
  · simp [Set.indicator_of_mem hμ]
  · intro b _ hb
    have : μ ∉ g.aux_sym_2084 b := fun h' => Set.disjoint_left.mp (g.aux_lem_21761 hb) h' hμ
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

theorem aux_sym_6503.finset_indicator_eq_zero_of_nnreal_lem (g : aux_sym_6503) (p : ℕ → Prop) [DecidablePred p] (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) :
    ∑ i ∈ Finset.range g.K, (if p i then c i * (g.aux_sym_2084 i).indicator 1 μ else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  simp [Set.indicator_of_notMem (hμ i (Finset.mem_range.mp hi))]

theorem aux_sym_6503.aux_eq_lem_14381 (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (g.aux_sym_4361 i₀ i₁).aux_sym_3831 = g.nnrealFinsetIndicatorDef_9 i₀ i₁ := by
  funext m μ
  simp only [AuxNs38.aux_sym_3831, aux_sym_6503.nnrealFinsetIndicatorDef_9, aux_sym_6503.aux_sym_4361, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [if_true]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h'⟩
      by_contra hc
      rw [if_neg hc] at h'
      exact lt_irrefl 0 h'
    · rintro ⟨h₀, h₁⟩
      exact ⟨lt_of_lt_of_le h₁ h, by rw [if_pos ⟨h₀, h₁⟩]; exact Nat.one_pos⟩
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

theorem AuxStruct14.aux_eq_lem_8015 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {iA : ℕ} (h : iA ≤ g.K) :
    (t.auxDef_13255 iA).aux_sym_3831 = t.nnrealFinsetIndicatorDef iA := by
  funext m μ
  simp only [AuxNs38.aux_sym_3831, AuxStruct14.nnrealFinsetIndicatorDef, AuxStruct14.auxDef_13255, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have hz : ∑ i ∈ Finset.Ico iA g.K, (if m < (if i < iA then t.aux_sym_8131 i else 0) then
      (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (Finset.mem_range.mp hi)]

theorem AuxNs38.aux_lem_25197 {g : aux_sym_6503} (S : AuxNs38 g) : g.AuxNs4445 S.aux_sym_3831 := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · exact (g.finset_indicator_eq_of_nnreal_lem (fun i => m < S.f i) S.φ hi hμ).trans
      (g.finset_indicator_eq_of_nnreal_lem (fun i => m < S.f i) S.φ hi hμ').symm
  · exact g.finset_indicator_eq_zero_of_nnreal_lem (fun i => m < S.f i) S.φ hμ

theorem AuxNs38.aux_le_lem_2961 {g : aux_sym_6503} (S : AuxNs38 g) (m : ℕ) (μ : ℝ) : S.aux_sym_3831 m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, hi, hμ⟩ := h
    calc S.aux_sym_3831 m μ = (if m < S.f i then S.φ i else 0) :=
          g.finset_indicator_eq_of_nnreal_lem (fun i => m < S.f i) S.φ hi hμ
      _ ≤ 1 := by
          split_ifs
          · exact S.fld_1363 i
          · exact zero_le_one
  · push_neg at h
    calc S.aux_sym_3831 m μ = 0 := g.finset_indicator_eq_zero_of_nnreal_lem (fun i => m < S.f i) S.φ h
      _ ≤ 1 := zero_le_one

theorem AuxNs38.aux_lem_32991 {g : aux_sym_6503} (S : AuxNs38 g) {n : ℕ} (h : ∀ i, S.f i ≤ n) : AuxNs5949 n S.aux_sym_3831 := by
  refine ⟨fun m => ?_, ⟨1, S.aux_le_lem_2961⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold AuxNs38.aux_sym_3831
    apply Finset.measurable_sum
    intro i _
    by_cases hc : m < S.f i
    · simp only [hc, if_true]
      exact (Measurable.indicator measurable_const measurableSet_Ioc).const_mul _
    · simp only [hc, if_false]
      exact measurable_const
  · unfold AuxNs38.aux_sym_3831
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    all_goals first | exact le_rfl | positivity | omega
  · funext μ
    unfold AuxNs38.aux_sym_3831
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (by have := h i; omega)]

theorem aux_eq_lem_10436 {g : aux_sym_6503} {L : ℕ} (t : AuxStruct14 g L) {iA aux_sym_6470 : ℕ} (hK : g.K ≤ 2 * L)
    (hL : L ≤ iA) (h_step_2835 : iA ≤ aux_sym_6470) (htA : aux_sym_6470 ≤ g.K) (h1 : ∀ i, iA ≤ i → i < aux_sym_6470 → t.aux_sym_8806 i = 1)
    (h0 : ∀ i, aux_sym_6470 ≤ i → t.aux_sym_8806 i = 0) : g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470 + t.nnrealFinsetIndicatorDef iA = t.nnrealFinsetIndicatorDef g.K := by
  funext m μ
  simp only [Pi.add_apply, AuxStruct14.nnrealFinsetIndicatorDef, aux_sym_6503.nnrealFinsetIndicatorDef_9]
  rw [← Finset.sum_range_add_sum_Ico _ (h_step_2835.trans htA), add_comm]
  congr 1
  have h_step_35699 : ∀ i ∈ Finset.Ico iA g.K, t.aux_sym_8131 i = if i < aux_sym_6470 then 1 else 0 := by
    intro i hi
    obtain ⟨hi1, aux_sym_3241⟩ := Finset.mem_Ico.mp hi
    have hz : t.aux_sym_8806 (i + L) = 0 := t.zero _ (by omega)
    simp only [AuxStruct14.aux_sym_8131, hz, Nat.sub_zero]
    split_ifs with hc
    · exact h1 i hi1 hc
    · exact h0 i (not_lt.mp hc)
  have hsum : ∑ i ∈ Finset.Ico iA g.K, (if m < t.aux_sym_8131 i then (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ else 0) =
      ∑ i ∈ Finset.Ico iA g.K,
        (if m < (if i < aux_sym_6470 then 1 else 0) then (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [h_step_35699 i hi]
  rw [hsum, ← Finset.sum_Ico_consecutive _ h_step_2835 htA]
  have h_step_30432 : ∑ i ∈ Finset.Ico aux_sym_6470 g.K,
      (if m < (if i < aux_sym_6470 then 1 else 0) then (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (Finset.mem_Ico.mp hi).1.not_gt, if_neg (Nat.not_lt_zero m)]
  rw [h_step_30432, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_Ico.mp hi).2, if_pos Nat.one_pos]
  · rw [if_neg (Nat.pos_iff_ne_zero.mp hm)]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    split_ifs <;> omega

end aux_sym_9833
