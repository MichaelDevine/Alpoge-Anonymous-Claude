module

public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Measure.MeasurableMeasureIntegrable163
public import Proofs.Measure.MeasurableMeasureZmod67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 MeasureTheory

def aux_decl_854 (g : aux_sym_6503) (S : AuxNs38 g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

def nnrealFinsetIndicatorDef_10 (g : aux_sym_6503) (S : AuxNs38 g) (hi s : ℝ) (P : ℕ) (aux_sym_998 : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998).toNNReal) * (g.aux_sym_2084 i).indicator 1 μ

private theorem aux_eq_lem_7828 {g : aux_sym_6503} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) :
    i = j := by
  have key : ∀ a b : ℕ, μ ∈ g.aux_sym_2084 a → μ ∈ g.aux_sym_2084 b → a < b → False := by
    intro a b ha hb hab
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.fld_2681.le
    have h2 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.fld_2271.le
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j hi hj h).elim
  · exact h
  · exact (key j i hj hi h).elim

private theorem finset_indicator_eq_lem_2 {R : Type*} [Semiring R] {g : aux_sym_6503} (c : ℕ → R) {j : ℕ} (hj : j < g.K)
    {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 j) :
    ∑ i ∈ Finset.range g.K, c i * (g.aux_sym_2084 i).indicator 1 μ = c j := by
  rw [Finset.sum_eq_single j]
  · simp [hμ]
  · intro i _ hij
    have : μ ∉ g.aux_sym_2084 i := fun h => hij (aux_eq_lem_7828 h hμ)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

private theorem finset_indicator_eq_zero_lem_2 {R : Type*} [Semiring R] {g : aux_sym_6503} (c : ℕ → R) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) :
    ∑ i ∈ Finset.range g.K, c i * (g.aux_sym_2084 i).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

private theorem aux_le_lem_7638 (g : aux_sym_6503) (S : AuxNs38 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ aux_decl_854 g S hi s P i := by
  unfold aux_decl_854
  split_ifs
  · exact le_min (mul_pos g.fld_2271 (Real.exp_pos _)).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

private theorem aux_le_lem_5480 (g : aux_sym_6503) (S : AuxNs38 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    (S.f i : ℝ) * aux_decl_854 g S hi s P i ≤ s := by
  unfold aux_decl_854
  split_ifs with h
  · have hf : (0 : ℝ) < S.f i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans (le_of_eq (by field_simp))
  · simpa using hs

theorem aux_le_lem_4223 (n : ℕ) (g : aux_sym_6503) (P : Nat.Primes) (S : AuxNs38 g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s aux_sym_998 : ℝ} (hs : 0 ≤ s) (h_step_5902 : s ≤ aux_sym_998) (k : ℕ) :
    AuxNs5949 n (nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 k) ∧ g.AuxNs4445 (nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 k) ∧
      ∀ m μ, nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 k m μ ≤ 1 := by
  have h_step_47831 : 0 ≤ aux_sym_998 := hs.trans h_step_5902
  have hle : ∀ m μ, nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 k m μ ≤ 1 := by
    intro m μ
    have h_step_36023 : ∀ i, ((((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998).toNNReal) ≤ 1 := by
      intro i
      rw [Real.toNNReal_le_one]
      refine div_le_one_of_le₀ ?_ h_step_47831
      have h1 : ((S.f i - (m + k) : ℕ) : ℝ) ≤ S.f i := by exact_mod_cast Nat.sub_le _ _
      calc ((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i
          ≤ S.f i * aux_decl_854 g S hi s P i :=
            mul_le_mul_of_nonneg_right h1 (aux_le_lem_7638 g S hi hs P i)
        _ ≤ s := aux_le_lem_5480 g S hi hs P i
        _ ≤ aux_sym_998 := h_step_5902
    unfold nnrealFinsetIndicatorDef_10
    by_cases h : ∃ j < g.K, μ ∈ g.aux_sym_2084 j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [finset_indicator_eq_lem_2 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998).toNNReal))
        hj hμ]
      exact h_step_36023 j
    · push Not at h
      rw [finset_indicator_eq_zero_lem_2 _ h]
      exact zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm => ?_⟩, ⟨fun m i h_step_47289 μ hμ μ' hμ' => ?_, fun m μ h => ?_⟩, hle⟩
  · unfold nnrealFinsetIndicatorDef_10
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_const.indicator (by simp only [aux_sym_6503.aux_sym_2084]; exact measurableSet_Ioc))
  · unfold nnrealFinsetIndicatorDef_10
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ h_step_47831))
      (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (aux_le_lem_7638 g S hi hs P i)
    exact_mod_cast Nat.sub_le_sub_left (by omega) _
  · funext μ
    unfold nnrealFinsetIndicatorDef_10
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [Nat.sub_eq_zero_of_le (by omega : S.f i ≤ m + k)]
    simp
  · unfold nnrealFinsetIndicatorDef_10
    rw [finset_indicator_eq_lem_2 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998).toNNReal))
        h_step_47289 hμ,
      finset_indicator_eq_lem_2 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998).toNNReal))
        h_step_47289 hμ']
  · unfold nnrealFinsetIndicatorDef_10
    exact finset_indicator_eq_zero_lem_2 _ h

theorem aux_eq_lem_13342 (g : aux_sym_6503) (S : AuxNs38 g) (hi : ℝ) (P : ℕ) {s aux_sym_998 : ℝ} (hs : 0 ≤ s)
    (h_step_5902 : 0 < aux_sym_998) (k m : ℕ) (μ : ℝ) :
    (s / aux_sym_998).toNNReal * nnrealFinsetIndicatorDef_10 g S hi s P s k m μ = nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 k m μ := by
  unfold nnrealFinsetIndicatorDef_10
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 : aux_decl_854 g S hi 0 P i = 0 := by
      unfold aux_decl_854
      split_ifs
      · simp [min_eq_right (mul_pos g.fld_2271 (Real.exp_pos _)).le]
      · rfl
    simp [h0]
  · rw [← Real.toNNReal_mul (div_nonneg hs h_step_5902.le)]
    congr 1
    field_simp

end aux_sym_9833
