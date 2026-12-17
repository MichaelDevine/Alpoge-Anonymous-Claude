module
public import Proofs.Measure.MeasurableMeasureZmodLe32

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs6175
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {N : Finset (OnePoint (ZMod p))} {n : ℕ}
  {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ} {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem finset_sum_lt_of_nnreal_lem_2 {γ : ℕ → ι → ℝ≥0} (hγ : ∀ m, n ≤ m → γ m = 0) (t : ℝ≥0) (i : ℕ) (μ : ℝ)
    (f : Set ℝ → ℕ → ℝ≥0 → ℕ → ℝ → ℝ≥0)
    (hf : ∀ V m j, f V m t j = if j < m then aux_sym_9676 V else if j = m then t • aux_sym_9676 V else 0) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * f (U q.2) q.1 t i μ =
      ∑ m ∈ (Finset.range n).filter (i < ·), nnrealSumDef_14 U γ m μ + t * nnrealSumDef_14 U γ i μ := by
  classical
  rw [Finset.sum_product]
  have inner : ∀ m, ∑ i' : ι, γ m i' * f (U i') m t i μ =
      (if i < m then nnrealSumDef_14 U γ m μ else 0) + (if i = m then t * nnrealSumDef_14 U γ m μ else 0) := by
    intro m
    simp only [hf]
    by_cases h1 : i < m
    · have h2 : i ≠ m := by omega
      simp [h1, h2, nnrealSumDef_14]
    · by_cases h2 : i = m
      · subst h2
        simp [nnrealSumDef_14, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun m _ => inner m, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : n ≤ i := by simpa using h
    simp [nnrealSumDef_14, hγ i this]

theorem nnreal_finset_eq_lem (H : ZmodNnrealCardStruct N n a c U ω) (i : ℕ) :
    aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (zmodNnrealCardDef N n ω) q.1 q.2 • aux_sym_9833.aux_sym_23 p (nnrealDef_63 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + aux_sym_9833.aux_sym_23 p ((zmodNnrealFinsetDef_18 N n a c U (zmodNnrealCardDef N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (zmodNnrealCardDef N n ω) m = 0 := fun m hm => by
    funext i'
    simp [zmodNnrealCardDef, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    have hs := finset_sum_lt_of_nnreal_lem_2 (U := U) hγ (1 - (N.card : ℝ≥0)⁻¹) i μ (fun V m _ => nnrealDef_63 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [nnrealDef_63])
    rw [hs]
    have hr := (nnreal_finset_le_lem_2 H hμ i).2
    have h_step_55153 := nnreal_card_eq_lem_5 H i hμ
    have h_step_35470 : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
      have := nnreal_card_lt_lem N H.hk
      rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe] at *
      push_cast at *
      linarith [inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) N.card)]
    rw [← NNReal.coe_inj]
    push_cast [NNReal.coe_sub h_step_35470]
    have h_step_39992 : (1 - 2 * (N.card : ℝ)⁻¹) * (nnrealSumDef_14 U (zmodNnrealCardDef N n ω) i μ : ℝ) = (zmodNnrealFinsetDef_13 N (a - c) i μ : ℝ) := by
      rw [← nnreal_card_eq_lem_3 N H.hk, ← NNReal.coe_mul, h_step_55153]
    rw [sum_eq_lem_107 H i hμ, hr]
    unfold finsetSumDef_5
    push_cast
    linear_combination (-1 : ℝ) * h_step_39992
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

theorem nnreal_finset_eq_lem_3 (H : ZmodNnrealCardStruct N n a c U ω) (i : ℕ) :
    aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c i) = ∑ q ∈ Finset.range n ×ˢ Finset.univ,
      (zmodNnrealCardDef N n ω) q.1 q.2 • aux_sym_9833.aux_sym_23 p (nnrealDef_76 (U q.2) q.1 (N.card : ℝ≥0)⁻¹ i) + aux_sym_9833.aux_sym_23 p ((zmodNnrealFinsetDef_18 N n a c U (zmodNnrealCardDef N n ω)) i) := by
  have hγ : ∀ m, n ≤ m → (zmodNnrealCardDef N n ω) m = 0 := fun m hm => by
    funext i'
    simp [zmodNnrealCardDef, not_lt.2 hm]
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    have hs := finset_sum_lt_of_nnreal_lem_2 (U := U) hγ (N.card : ℝ≥0)⁻¹ i μ (fun V m _ => nnrealDef_76 V m (N.card : ℝ≥0)⁻¹)
      (fun V m j => by simp only [nnrealDef_76])
    rw [hs]
    have e := nnreal_card_lem H hμ i
    unfold nnrealFinsetSumDef at e
    rw [← e]
    ring
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

theorem sum_mem_lem_15 (H : ZmodNnrealCardStruct N n a c U ω) (i : ℕ) :
    aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c i) + aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c i) =
      ∑ v ∈ N, (aux_sym_9833.aux_sym_23 p (a v i) + aux_sym_9833.aux_sym_23 p (c v i)) := by
  funext μ
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
    rw [← NNReal.coe_inj]
    push_cast
    rw [sum_eq_lem_107 H i hμ, sum_eq_lem_407 H i hμ]
    ring
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

end aux_sym_9833.Cone.AuxNs6175
