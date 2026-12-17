module
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.ZMod.ZmodPrimeNnrealLe9
public import Proofs.Finset.FinsetSum38

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs6175
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (N : Finset (OnePoint (ZMod p)))

def zmodNnrealSumDef_2 (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2)

def zmodNnrealCardDef (n : ℕ) (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : ℕ → ι → ℝ≥0 :=
  fun m i => if m < n then zmodNnrealSumDef_2 N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

def zmodNnrealFinsetDef_18 (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ => zmodNnrealFinsetDef_26 N a c j μ - ((N.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), nnrealSumDef_14 U γ m μ)

theorem aux_lt_lem_1033 (hW : auxDef_5356) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) : 1 < μ := by
  rw [hW.1 p] at hμ
  exact hμ.1

theorem measurable_lem_43 (hW : auxDef_5356) : MeasurableSet (aux_decl_165 p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem eq_of_zmod_nnreal_lem_51 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    zmodNnrealFinsetDef_13 N (a - c) m μ = zmodNnrealSumDef_2 N ω m i * μ.toNNReal := by
  unfold zmodNnrealFinsetDef_13 zmodNnrealSumDef_2
  have hd : ∀ v ∈ N, (((a - c) v m μ : ℝ≥0) : ℝ) = ω v m i * μ := by
    intro v aux_sym_6589
    have : (a - c) v m μ = a v m μ - c v m μ := rfl
    rw [this, hω v aux_sym_6589 m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hsum : ∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
      μ * ∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    rw [hd v aux_sym_6589]
    have : min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ := by
      rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]
    rw [this]
    ring
  rw [hsum, show μ * (∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2 * μ =
      μ * ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2) by ring, Real.toNNReal_mul hμ0.le, mul_comm]

theorem eq_of_nnreal_lem_453 {U : ι → Set ℝ} (aux_sym_6465 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) : nnrealSumDef_14 U γ m μ = γ m i * μ.toNNReal := by
  classical
  unfold nnrealSumDef_14
  rw [Finset.sum_eq_single i]
  · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
  · intro i' _ hi'
    have hd : Disjoint (U i') (U i) := aux_sym_6465 hi'
    have : μ ∉ U i' := fun h => Set.disjoint_left.1 hd h hμ
    simp [aux_sym_9676, Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_univ i) h


structure ZmodNnrealCardStruct (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ)
    (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : Prop where
  hW : auxDef_5356
  ha : ∀ v, AuxNs5949 n (a v)
  hc : ∀ v, AuxNs5949 n (c v)
  hac : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ
  hk : 3 ≤ N.card
  aux_sym_6465 : Pairwise (Function.onFun Disjoint U)
  hUc : ⋃ i, U i = aux_decl_165 p
  hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal

theorem nnreal_card_lt_lem (hk : 3 ≤ N.card) : (2 : ℝ≥0) * (N.card : ℝ≥0)⁻¹ < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

theorem nnreal_card_eq_lem_3 (hk : 3 ≤ N.card) :
    ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * (N.card : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (nnreal_card_lt_lem N hk).le]
  push_cast
  ring

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem nnreal_card_eq_lem_5 (H : ZmodNnrealCardStruct N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * nnrealSumDef_14 U (zmodNnrealCardDef N n ω) m μ = zmodNnrealFinsetDef_13 N (a - c) m μ := by
  have hμ1 := aux_lt_lem_1033 H.hW hμ
  obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := by
    rw [← H.hUc] at hμ
    exact Set.mem_iUnion.1 hμ
  rw [eq_of_nnreal_lem_453 H.aux_sym_6465 _ m hi]
  by_cases hm : m < n
  · rw [eq_of_zmod_nnreal_lem_51 N H.hω m i (by linarith) hi]
    simp only [zmodNnrealCardDef, if_pos hm]
    have aux_sym_8036 : (1 - 2 * (N.card : ℝ≥0)⁻¹) ≠ 0 := (tsub_pos_of_lt (nnreal_card_lt_lem N H.hk)).ne'
    rw [← mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (1 - 2 * (N.card : ℝ≥0)⁻¹) (zmodNnrealSumDef_2 N ω m i), mul_div_assoc, div_self aux_sym_8036, mul_one]
  · have h0 : ∀ v, (((a - c) v m μ : ℝ≥0) : ℝ) = 0 := by
      intro v
      have ha0 : a v m = 0 := (H.ha v).2.2.2 m (not_lt.1 hm)
      have hc0 : c v m = 0 := (H.hc v).2.2.2 m (not_lt.1 hm)
      show ((a v m μ - c v m μ : ℝ≥0) : ℝ) = 0
      rw [ha0, hc0]
      simp
    simp only [zmodNnrealCardDef, if_neg hm, zero_mul, mul_zero]
    symm
    unfold zmodNnrealFinsetDef_13
    apply Real.toNNReal_of_nonpos
    simp only [h0, min_eq_left (by linarith : (0 : ℝ) ≤ μ), mul_zero, sub_zero, Finset.sum_const_zero]
    linarith

theorem sum_le_lem_317 (H : ZmodNnrealCardStruct N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    (zmodNnrealFinsetDef_13 N (a - c) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ) := by
  have hμ1 := aux_lt_lem_1033 H.hW hμ
  refine (sum_le_of_zmod_nnreal_lem_6 N (a - c) j (by linarith) H.hk).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (((a - c) v j μ : ℝ≥0) : ℝ) ≤ a v j μ := NNReal.coe_le_coe.2 tsub_le_self
  have h2 : (0 : ℝ) ≤ c v j μ := NNReal.coe_nonneg _
  linarith

theorem sum_eq_lem_407 (H : ZmodNnrealCardStruct N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    (zmodNnrealFinsetDef_26 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - zmodNnrealFinsetDef_13 N (a - c) j μ) / 2 := by
  have hle : zmodNnrealFinsetDef_13 N (a - c) j μ ≤ ∑ v ∈ N, (a v j μ + c v j μ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact sum_le_lem_317 H j hμ
  unfold zmodNnrealFinsetDef_26 aux_sym_9833.aux_sym_23
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub hle]
  push_cast
  ring

theorem sum_eq_lem_107 (H : ZmodNnrealCardStruct N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    (zmodNnrealFinsetDef_12 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) + zmodNnrealFinsetDef_13 N (a - c) j μ) / 2 := by
  unfold zmodNnrealFinsetDef_12 aux_sym_9833.aux_sym_23
  rw [Set.indicator_of_mem hμ, NNReal.coe_div]
  push_cast
  ring

end aux_sym_9833.Cone.AuxNs6175
