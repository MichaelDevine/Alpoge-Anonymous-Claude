module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

private theorem convex_measure_mem_of_measurable_disjoint_lem {T : Type} [Fintype T] {S : Set ℝ} (hS : MeasurableSet S) (g : T → ℝ → ℝ)
    (hg : ∀ t, Measurable (g t)) (hB : ∀ t, ∃ B : ℝ, ∀ μ ∈ S, |g t μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ), (∀ i, MeasurableSet (U i)) ∧
      Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = S ∧ ∀ t i, ∃ z : ℤ, ∀ μ ∈ U i, ⌊g t μ⌋ = z := by
  classical
  choose B hB using hB
  let K : T → ℕ := fun t => ⌈B t⌉₊ + 1
  refine ⟨(t : T) → Fin (2 * K t), inferInstance,
    fun σ => S ∩ ⋂ t, (fun μ => ⌊g t μ⌋) ⁻¹' {((σ t : ℕ) : ℤ) - K t}, ?_, ?_, ?_, ?_⟩
  · intro σ
    exact hS.inter (MeasurableSet.iInter fun t => (Int.measurable_floor.comp (hg t)) (measurableSet_singleton _))
  · intro σ τ coeff_ne_zero_of_val_lem
    rw [Function.onFun, Set.disjoint_left]
    intro μ h1 h2
    apply coeff_ne_zero_of_val_lem
    funext t
    have e1 := Set.mem_iInter.1 h1.2 t
    have e2 := Set.mem_iInter.1 h2.2 t
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at e1 e2
    apply Fin.ext
    omega
  · ext μ
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨σ, h⟩
      exact h.1
    · intro hμ
      have hlo : ∀ t, 0 ≤ ⌊g t μ⌋ + (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).1
        have h2 := Int.lt_floor_add_one (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (-(K t : ℝ)) < ⌊g t μ⌋ := by simp only [K]; push_cast; linarith
        have : -(K t : ℤ) < ⌊g t μ⌋ := by exact_mod_cast this
        omega
      have hhi : ∀ t, ⌊g t μ⌋ < (K t : ℤ) := by
        intro t
        have h1 := (abs_le.1 (hB t μ hμ)).2
        have h2 := Int.floor_le (g t μ)
        have h3 := Nat.le_ceil (B t)
        have : (⌊g t μ⌋ : ℝ) < K t := by simp only [K]; push_cast; linarith
        exact_mod_cast this
      refine ⟨fun t => ⟨(⌊g t μ⌋ + K t).toNat, by have := hlo t; have := hhi t; omega⟩, hμ, ?_⟩
      refine Set.mem_iInter.2 fun t => ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have := hlo t
      omega
  · intro t σ
    refine ⟨((σ t : ℕ) : ℤ) - K t, fun μ hμ => ?_⟩
    have e := Set.mem_iInter.1 hμ.2 t
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using e

theorem MeasurableDisjointZmodStruct (hW : IsConvexMeasureIffPred8) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, ConvexMeasureNs1910 n (a v))
    (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    {δ : ℝ} (hδ : 0 < δ) {κ : Type} [Fintype κ] (f : κ → ℝ → ℝ)
    (hf : ∀ k, Measurable (f k) ∧ ∃ B : ℝ, ∀ μ, |f k μ| ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0),
      (∀ i, MeasurableSet (U i)) ∧ Pairwise (Function.onFun Disjoint U) ∧ (⋃ i, U i) = matrix_linear_eq_lem_80 p ∧
      (∀ i, ∃ lo : ℝ, 0 < lo ∧ U i ⊆ Set.Icc lo ((1 + δ) * lo)) ∧
      (∀ v, ConvexMeasureNs1910 n (a' v) ∧ ConvexMeasureNs1910 n (c' v)) ∧
      (∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) ∧
      (∀ v m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) ∧
      (∀ v m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a' v m μ - c' v m μ ≤ a v m μ - c v m μ) ∧
      (∀ v m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a' v m μ - c' v m μ = ω * μ.toNNReal) ∧
      ∀ k i, ∀ μ ∈ U i, ∀ μ' ∈ U i, |f k μ - f k μ'| ≤ δ := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := measurableSet_Ioo
  have hmem : ∀ μ ∈ matrix_linear_eq_lem_80 p, 1 < μ ∧ μ < p := fun μ h => by rw [hW.1 p] at h; exact h
  set η : ℝ := δ / p with h_step_hyp_62146
  have hη : 0 < η := div_pos hδ (by linarith)
  have h_le_hyp_10724 : ∀ μ ∈ matrix_linear_eq_lem_80 p, η * μ < δ := by
    intro μ hμ
    have h1 : η * μ < η * p := mul_lt_mul_of_pos_left (hmem μ hμ).2 hη
    have h2 : η * p = δ := by rw [h_step_hyp_62146]; field_simp
    linarith
  let d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ => a v m μ - c v m μ
  let r : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ =>
    (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ≥0) * (η * μ).toNNReal
  let a' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0 := fun v m μ =>
    if μ ∈ matrix_linear_eq_lem_80 p then c v m μ + r v m μ else a v m μ
  have hdm : ∀ v m, Measurable (d v m) := fun v m => ((ha v).1 m).sub ((hc v).1 m)
  have hrm : ∀ v m, Measurable (r v m) := fun v m =>
    (measurable_from_nat.comp (((hdm v m).coe_nnreal_real.div
      (measurable_const.mul measurable_id)).nat_floor)).mul
      ((measurable_const.mul measurable_id).real_toNNReal)
  have h_eq_hyp_322 : ∀ v m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v m μ + r v m μ ≤ a v m μ ∧
      (a v m μ : ℝ) - ((c v m μ + r v m μ : ℝ≥0) : ℝ) < η * μ := by
    intro v m μ hμ
    have hca := (hac v m μ hμ).1
    have ht : 0 < η * μ := mul_pos hη (by linarith [(hmem μ hμ).1])
    have hd : (d v m μ : ℝ) = a v m μ - c v m μ := NNReal.coe_sub hca
    have hr : (r v m μ : ℝ) = (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) * (η * μ) := by
      simp only [r, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ ht.le]
    have hx : 0 ≤ (d v m μ : ℝ) / (η * μ) := div_nonneg (NNReal.coe_nonneg _) ht.le
    have h1 := Nat.floor_le hx
    have h2 := Nat.lt_floor_add_one ((d v m μ : ℝ) / (η * μ))
    have h_eq_hyp_8490 : (⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) * (η * μ) ≤ d v m μ := by
      have := mul_le_mul_of_nonneg_right h1 ht.le
      rwa [div_mul_cancel₀ _ ht.ne'] at this
    have h2' : (d v m μ : ℝ) < ((⌊(d v m μ : ℝ) / (η * μ)⌋₊ : ℝ) + 1) * (η * μ) := by
      have := mul_lt_mul_of_pos_right h2 ht
      rwa [div_mul_cancel₀ _ ht.ne'] at this
    constructor
    · rw [← NNReal.coe_le_coe, NNReal.coe_add]
      linarith
    · rw [NNReal.coe_add]
      linarith
  have witt_subspace_eq_zero_lem_174 : ∀ v m, n ≤ m → ∀ μ, a v m μ = 0 ∧ c v m μ = 0 ∧ r v m μ = 0 := by
    intro v m hm μ
    have h1 := congrFun ((ha v).2.2.2 m hm) μ
    have h2 := congrFun ((hc v).2.2.2 m hm) μ
    simp only [Pi.zero_apply] at h1 h2
    refine ⟨h1, h2, ?_⟩
    simp [r, d, h1, h2]
  have h_le_hyp_8774 : ∀ v m μ, a' v m μ ≤ a v m μ := by
    intro v m μ
    simp only [a']
    split_ifs with h
    · exact (h_eq_hyp_322 v m μ h).1
    · exact le_rfl
  obtain ⟨ι, hι, U, h_step_hyp_16730, prop_fld_1338, h_eq_hyp_734, h_eq_hyp_4974⟩ := convex_measure_mem_of_measurable_disjoint_lem (S := matrix_linear_eq_lem_80 p) h_step_hyp_47430
    (T := Option ((OnePoint (ZMod p) × Fin n) ⊕ κ))
    (fun t μ => t.elim ((μ - 1) / δ)
      (Sum.elim (fun w => (d w.1 w.2 μ : ℝ) / (η * μ)) (fun k => f k μ / δ)))
    (by
      rintro (_ | (⟨v, m⟩ | k))
      · exact (measurable_id.sub_const 1).div_const δ
      · exact (hdm v m).coe_nnreal_real.div (measurable_const.mul measurable_id)
      · exact (hf k).1.div_const δ)
    (by
      rintro (_ | (⟨v, m⟩ | k))
      · refine ⟨p / δ, fun μ hμ => ?_⟩
        have h := hmem μ hμ
        show |(μ - 1) / δ| ≤ p / δ
        rw [abs_of_nonneg (div_nonneg (by linarith) hδ.le)]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      · obtain ⟨B, hB⟩ := (ha v).2.1
        refine ⟨B / (η * 1), fun μ hμ => ?_⟩
        have h := hmem μ hμ
        show |(d v m μ : ℝ) / (η * μ)| ≤ B / (η * 1)
        have h_step_hyp_38314 : (d v m μ : ℝ) ≤ B := by
          have : d v m μ ≤ B := (tsub_le_self).trans (hB m μ)
          exact_mod_cast this
        have h_lt_hyp_1100 : 0 < η * μ := mul_pos hη (by linarith [h.1])
        rw [abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) h_lt_hyp_1100.le)]
        have hB0 : (0 : ℝ) ≤ B := B.2
        calc (d v m μ : ℝ) / (η * μ) ≤ B / (η * μ) := div_le_div_of_nonneg_right h_step_hyp_38314 h_lt_hyp_1100.le
          _ ≤ B / (η * 1) := div_le_div_of_nonneg_left hB0 (by positivity)
              (mul_le_mul_of_nonneg_left h.1.le hη.le)
      · obtain ⟨B, hB⟩ := (hf k).2
        refine ⟨B / δ, fun μ _ => ?_⟩
        show |f k μ / δ| ≤ B / δ
        rw [abs_div, abs_of_pos hδ]
        exact div_le_div_of_nonneg_right (hB μ) hδ.le)
  have hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p := fun i => h_eq_hyp_734 ▸ Set.subset_iUnion U i
  refine ⟨ι, hι, U, a', c, h_step_hyp_16730, prop_fld_1338, h_eq_hyp_734, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨z, hz⟩ := h_eq_hyp_4974 none i
    by_cases h_step_hyp_21172 : 0 ≤ z
    · have h_log_hyp_186 : (0 : ℝ) ≤ z := by exact_mod_cast h_step_hyp_21172
      refine ⟨1 + δ * z, by positivity, fun μ hμ => ?_⟩
      have h : ⌊(μ - 1) / δ⌋ = z := hz  μ hμ
      rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ] at h
      have h_ne_zero_hyp_66 : 0 ≤ δ * z := mul_nonneg hδ.le h_log_hyp_186
      constructor <;> nlinarith
    · refine ⟨1, one_pos, fun μ hμ => ?_⟩
      exfalso
      have h : ⌊(μ - 1) / δ⌋ = z := hz μ hμ
      have h2 := (hmem μ (hUI i hμ)).1
      have : 0 ≤ ⌊(μ - 1) / δ⌋ := Int.floor_nonneg.2 (div_nonneg (by linarith) hδ.le)
      omega
  · intro v
    refine ⟨⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩, hc v⟩
    · exact Measurable.ite h_step_hyp_47430 (((hc v).1 m).add (hrm v m)) ((ha v).1 m)
    · obtain ⟨B, hB⟩ := (ha v).2.1
      exact ⟨B, fun m μ => (h_le_hyp_8774 v m μ).trans (hB m μ)⟩
    · simp only [a']
      split_ifs with h
      · exact (h_eq_hyp_322 v (m + 1) μ h).1.trans ((hac v m μ h).2.trans le_self_add)
      · exact (ha v).2.2.1 m μ
    · funext μ
      obtain ⟨h1, h2, h3⟩ := witt_subspace_eq_zero_lem_174 v m hm μ
      simp only [a', h1, h2, h3, Pi.zero_apply]
      split_ifs <;> simp
  · intro v i μ hμ
    simp only [a', hμ, ↓reduceIte]
    exact ⟨le_self_add, (h_eq_hyp_322 v (i + 1) μ hμ).1.trans (hac v i μ hμ).2⟩
  · intro v m μ hμ
    refine ⟨?_, by simp [hδ.le]⟩
    simp only [a', hμ, ↓reduceIte]
    have h := h_eq_hyp_322 v m μ hμ
    have h1 : ((c v m μ + r v m μ : ℝ≥0) : ℝ) ≤ a v m μ := by exact_mod_cast h.1
    rw [abs_of_nonneg (by linarith)]
    linarith [h_le_hyp_10724 μ hμ, h.2]
  · intro v m μ _
    exact tsub_le_tsub_right (h_le_hyp_8774 v m μ) _
  · intro v m i
    by_cases hm : m < n
    · obtain ⟨z, hz⟩ := h_eq_hyp_4974 (some (.inl (v, ⟨m, hm⟩))) i
      refine ⟨(z.toNat : ℝ≥0) * η.toNNReal, fun μ hμ => ?_⟩
      have h : ⌊(d v m μ : ℝ) / (η * μ)⌋ = z := hz μ hμ
      simp only [a', hUI i hμ, ↓reduceIte, add_tsub_cancel_left, r]
      rw [← Int.floor_toNat, h, Real.toNNReal_mul hη.le]
      ring
    · refine ⟨0, fun μ _ => ?_⟩
      obtain ⟨h1, h2, h3⟩ := witt_subspace_eq_zero_lem_174 v m (not_lt.1 hm) μ
      simp only [a', h1, h2, h3]
      split_ifs <;> simp
  · intro k i μ hμ μ' hμ'
    obtain ⟨z, hz⟩ := h_eq_hyp_4974 (some (.inr k)) i
    have h1 : ⌊f k μ / δ⌋ = z := hz μ hμ
    have h2 : ⌊f k μ' / δ⌋ = z := hz μ' hμ'
    have h := Int.abs_sub_lt_one_of_floor_eq_floor (h1.trans h2.symm)
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h
    exact h.le

end AnalyticZeroFree.Cone
