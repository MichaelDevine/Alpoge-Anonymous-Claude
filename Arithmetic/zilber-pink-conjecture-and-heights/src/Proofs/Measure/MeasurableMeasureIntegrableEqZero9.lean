module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Measure.MeasurableMeasureZmodEq19
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasurableMeasureZmodLe28
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasureIntegrableZmod2
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasureIntegralPrimeEqZero4
public import Proofs.Measure.MeasureMatrixZmodLe10
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasurableMeasureIntegrable154

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs6085
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : aux_sym_1797 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : aux_sym_1797 → ZMod (p ^ n)}

section h_step_16043

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem eq_zero_of_nnreal_lem_17 (hUI : ∀ i, U i ⊆ aux_decl_165 p) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∉ aux_decl_165 p) :
    nnrealSumDef_14 U γ m μ = 0 := by
  simp [nnrealSumDef_14, aux_eq_zero_lem_898 (hUI _) hμ]

theorem integrable_sum_eq_of_measurable_lem (hW : auxDef_5356) (h_step_14736 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ aux_decl_165 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) :
    Integrable (fun μ => (nnrealSumDef_14 U γ m μ : ℝ)) (measureEnnrealDef p) ∧
      integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) = ∑ i, (γ m i : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) := by
  have he : (fun μ => (nnrealSumDef_14 U γ m μ : ℝ)) = fun μ => ∑ i, (γ m i : ℝ) * (aux_sym_9676 (U i) μ : ℝ) := by
    funext μ; simp [nnrealSumDef_14]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (integrable_of_measurable_lem_8 hW (h_step_14736 i) (hUI i)).const_mul _
  · unfold integralPrimeNnrealDef_3
    rw [he, integral_finsetSum _ fun i _ => (integrable_of_measurable_lem_8 hW (h_step_14736 i) (hUI i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem finset_sum_lt_lem_2 (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), X m = ∑ m ∈ Finset.range n, (m : ℝ) * X m := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun m => Finset.range m)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro j m
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hm, hjm⟩; exact ⟨hjm, hm⟩
    · rintro ⟨hjm, hm⟩; exact ⟨by omega, hm, hjm⟩

theorem finset_sum_eq_of_measurable_lem (hW : auxDef_5356) (h_step_14736 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ aux_decl_165 p) (γ : ℕ → ι → ℝ≥0)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : AuxNs5949 n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ aux_decl_165 p, nnrealFinsetSumDef n U γ φ m μ + e * nnrealSumDef_14 U γ m μ = C m μ) :
    aux_sym_127 p n C = aux_sym_127 p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) := by
  obtain ⟨h_step_32964, ⟨B, hB⟩, -, -⟩ := hφ
  have hj : ∀ j, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (C j)) = integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) + e * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ j) := by
    intro j
    have hf : (fun μ => (aux_sym_9833.aux_sym_23 p (C j) μ : ℝ)) = fun μ => ((aux_sym_9833.aux_sym_23 p (φ j) μ : ℝ) +
        ∑ m ∈ (Finset.range n).filter (j < ·), (nnrealSumDef_14 U γ m μ : ℝ)) + e * (nnrealSumDef_14 U γ j μ : ℝ) := by
      funext μ
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
        rw [← hC j μ hμ]
        simp [nnrealFinsetSumDef]
      · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, eq_zero_of_nnreal_lem_17 hUI γ _ hμ]
    have hi1 := integrable_of_measurable_nnreal_lem_4 (p := p) (h_step_32964 j) (C := B) fun μ _ => hB j μ
    have aux_sym_3241 : Integrable (fun μ => ∑ m ∈ (Finset.range n).filter (j < ·), (nnrealSumDef_14 U γ m μ : ℝ)) (measureEnnrealDef p) :=
      integrable_finsetSum _ fun m _ => (integrable_sum_eq_of_measurable_lem hW h_step_14736 hUI γ m).1
    have h3 := (integrable_sum_eq_of_measurable_lem hW h_step_14736 hUI γ j).1.const_mul (e : ℝ)
    unfold integralPrimeNnrealDef_3
    rw [hf]
    calc ∫ μ, ((aux_sym_9833.aux_sym_23 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (nnrealSumDef_14 U γ m μ : ℝ) +
            e * (nnrealSumDef_14 U γ j μ : ℝ)) ∂measureEnnrealDef p
        = ∫ μ, ((aux_sym_9833.aux_sym_23 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (nnrealSumDef_14 U γ m μ : ℝ)) ∂measureEnnrealDef p +
            ∫ μ, e * (nnrealSumDef_14 U γ j μ : ℝ) ∂measureEnnrealDef p := integral_add (hi1.add aux_sym_3241) h3
      _ = _ := by
        rw [integral_add hi1 aux_sym_3241, integral_finsetSum _ fun m _ => (integrable_sum_eq_of_measurable_lem hW h_step_14736 hUI γ m).1,
          integral_const_mul]
  unfold aux_sym_9833.Cone.aux_sym_127
  simp only [hj, Finset.sum_add_distrib, finset_sum_lt_lem_2, ← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem eq_of_nnreal_lem_66 (hUI : ∀ i, U i ⊆ aux_decl_165 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ aux_decl_165 p, c * nnrealSumDef_14 U γ m μ = g μ) :
    integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p g) = c * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) := by
  have hf : (fun μ => (aux_sym_9833.aux_sym_23 p g μ : ℝ)) = fun μ => (c : ℝ) * (nnrealSumDef_14 U γ m μ : ℝ) := by
    funext μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, ← hg μ hμ, NNReal.coe_mul]
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, eq_zero_of_nnreal_lem_17 hUI γ _ hμ]
  unfold integralPrimeNnrealDef_3
  rw [hf, integral_const_mul]

theorem nnreal_sum_le_of_measurable_lem (hW : auxDef_5356) (h_step_14736 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ aux_decl_165 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ aux_decl_165 p, c * nnrealSumDef_14 U γ m μ = g μ) (t : ℝ≥0) {hi : ι → ℝ}
    (h_step_19085 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) (aux_sym_9833.aux_sym_23 p fun μ => min t μ.toNNReal) ≤
      c * ∑ i, (γ m i : ℝ) * ((min t (hi i).toNNReal : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) := by
  set w : ℝ → ℝ := fun μ => (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) with hw
  have h_step_31256 : Measurable w :=
    measurable_coe_nnreal_real.comp ((measurable_const.min measurable_real_toNNReal).indicator measurable_lem_43)
  have hwb : ∀ μ, 0 ≤ w μ ∧ w μ ≤ t := fun μ => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [hw, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [hw, aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  have hf : (fun μ => (aux_sym_9833.aux_sym_23 p g μ : ℝ) * (aux_sym_9833.aux_sym_23 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ)) =
      fun μ => (c : ℝ) * ∑ i, (γ m i : ℝ) * ((aux_sym_9676 (U i) μ : ℝ) * w μ) := by
    funext μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [hw]
      rw [show (aux_sym_9833.aux_sym_23 p g μ : ℝ) = g μ by simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ], ← hg μ hμ]
      simp only [nnrealSumDef_14, NNReal.coe_mul, NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp [hw, aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, aux_eq_zero_lem_898 (hUI _) hμ]
  have hint : ∀ i, Integrable (fun μ => (aux_sym_9676 (U i) μ : ℝ) * w μ) (measureEnnrealDef p) := fun i =>
    integrable_of_measurable_lem_14 (p := p) ((measurable_coe_nnreal_real.comp (measurable_lem_69 (h_step_14736 i))).mul h_step_31256) (p * t) fun μ => by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg (hwb μ).1]
      exact mul_le_mul (aux_sym_2097 hW (hUI i) μ) (hwb μ).2 (hwb μ).1 (Nat.cast_nonneg p)
  unfold integralPrimeNnrealDef
  rw [hf, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c.2
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (γ m i).2
  unfold integralPrimeNnrealDef_3
  rw [← integral_const_mul]
  refine integral_mono (hint i) ((integrable_of_measurable_lem_8 hW (h_step_14736 i) (hUI i)).const_mul _) fun μ => ?_
  by_cases hμ : μ ∈ U i
  · have h_step_33305 := hUI i hμ
    have hμ0 : 0 ≤ μ := by linarith [h_step_33305.1]
    simp only [hw, aux_sym_9833.aux_sym_23, Set.indicator_of_mem h_step_33305, aux_sym_9676, Set.indicator_of_mem hμ, NNReal.coe_min,
      Real.coe_toNNReal _ hμ0]
    have h1 : min (t : ℝ) μ ≤ min (t : ℝ) ((hi i).toNNReal : ℝ) :=
      min_le_min_left _ ((h_step_19085 i μ hμ).trans (Real.le_coe_toNNReal _))
    nlinarith
  · simp [aux_sym_9676, Set.indicator_of_notMem hμ]

end h_step_16043

end aux_sym_9833.AuxNs6085
