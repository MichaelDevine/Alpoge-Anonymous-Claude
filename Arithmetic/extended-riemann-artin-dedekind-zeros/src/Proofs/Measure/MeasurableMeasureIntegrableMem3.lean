module

public import Proofs.Measure.MeasurableMeasureZmodDefs
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureZmodPrimeDefs22
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305.MeasurableMeasureNs46
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.aux_sym_305

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem finset_sum_lem_2 (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (r - (i + j)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (i + j + 1 - F) := by
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range F, (r - (i + j))) (r + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect (fun j => r - (r + 1 - 1 - i + j)) F]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  omega

private theorem finset_sum_mem_lem_63 (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j)) - (i + j + 1 - F)) =
      5 * r * (r + 1) * F := by
  have hB : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F,
      ((5 * r + (r - (i + j)) - (i + j + 1 - F)) + (i + j + 1 - F)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j))) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    omega
  simp only [Finset.sum_add_distrib] at hB
  rw [finset_sum_lem_2 r F] at hB
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hB
  have h2 : (r + 1) * (F * (5 * r)) = 5 * r * (r + 1) * F := by ring
  omega

omit [Fact p.Prime] in
private theorem integrable_of_measurable_lem {g : ℝ → ℝ≥0} (hg : Measurable g) (C : ℝ≥0) (hC : ∀ μ, g μ ≤ C) :
    Integrable (fun μ => (g μ : ℝ)) (measureEnnrealDef p) := by
  refine (integrable_const (C : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
  · exact (measurable_coe_nnreal_real.comp hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, NNReal.abs_eq, NNReal.coe_le_coe]
    exact hC μ

omit [Fact p.Prime] in
private theorem eq_of_nnreal_lem_19 {g : ℝ → ℝ≥0} (hf : AuxNs3906 p n ϖ f) (hg : ∀ μ, f μ = 0 → g μ = 0) :
    aux_sym_9833.aux_sym_23 p g = g := by
  funext μ
  unfold aux_sym_9833.aux_sym_23
  by_cases h : μ ∈ aux_decl_165 p
  · exact Set.indicator_of_mem h g
  · have h0 : f μ = 0 := hf.fld_2099 μ fun hμ => h (hf.fld_1680 hμ)
    simp [Set.indicator, h, hg μ h0]

theorem aux_eq_lem_3919 (hf : AuxNs3906 p n ϖ f) : aux_sym_8858 p n (aux_sym_2849 r f) = 5 * r * (r + 1) * aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_294 f) := by
  classical
  have h_step_25893 : ∀ (i : Fin (r + 1)) (j : ℕ), Measurable (aux_sym_2849 r f i j) := fun i j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then
      ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - k) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  have h_step_43070 : ∀ j : ℕ, Measurable (aux_sym_294 f j) := fun j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then (1 : ℝ≥0) else 0)).comp hf.measurable
  have h_step_14040 : ∀ (i : Fin (r + 1)) (j : ℕ), aux_sym_9833.aux_sym_23 p (aux_sym_2849 r f i j) = aux_sym_2849 r f i j := fun i j =>
    eq_of_nnreal_lem_19 hf fun μ h0 => by simp [aux_sym_2849, h0]
  have aux_sym_4071 : ∀ j : ℕ, aux_sym_9833.aux_sym_23 p (aux_sym_294 f j) = aux_sym_294 f j := fun j =>
    eq_of_nnreal_lem_19 hf fun μ h0 => by simp [aux_sym_294, h0]
  have h_step_8570 : ∀ (i : Fin (r + 1)) (j : ℕ), Integrable (fun μ => (aux_sym_2849 r f i j μ : ℝ)) (measureEnnrealDef p) :=
    fun i j => integrable_of_measurable_lem (h_step_25893 i j) (6 * r) fun μ => by
      unfold aux_sym_2849
      split_ifs
      · have : 5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast this
      · simp
  have h_step_36565 : ∀ j : ℕ, Integrable (fun μ => (aux_sym_294 f j μ : ℝ)) (measureEnnrealDef p) :=
    fun j => integrable_of_measurable_lem (h_step_43070 j) 1 fun μ => by unfold aux_sym_294; split_ifs <;> simp
  have hL : aux_sym_8858 p n (aux_sym_2849 r f) =
      ∫ μ, ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n, (aux_sym_2849 r f i j μ : ℝ) ∂measureEnnrealDef p := by
    simp only [aux_sym_8858, aux_sym_9833.Cone.aux_sym_127, h_step_14040]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h_step_8570 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h_step_8570 i j]
    rfl
  have hR : aux_sym_9833.Cone.aux_sym_127 p n (aux_sym_294 f) =
      ∫ μ, ∑ j ∈ Finset.range n, (aux_sym_294 f j μ : ℝ) ∂measureEnnrealDef p := by
    simp only [aux_sym_9833.Cone.aux_sym_127, aux_sym_4071]
    rw [integral_finsetSum _ fun j _ => h_step_36565 j]
    rfl
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  have hF : f μ ≤ n := hf.le μ
  have aux_sym_10077 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n, (aux_sym_2849 r f i j μ : ℝ) =
      ((∑ j ∈ Finset.range (f μ), (5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ)) : ℕ) : ℝ) := by
    intro i
    rw [← Finset.sum_range_add_sum_Ico _ hF, Nat.cast_sum]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (aux_sym_2849 r f i j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [aux_sym_2849, this]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < f μ := Finset.mem_range.mp hj
    simp only [aux_sym_2849, this, ↓reduceIte, NNReal.coe_natCast]
  have hG : ∑ j ∈ Finset.range n, (aux_sym_294 f j μ : ℝ) = (f μ : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hF]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (aux_sym_294 f j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [aux_sym_294, this]
    rw [h0, add_zero]
    rw [Finset.sum_congr rfl fun j hj => (by simp [aux_sym_294, Finset.mem_range.mp hj] : (aux_sym_294 f j μ : ℝ) = 1)]
    simp
  simp only [aux_sym_10077, hG]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (f μ), (5 * r + (r - (i + j)) - (i + j + 1 - f μ))) (r + 1),
    finset_sum_mem_lem_63 r (f μ)]
  push_cast
  ring

end aux_sym_10207.aux_sym_305.MeasurableMeasureNs46
