module
public import Proofs.Measure.MeasurableMeasureZmodLt3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5862
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem sum_mem_of_measurable_zmod_lem (hW : auxDef_5356) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, AuxNs5949 n (a v))
    (hc : ∀ v, AuxNs5949 n (c v)) (hac : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c i)) (aux_sym_9676 U) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c i)) (aux_sym_9676 U) =
      ∑ v ∈ N, (integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v i)) (aux_sym_9676 U) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v i)) (aux_sym_9676 U)) := by
  have hA := aux_lem_30060 hW ha hc hac (N := N)
  have hC := aux_lem_5679 hW ha hc hac (N := N)
  have hγ := of_measurable_lem_52 hU hUI
  have h_step_55675 : aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c i) + aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c i) =
      ∑ v ∈ N, (aux_sym_9833.aux_sym_23 p (a v i) + aux_sym_9833.aux_sym_23 p (c v i)) := by
    funext μ
    rw [Finset.sum_apply, Pi.add_apply]
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.add_apply]
      exact_mod_cast sum_eq_lem_281 ha hc hac i μ hμ
    · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
  rw [eq_of_nnreal_lem_391, eq_of_nnreal_lem_391 (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c i)), ← eq_of_nnreal_lem_165 (of_nnreal_lem_117 (hA.1 i) ⟨hA.2.1.choose, hA.2.1.choose_spec i⟩)
    (of_nnreal_lem_117 (hC.1 i) ⟨hC.2.1.choose, hC.2.1.choose_spec i⟩) hγ, h_step_55675,
    sum_eq_of_nnreal_finset_lem_16 hγ _ (fun v => (of_nnreal_lem_117 ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩).add
      (of_nnreal_lem_117 ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eq_of_nnreal_lem_165 (of_nnreal_lem_117 ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩)
    (of_nnreal_lem_117 ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩) hγ, eq_of_nnreal_lem_391, eq_of_nnreal_lem_391 (aux_sym_9676 U)]

theorem eq_of_nnreal_lem_149 {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    integralPrimeNnrealDef p f (aux_sym_9676 U) = integralPrimeNnrealDef p f' (aux_sym_9676 U) := by
  unfold integralPrimeNnrealDef
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · by_cases hpos : 0 < μ
    · rw [h μ hμ hpos]
    · have h0 : aux_sym_9676 U μ = 0 := by
        simp only [aux_sym_9676, Set.indicator_of_mem hμ]
        exact Real.toNNReal_of_nonpos (not_lt.1 hpos)
      simp [h0]
  · have h0 : aux_sym_9676 U μ = 0 := by simp [aux_sym_9676, hμ]
    simp [h0]

theorem eq_of_measurable_nnreal_lem_3 {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) (t : ℝ≥0) :
    integralPrimeNnrealDef p (f + t • aux_sym_9676 U) (aux_sym_9676 U) = integralPrimeNnrealDef p f (aux_sym_9676 U) + t * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have hγ : aux_sym_5666 p (aux_sym_9676 U) := aux_sym_5666.aux_decl_6.aux_decl_155 hU
  rw [eq_of_nnreal_lem_391, eq_of_nnreal_lem_165 hf (hγ.smul t) hγ, eq_of_nnreal_lem_391 (aux_sym_9676 U) f]
  congr 1
  unfold integralPrimeNnrealDef
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem sum_eq_of_measurable_nnreal_lem_5 {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, aux_sym_5666 p (f v)) (s : Finset ι) :
    aux_sym_5666 p (∑ v ∈ s, f v) ∧ integralPrimeNnrealDef p (∑ v ∈ s, f v) (aux_sym_9676 U) = ∑ v ∈ s, integralPrimeNnrealDef p (f v) (aux_sym_9676 U) := by
  classical
  have hγ : aux_sym_5666 p (aux_sym_9676 U) := aux_sym_5666.aux_decl_6.aux_decl_155 hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact aux_sym_5666.const (p := p) 0, ?_⟩
    simp [integralPrimeNnrealDef]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨(hf j).add ih.1, ?_⟩
    rw [eq_of_nnreal_lem_391, eq_of_nnreal_lem_165 (hf j) ih.1 hγ, eq_of_nnreal_lem_391, eq_of_nnreal_lem_391 (aux_sym_9676 U), ih.2]

theorem nnreal_sum_mem_of_measurable_lem {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, AuxNs5949 n (a v))
    (hc : ∀ v, AuxNs5949 n (c v)) (hac : ∀ v i, ∀ μ ∈ aux_decl_165 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < zmodNnrealFinsetDef_13 N (a - c) m μ) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c m)) (aux_sym_9676 U) + ∑ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v m)) (aux_sym_9676 U) +
            2 * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c m)) (aux_sym_9676 U) + ∑ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v m)) (aux_sym_9676 U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with h_step_54887
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := measurable_lem_4
  have hcp : ∀ v, aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (c v m)) := fun v => by
    obtain ⟨hm', ⟨B, hB⟩, -, -⟩ := hc v
    exact aux_sym_5666.aux_decl_155 ⟨hm' m, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB m μ⟩⟩ h_step_41930
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : aux_sym_9676 U = 0 := funext fun μ => by
      by_cases hμ : μ ∈ U
      · simp [aux_sym_9676, Set.indicator_of_mem hμ, Real.toNNReal_of_nonpos (h0 μ hμ)]
      · simp [aux_sym_9676, hμ]
    simp [hz, integralPrimeNnrealDef]
  obtain ⟨μ₀, h_step_7421, hμ₀⟩ := h0
  have aux_sym_5150 : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v aux_sym_6589
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    rw [hω v aux_sym_6589 μ hμ] at h
    rw [← h, add_comm]
  have aux_sym_3898 : ∀ μ ∈ U, 0 < μ →
      ((zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have aux_sym_6589 : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v aux_sym_6589
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v aux_sym_6589 μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [Finset.sum_congr rfl aux_sym_6589, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        hΘ, h_step_54887, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold zmodNnrealFinsetDef_13 at hg' ⊢
    rw [hX] at hg' ⊢
    have h_step_24650 : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ h_step_24650.le, pos_of_mul_pos_right h_step_24650 hpos.le⟩
  have hpos := (aux_sym_3898 μ₀ h_step_7421 hμ₀).2
  have h_step_2891 : Θ ≤ Ω := Finset.sum_le_sum fun v _ => min_le_left _ _
  have h_step_28986 : (Θ : ℝ) ≤ Ω := by exact_mod_cast h_step_2891
  have h_step_36657 : 1 ≤ Θ := by
    have : (1 : ℝ) ≤ Θ := by linarith [(Ω : ℝ≥0).2]
    exact_mod_cast this
  have h_step_8675 : Θ ≤ Ω + 1 := h_step_2891.trans le_self_add
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [Finset.sum_congr rfl fun v aux_sym_6589 => by rw [aux_sym_5150 μ hμ hp v aux_sym_6589]]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Real.coe_toNNReal _ hp.le, h_step_54887,
      NNReal.coe_sum]
    ring
  have h_step_10671 : ∀ μ ∈ U, 0 < μ → aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_12 N a c m) μ =
      (∑ v ∈ N, aux_sym_9833.aux_sym_23 p (c v m)) μ + ((Θ - 1) • aux_sym_9676 U) μ := by
    intro μ hμ hp
    have h_step_23746 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [aux_sym_9833.aux_sym_23, zmodNnrealFinsetDef_12, Set.indicator_of_mem h_step_23746, aux_sym_9676, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (aux_sym_3898 μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub h_step_36657, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → aux_sym_9833.aux_sym_23 p (zmodNnrealFinsetDef_26 N a c m) μ =
      (∑ v ∈ N, aux_sym_9833.aux_sym_23 p (c v m)) μ + ((Ω + 1 - Θ) • aux_sym_9676 U) μ := by
    intro μ hμ hp
    have h_step_23746 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [aux_sym_9833.aux_sym_23, zmodNnrealFinsetDef_26, Set.indicator_of_mem h_step_23746, aux_sym_9676, Set.indicator_of_mem hμ]
    have h_step_2469 : zmodNnrealFinsetDef_13 N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (aux_sym_3898 μ hμ hp).1]
      have : (0 : ℝ) ≤ ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub h_step_2469, hS μ hμ hp, (aux_sym_3898 μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub h_step_8675, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a v m)) (aux_sym_9676 U) = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c v m)) (aux_sym_9676 U) + ω v * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
    intro v aux_sym_6589
    rw [← eq_of_measurable_nnreal_lem_3 hU (hcp v) (ω v)]
    refine eq_of_nnreal_lem_149 fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem (hUI hμ), aux_sym_9676, Set.indicator_of_mem hμ]
    exact aux_sym_5150 μ hμ hp v aux_sym_6589
  have hsum := sum_eq_of_measurable_nnreal_lem_5 (U := U) hU hcp N
  rw [eq_of_nnreal_lem_149 (f' := (∑ v ∈ N, aux_sym_9833.aux_sym_23 p (c v m)) + (Θ - 1) • aux_sym_9676 U) h_step_10671,
    eq_of_nnreal_lem_149 (f' := (∑ v ∈ N, aux_sym_9833.aux_sym_23 p (c v m)) + (Ω + 1 - Θ) • aux_sym_9676 U) hCe, eq_of_measurable_nnreal_lem_3 hU hsum.1, eq_of_measurable_nnreal_lem_3 hU hsum.1, hsum.2,
    Finset.sum_congr rfl hae, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sub h_step_36657,
    NNReal.coe_sub h_step_8675, NNReal.coe_add, hΘ, h_step_54887, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end aux_sym_9833.AuxNs5862
