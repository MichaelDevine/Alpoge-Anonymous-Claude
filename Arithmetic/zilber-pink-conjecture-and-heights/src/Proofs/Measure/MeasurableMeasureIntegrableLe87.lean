module
public import Proofs.Measure.MeasurableMeasureIntegrable153

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem nnreal_i_inf_le_of_measurable_lem (hW : auxDef_5356) (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {aux_sym_4949 : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ aux_sym_4949)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ} (aux_sym_5513 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (hε0 : 0 ≤ ε)
    (aux_sym_3785 : ε ≤ 1) :
    (1 - 4 * n * ε) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) ≤
      ∑ i, (auxDef_11240 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + aux_sym_4949 * p) + (2 * n + 3) * aux_sym_4949 * p ^ 2) * (measureEnnrealDef p).real Set.univ) := by
  classical
  obtain ⟨h_step_14736, aux_sym_6465, hUc, -, h_step_35147⟩ := hU
  have h_step_41930 : aux_decl_165 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have h_step_11012 : MeasurableSet (aux_decl_165 p) := by rw [h_step_41930]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ aux_decl_165 p := fun i => (Set.subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h_step_26259 : (0 : ℝ) ≤ aux_sym_4949 := aux_sym_4949.2
  set w : ι → ℝ := fun i => (auxDef_11240 n U A C m i : ℝ) with hw
  set r : ι → ℝ := fun i => ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ => ∑ i, w i * (r i * (aux_sym_9676 (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ => (aux_sym_9833.aux_sym_23 p (ρ j m) μ : ℝ) * (aux_sym_9833.aux_sym_23 p (A m - C m) μ : ℝ) with hf
  have hw0 : ∀ i, 0 ≤ w i := fun i => NNReal.coe_nonneg _
  have hr0 : ∀ i, 0 ≤ r i := fun i => NNReal.coe_nonneg _
  have aux_sym_2202 : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + δ' * (p ^ 2 + aux_sym_4949) ∧ f μ ≤ aux_sym_4949 * p := by
    intro μ
    by_cases hμ : μ ∈ aux_decl_165 p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [h_step_41930] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsμ : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i]
        · simp only [aux_sym_9676, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le]
        · intro k _ hk
          have hk' : μ ∉ U k := fun h => Set.disjoint_left.1 (aux_sym_6465 hk) h hi
          simp only [aux_sym_9676, Set.indicator_of_notMem hk', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have hCA := (hAC m μ hμ).1
      have hfμ : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 : auxDef_11240 n U A C m i ≤ (A m μ - C m μ) / μ.toNNReal := by
          simp only [auxDef_11240, hm, ↓reduceIte]
          exact ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i)
        have h2 : w i ≤ ((A m μ : ℝ) - C m μ) / μ := by
          have h3 := NNReal.coe_le_coe.2 h1
          rwa [NNReal.coe_div, NNReal.coe_sub hCA, Real.coe_toNNReal _ hμ0.le] at h3
        exact (le_div_iff₀ hμ0).1 h2
      have aux_sym_5848 : (A m μ : ℝ) - C m μ ≤ (w i + δ') * μ := by
        have : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ w i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hw, auxDef_11240, hm, ↓reduceIte, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have hxI := hUI i hx
          have hx' := hxI
          rw [h_step_41930] at hx'
          have hx0 : 0 < x := by linarith [hx'.1]
          have h_step_35830 := (hAC m x hxI).1
          have ho := h_step_35147 (Sum.inl ⟨m, hm⟩) i μ hi x hx
          simp only [nnrealIndicatorDef_7, Sum.elim_inl, Set.indicator_of_mem hμ,
            Set.indicator_of_mem hxI] at ho
          rw [NNReal.coe_div, NNReal.coe_sub h_step_35830, Real.coe_toNNReal _ hx0.le]
          linarith [(abs_le.1 ho).2]
        exact (div_le_iff₀ hμ0).1 (by linarith)
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i))
      have aux_sym_4352 : (ρ j m μ : ℝ) ≤ r i + δ' := by
        have : (ρ j m μ : ℝ) - δ' ≤ r i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hr, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have ho := h_step_35147 (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
          simp only [nnrealIndicatorDef_7, Sum.elim_inr, Set.indicator_of_mem hμ,
            Set.indicator_of_mem (hUI i hx)] at ho
          linarith [(abs_le.1 ho).2]
        linarith
      have h_step_40490 : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have h_step_22640 : (0 : ℝ) ≤ ρ j m μ := NNReal.coe_nonneg _
      have hAB : (A m μ : ℝ) - C m μ ≤ aux_sym_4949 := by
        have h1 : (A m μ : ℝ) ≤ aux_sym_4949 := by exact_mod_cast hBA m μ
        have h2 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
        linarith
      have h_step_12539 : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by
        have := NNReal.coe_le_coe.2 hCA
        linarith
      have hμp : μ ≤ p := hμ'.2.le
      have h_step_27160 : 0 ≤ w i * μ := mul_nonneg (hw0 i) hμ0.le
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (hw0 i) (mul_nonneg (hr0 i) hμ0.le), ?_, ?_, ?_⟩
      · calc w i * (r i * μ) = r i * (w i * μ) := by ring
          _ ≤ (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := mul_le_mul hr1 hw1 h_step_27160 h_step_22640
      · have h_step_48854 : r i * μ ≤ p ^ 2 := by
          have := mul_le_mul (hr1.trans (h_step_40490.trans hμp)) hμp hμ0.le (by linarith)
          nlinarith
        calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ (r i + δ') * ((A m μ : ℝ) - C m μ) :=
              mul_le_mul_of_nonneg_right aux_sym_4352 h_step_12539
          _ = r i * ((A m μ : ℝ) - C m μ) + δ' * ((A m μ : ℝ) - C m μ) := by ring
          _ ≤ r i * ((w i + δ') * μ) + δ' * aux_sym_4949 :=
              add_le_add (mul_le_mul_of_nonneg_left aux_sym_5848 (hr0 i)) (mul_le_mul_of_nonneg_left hAB aux_sym_5513)
          _ = w i * (r i * μ) + δ' * (r i * μ) + δ' * aux_sym_4949 := by ring
          _ ≤ w i * (r i * μ) + δ' * p ^ 2 + δ' * aux_sym_4949 := by
              linarith [mul_le_mul_of_nonneg_left h_step_48854 aux_sym_5513]
          _ = w i * (r i * μ) + δ' * (p ^ 2 + aux_sym_4949) := by ring
      · calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ p * aux_sym_4949 :=
              mul_le_mul (h_step_40490.trans hμp) hAB h_step_12539 (by linarith)
          _ = aux_sym_4949 * p := by ring
    · have aux_sym_706 : f μ = 0 := by simp only [hf, aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := by
        simp only [hs]
        refine Finset.sum_eq_zero   fun i _ => ?_
        have hi : μ ∉ U i := fun    h => hμ (hUI i h)
        simp only [aux_sym_9676, Set.indicator_of_notMem hi, NNReal.coe_zero, mul_zero]
      rw [aux_sym_706, hs0]
      refine ⟨le_rfl, le_rfl, ?_,   by positivity⟩
      simp only [zero_add]
      positivity
  have : IsFiniteMeasure (measureEnnrealDef p) := by
    constructor
    unfold measureEnnrealDef
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ μ in Set.Ico (1 : ℝ) p, ENNReal.ofReal μ⁻¹ ≤ ∫⁻ _μ in Set.Ico (1 : ℝ) p, 1 :=
          setLIntegral_mono measurable_const fun μ hμ => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
      _ < ⊤ := by simp [Real.volume_Ico]
  have aux_sym_2417 : Measurable f :=
    (((hρ j m).1.indicator h_step_11012).coe_nnreal_real).mul
      (((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator h_step_11012).coe_nnreal_real)
  have mU : ∀ i, Measurable fun μ => (aux_sym_9676 (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (h_step_14736 i)).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (aux_sym_9676 (U i) μ : ℝ)) (measureEnnrealDef p) := by
    intro i
    refine (integrable_const (p : ℝ)).mono' (mU i).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    unfold aux_sym_9676
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [h_step_41930] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have h_step_43384 : ∀ i, Integrable (fun μ => w i * (r i * (aux_sym_9676 (U i) μ : ℝ))) (measureEnnrealDef p) :=
    fun i => ((iU i).const_mul _).const_mul _
  have aux_sym_6936 : Integrable s (measureEnnrealDef p) := integrable_finsetSum _ fun i _ => h_step_43384 i
  have h_step_43354 : Integrable f (measureEnnrealDef p) := by
    refine (integrable_const ((aux_sym_4949 : ℝ) * p)).mono' aux_sym_2417.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((aux_sym_2202 μ).1.trans (aux_sym_2202 μ).2.1)]
    exact (aux_sym_2202 μ).2.2.2
  set M : ℝ := (measureEnnrealDef p).real Set.univ with hM
  have aux_sym_7333 : 0 ≤ M := measureReal_nonneg
  have hL : integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) = ∫ μ, f μ ∂measureEnnrealDef p := rfl
  have hS : ∫ μ, s μ ∂measureEnnrealDef p = ∑ i, w i * (r i * integralPrimeNnrealDef_3 p (aux_sym_9676 (U i))) := by
    simp only [hs]
    rw [integral_finsetSum _ fun i _ => h_step_43384 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    rfl
  have aux_sym_9614 : ∫ μ, s μ ∂measureEnnrealDef p ≤ ∫ μ, f μ ∂measureEnnrealDef p := integral_mono aux_sym_6936 h_step_43354 fun μ => (aux_sym_2202 μ).2.1
  have h_step_8232 : ∫ μ, f μ ∂measureEnnrealDef p ≤ ∫ μ, s μ ∂measureEnnrealDef p + δ' * (p ^ 2 + aux_sym_4949) * M := by
    have : ∫ μ, f μ ∂measureEnnrealDef p ≤ ∫ μ, (s μ + δ' * (p ^ 2 + aux_sym_4949)) ∂measureEnnrealDef p :=
      integral_mono h_step_43354 (aux_sym_6936.add (integrable_const (δ' * (p ^ 2 + aux_sym_4949)))) fun μ => (aux_sym_2202 μ).2.2.1
    rw [integral_add aux_sym_6936 (integrable_const _), integral_const, smul_eq_mul] at this
    linarith
  have h_step_27821 : ∫ μ, f μ ∂measureEnnrealDef p ≤ aux_sym_4949 * p * M := by
    have := integral_mono h_step_43354 (integrable_const ((aux_sym_4949 : ℝ) * p)) fun μ => (aux_sym_2202 μ).2.2.2
    rw [integral_const, smul_eq_mul] at this
    linarith
  have hS0 : 0 ≤ ∫ μ, s μ ∂measureEnnrealDef p := integral_nonneg fun μ => (aux_sym_2202 μ).1
  have hsum : ∑ i, (auxDef_11240 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂measureEnnrealDef p := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hr]
    ring
  rw [hL, hsum]
  set L := ∫ μ, f μ ∂measureEnnrealDef p with h_step_47527
  set S := ∫ μ, s μ ∂measureEnnrealDef p with h_step_38171
  have h1 : (1 - 4 * n * ε) * L ≤ (1 - 4 * n * ε) * S + (L - S) := by
    have : 0 ≤ 4 * n * ε * (L - S) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : (1 - 4 * n * ε) * S ≤ (1 - (2 * n + 2) * ε) * S := by
    have : 0 ≤ (2 * n - 2) * ε * S := mul_nonneg (mul_nonneg (by linarith) hε0) hS0
    nlinarith
  have h3 : (2 * n + 3) * δ' * S ≤ (2 * n + 3) * aux_sym_4949 * p ^ 2 * M * δ' := by
    have hSp : S ≤ aux_sym_4949 * p ^ 2 * M := by
      have : aux_sym_4949 * p * M ≤ aux_sym_4949 * p ^ 2 * M := by
        have : (p : ℝ) ≤ p ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this h_step_26259
        exact mul_le_mul_of_nonneg_right this aux_sym_7333
      linarith
    have := mul_le_mul_of_nonneg_left hSp (show (0 : ℝ) ≤ (2 * n + 3) * δ' by positivity)
    nlinarith
  have h4 : δ' * (p ^ 2 + aux_sym_4949) * M ≤ (1 + 4 * n) * (p ^ 2 + aux_sym_4949 * p) * M * δ' := by
    have hc : (p : ℝ) ^ 2 + aux_sym_4949 ≤ (1 + 4 * n) * (p ^ 2 + aux_sym_4949 * p) := by
      have : (aux_sym_4949 : ℝ) ≤ aux_sym_4949 * p := le_mul_of_one_le_right h_step_26259 hp1
      nlinarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg aux_sym_7333 aux_sym_5513)
    nlinarith
  nlinarith

end aux_sym_9833.Cone.AuxNs2527
