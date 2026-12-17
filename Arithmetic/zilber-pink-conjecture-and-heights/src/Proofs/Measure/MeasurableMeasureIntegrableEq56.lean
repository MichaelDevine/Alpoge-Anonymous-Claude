module
public import Proofs.Measure.MeasurableMeasureIntegrableLe81
public import Proofs.Measure.MeasurableMeasurePrimeEq10
public import Proofs.Measure.MeasurableMeasureIntegrableLe83
public import Proofs.Measure.MeasurableMeasureIntegrableLe87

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

theorem of_measurable_nnreal_lem_22 (hW : auxDef_5356) {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {aux_sym_5171 aux_sym_3305 h_step_14586 : ℝ} (hbf : ∀ μ ∈ aux_decl_165 p, (f μ : ℝ) ≤ aux_sym_5171) (hbg : ∀ μ ∈ aux_decl_165 p, (g μ : ℝ) ≤ aux_sym_3305)
    (h_step_29025 : ∀ μ, (h μ : ℝ) ≤ h_step_14586) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f + g)) h = integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p f) h + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p g) h := by
  have h_step_11012 : MeasurableSet (aux_decl_165 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hint : ∀ {u : ℝ → ℝ≥0} {aux_sym_5777 : ℝ}, Measurable u → (∀ μ ∈ aux_decl_165 p, (u μ : ℝ) ≤ aux_sym_5777) →
      Integrable (fun μ => (aux_sym_9833.aux_sym_23 p u μ : ℝ) * h μ) (measureEnnrealDef p) := by
    intro u aux_sym_5777 hu hbu
    refine integrable_of_measurable_lem_12 ((hu.indicator h_step_11012).coe_nnreal_real.mul hh.coe_nnreal_real) (max aux_sym_5777 0 * h_step_14586)
      fun μ => ?_
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    have h1 : (aux_sym_9833.aux_sym_23 p u μ : ℝ) ≤ max aux_sym_5777 0 := by
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
        exact (hbu μ hμ).trans (le_max_left _ _)
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero]
        exact le_max_right _ _
    exact mul_le_mul h1 (h_step_29025 μ) (NNReal.coe_nonneg _) (le_max_right _ _)
  have h_step_26491 : aux_sym_9833.aux_sym_23 p (f + g) = aux_sym_9833.aux_sym_23 p f + aux_sym_9833.aux_sym_23 p g := Set.indicator_add' _ _ _
  unfold integralPrimeNnrealDef
  rw [h_step_26491]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul]
  exact integral_add (hint hf hbf) (hint hg hbg)

theorem nnreal_finset_le_of_measurable_lem (hW : auxDef_5356) (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {aux_sym_4949 : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ aux_sym_4949)
    {J : Type} [Fintype J] {aux_sym_2291 : J → ℕ → ℝ → ℝ≥0} {h_step_53115 : ℝ≥0} (h_step_29197 : ∀ j m μ, aux_sym_2291 j m μ ≤ h_step_53115)
    {ρ : J → ℕ → ℝ → ℝ≥0} (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ}
    (aux_sym_5513 : 0 ≤ δ') {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U) (j : J)
    {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n (aux_sym_2291 j)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (aux_sym_3785 : ε ≤ 1)
    (h_step_1806 : δ' * (n * (h_step_53115 * p * (measureEnnrealDef p).real Set.univ +
      ((1 + 4 * n) * (p ^ 2 + aux_sym_4949 * p) + (2 * n + 3) * aux_sym_4949 * p ^ 2) * (measureEnnrealDef p).real Set.univ)) ≤ δ) :
    aux_decl_156 p n (a + aux_sym_2291 j) C +
        ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j m + ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) ≤
      aux_decl_156 p n (a + aux_sym_2291 j) (nnrealFinsetSumDef_3 n U A C) +
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (auxDef_11240 n U A C q.1 q.2 : ℝ) *
          (aux_decl_156 p n (a + aux_sym_2291 j) (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j q.1)) (aux_sym_9676 (U q.2)) +
            ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U q.2)) *
              (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) + δ := by
  have hb := aux_lem_8366 ha hc
  rw [finset_sum_eq_of_nnreal_lem_7 hW hA hC hAC hU hb]
  have h_step_11012 : MeasurableSet (aux_decl_165 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hsplit : ∀ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j m + ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) =
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) := by
    intro m _
    refine of_measurable_nnreal_lem_22 hW (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator h_step_11012) (aux_sym_5171 := h_step_53115) (aux_sym_3305 := p)
      (h_step_14586 := aux_sym_4949) (fun μ _ => by exact_mod_cast h_step_29197 j m μ)
      (fun μ hμ => by
        rw [hW.1 p] at hμ
        exact ((hρ j m).2 μ (by rw [hW.1 p]; exact hμ)).trans hμ.2.le) fun μ => ?_
    by_cases hμ : μ ∈ aux_decl_165 p
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
      exact_mod_cast tsub_le_self.trans (hBA m μ)
    · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact NNReal.coe_nonneg _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have aux_sym_3898 : ∀ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) ≤
      ∑ i, (auxDef_11240 n U A C m i : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j m)) (aux_sym_9676 (U i)) +
        δ' * (h_step_53115 * p * (measureEnnrealDef p).real Set.univ) := fun m hm =>
    le_of_measurable_nnreal_lem_2 hW hA hC hAC aux_sym_5513 hU (Finset.mem_range.1 hm) (hc.1 m) (h_step_29197 j m)
  have h_step_40165 : ∀ m ∈ Finset.range n, (1 - 4 * n * ε) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) ≤
      ∑ i, (auxDef_11240 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + aux_sym_4949 * p) + (2 * n + 3) * aux_sym_4949 * p ^ 2) * (measureEnnrealDef p).real Set.univ) :=
    fun m hm => nnreal_i_inf_le_of_measurable_lem hW hA hC hAC hBA hρ aux_sym_5513 hU (Finset.mem_range.1 hm) j hε0 aux_sym_3785
  have s1 := Finset.sum_le_sum aux_sym_3898
  have s2 := Finset.sum_le_sum h_step_40165
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (auxDef_11240 n U A C q.1 q.2 : ℝ) *
        (aux_decl_156 p n (a + aux_sym_2291 j) (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) + integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j q.1)) (aux_sym_9676 (U q.2)) +
          ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (auxDef_11240 n U A C q.1 q.2 : ℝ) * aux_decl_156 p n (a + aux_sym_2291 j) (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (auxDef_11240 n U A C q.1 q.2 : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j q.1)) (aux_sym_9676 (U q.2)) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (auxDef_11240 n U A C q.1 q.2 : ℝ) *
          (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        (auxDef_11240 n U A C q.1 q.2 : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j q.1)) (aux_sym_9676 (U q.2)) =
      ∑ m ∈ Finset.range n, ∑ i, (auxDef_11240 n U A C m i : ℝ) * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 j m)) (aux_sym_9676 (U i)) :=
    Finset.sum_product _ _ _
  have aux_sym_7858 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (auxDef_11240 n U A C q.1 q.2 : ℝ) *
        (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U q.2)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ m ∈ Finset.range n, ∑ i, (auxDef_11240 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) *
          integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) * (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) :=
    Finset.sum_product _ _ _
  have aux_sym_755 : (1 - 4 * n * ε) * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) =
      ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ j m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) := by ring
  have aux_sym_6595 : (n : ℝ) * (δ' * (h_step_53115 * p * (measureEnnrealDef p).real Set.univ)) +
      n * (δ' * (((1 + 4 * n) * (p ^ 2 + aux_sym_4949 * p) + (2 * n + 3) * aux_sym_4949 * p ^ 2) * (measureEnnrealDef p).real Set.univ)) =
      δ' * (n * (h_step_53115 * p * (measureEnnrealDef p).real Set.univ +
        ((1 + 4 * n) * (p ^ 2 + aux_sym_4949 * p) + (2 * n + 3) * aux_sym_4949 * p ^ 2) * (measureEnnrealDef p).real Set.univ)) := by ring
  rw [e1, e2, aux_sym_7858]
  linarith

end aux_sym_9833.Cone.AuxNs2527
