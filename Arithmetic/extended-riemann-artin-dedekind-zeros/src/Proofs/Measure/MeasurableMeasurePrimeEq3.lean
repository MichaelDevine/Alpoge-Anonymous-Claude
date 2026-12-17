module
public import Proofs.Measure.MeasureMatrixZmod11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs4647
open aux_sym_4249 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {n r : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0}

omit [Fact p.Prime] in
private lemma eq_of_nnreal_lem_394 (hUI : U ⊆ aux_decl_165 p) {f : ℝ → ℝ≥0} (hf : ∀ μ ∉ U, f μ = 0) :
    aux_sym_9833.aux_sym_23 p f = f := by
  funext μ
  unfold aux_sym_9833.aux_sym_23
  by_cases h : μ ∈ aux_decl_165 p
  · exact Set.indicator_of_mem h f
  · rw [Set.indicator_of_notMem h, hf μ fun hu => h (hUI hu)]

omit [Fact p.Prime] in
private lemma eq_zero_of_nnreal_lem_58 (x : ℝ≥0) : ∀ μ ∉ U, (x • aux_sym_9676 U) μ = 0 := by
  intro μ hμ
  simp [aux_sym_9676, Set.indicator_of_notMem hμ]

private lemma of_nnreal_lem_483 (hUI : U ⊆ aux_decl_165 p) (a b : ℝ≥0) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a • aux_sym_9676 U)) (aux_sym_9833.aux_sym_23 p (b • aux_sym_9676 U)) =
      (a : ℝ) * b * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  rw [eq_of_nnreal_lem_394 hUI (eq_zero_of_nnreal_lem_58 a), eq_of_nnreal_lem_394 hUI (eq_zero_of_nnreal_lem_58 b), integralPrimeNnrealDef, integralPrimeNnrealDef,
    ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private lemma of_nnreal_lem_197 (hUI : U ⊆ aux_decl_165 p) (b : ℝ≥0) :
    integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (b • aux_sym_9676 U)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal) =
      (b : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  rw [eq_of_nnreal_lem_394 hUI (eq_zero_of_nnreal_lem_58 b), integralPrimeNnrealDef, integralPrimeNnrealDef, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · have hI : μ ∈ aux_decl_165 p := hUI hμ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hI, aux_sym_9676,
      Set.indicator_of_mem hμ]
    ring
  · simp [aux_sym_9676, Set.indicator_of_notMem hμ]

theorem of_measurable_lem_7 (hU : MeasurableSet U) (hUI : U ⊆ aux_decl_165 p) (hc : nnrealDef_51 n c) :
    primeSumDef p n (auxDef_280 r n (aux_sym_9676 U)) (aux_sym_10075 c U) -
        primeSumDef p n (fun i : Fin (r + 1) => (i : ℕ) • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) (aux_sym_10075 c U) =
      primeFinsetSumDef_8 p n (aux_sym_10075 c U) := by
  set I : ℝ := integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) with hI
  unfold primeSumDef aux_sym_9833.Cone.aux_decl_156 auxDef_280 aux_sym_10075 primeFinsetSumDef_8
  have h1 : ∀ (k : ℕ) (i : Fin (r + 1)), ∑ j ∈ Finset.range n,
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((k • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) j)) (aux_sym_9833.aux_sym_23 p (c i j • aux_sym_9676 U)) =
        (k : ℝ) * ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hk : (k • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) j = (k : ℝ≥0) • aux_sym_9676 U := by
      simp [aux_sym_9833.Cone.auxDef_5939, hjn, Nat.cast_smul_eq_nsmul]
    rw [hk, of_nnreal_lem_483 hUI]
    push_cast
    ring
  have h2 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n,
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (c i j • aux_sym_9676 U)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal) =
        ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro i
    exact Finset.sum_congr rfl fun j _ => of_nnreal_lem_197 hUI (c i j)
  simp only [h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.is_lt
  rw [Nat.cast_sub hir, aux_sym_7793]
  ring

end aux_sym_10207.AuxNs829.AuxNs4647
