module
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasurePrimeEventuallyEq4
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureMatrixEq10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.MeasurableMeasureNs77
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

theorem measurable_lem_83 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (aux_sym_9676 U) :=
  measurable_real_toNNReal.indicator hU

theorem aux_le_lem_4390 {U : Set ℝ} {lo hi : ℝ} (h_step_52389 : U ⊆ Set.Icc lo hi) (μ : ℝ) : aux_sym_9676 U μ ≤ hi.toNNReal := by
  unfold aux_sym_9676
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (h_step_52389 h).2
  · rw [Set.indicator_of_notMem h]
    positivity

theorem of_measurable_nnreal_lem_11 {U : Set ℝ} (hU : MeasurableSet U) {lo hi : ℝ} (h_step_52389 : U ⊆ Set.Icc lo hi)
    {f : ℕ → ℝ≥0} (hf1 : ∀ i, f i ≤ 1) (aux_sym_8343 : ∀ i, f (i + 1) ≤ f i) (aux_sym_706 : ∀ i, n ≤ i → f i = 0) :
    AuxNs5949 n fun i => f i • aux_sym_9676 U := by
  refine ⟨fun i => (measurable_lem_83 hU).const_smul _, ⟨hi.toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc f i * aux_sym_9676 U μ ≤ 1 * aux_sym_9676 U μ := mul_le_mul_of_nonneg_right (hf1 i) (by positivity)
      _ ≤ hi.toNNReal := by rw [one_mul]; exact aux_le_lem_4390 h_step_52389 μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (aux_sym_8343 i) (by positivity)
  · funext μ
    simp [aux_sym_706 i hi']

theorem finset_sum_lem_17 {m n : ℕ} (hm : m < n) (F : ℕ → ℝ) (A B : ℝ)
    (hF : ∀ i, F i = if i < m then A else if i = m then B else 0) :
    ∑ i ∈ Finset.range n, F i = m * A + B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with h | h
    · rw [ih h, hF n]
      simp [show ¬n < m by omega, show n ≠ m by omega]
    · obtain rfl : m = n := by omega
      have hs : ∑ i ∈ Finset.range m, F i = m * A := by
        rw [Finset.sum_congr rfl (g := fun _ => A) fun i hi => by simp [hF i, Finset.mem_range.1 hi]]
        simp
      rw [hs, hF m]
      simp

omit [Fact p.Prime] in
theorem eq_of_nnreal_lem_391 [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : integralPrimeNnrealDef p γ γ' = integralPrimeNnrealDef p γ' γ := by
  unfold integralPrimeNnrealDef
  simp only [mul_comm]

theorem aux_lem_31717 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (i : ℕ) : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨(ha.1 i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold aux_sym_9833.aux_sym_23
  by_cases h : μ ∈ aux_decl_165 p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; positivity

theorem eq_of_nnreal_lem_433 {x y z : ℕ → ℝ → ℝ≥0} (hx : AuxNs5949 n x) (hy : AuxNs5949 n y) (hz : AuxNs5949 n z)
    (θ : ℝ≥0) : aux_decl_156 p n (θ • x + y) z = θ * aux_decl_156 p n x z + aux_decl_156 p n y z := by
  unfold aux_decl_156
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : aux_sym_9833.aux_sym_23 p ((θ • x + y) i) = θ • aux_sym_9833.aux_sym_23 p (x i) + aux_sym_9833.aux_sym_23 p (y i) := by
    unfold aux_sym_9833.aux_sym_23
    funext μ
    by_cases h : μ ∈ aux_decl_165 p <;> simp [h]
  have h_step_31109 : aux_sym_5666 p (θ • aux_sym_9833.aux_sym_23 p (x i)) := by
    obtain ⟨h1, B, hB⟩ := aux_lem_31717 (p := p) hx i
    refine ⟨h1.const_smul θ, θ * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) (by positivity)
  rw [hc, eq_of_nnreal_lem_391, eq_of_nnreal_lem_165 h_step_31109 (aux_lem_31717 hy i) (aux_lem_31717 hz i), eq_of_nnreal_lem_391,
    eq_of_nnreal_lem_391 (aux_sym_9833.aux_sym_23 p (z i)) (aux_sym_9833.aux_sym_23 p (y i))]
  congr 1
  unfold integralPrimeNnrealDef
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

end aux_sym_9833.MeasurableMeasureNs77
