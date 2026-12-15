import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem artin_galois_eq_lem_160 : IsMatrixLinearEqPred1272 := by
  intro hA Ω V V' _ _ _ _ _ L _ _ t ht τ ν S f p w α n hτ hS h_deg_eq_hyp_4 hp core_arithmetic_exists_lem_630
  have IsExpNormAbsExistsPred2 := hA.mean L Ω t ht
  have absDef_460 := hA.degree L Ω t ht V V' V'
  have hle : ∀ i, S i ≤ S 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hS i]; exact inf_le_left.trans ih
  have core_arithmetic_eq_lem_9348 : ∀ i, MatrixLinearLocalNs τ (S i) := fun i => absDef_460.sub τ (S 0) (S i) hτ (hle i)
  have key : ∀ i < n, integrable_integral_eq_of_tendsto_lem p * w i ≤
      submoduleDef_78 (ν i) ((S i).map (f i)) + (submoduleDef_78 τ (S (i + 1)) - submoduleDef_78 τ (S i)) := by
    intro i hi
    have q := absDef_460.schemes_curves_prop_lem_1224 τ (f i) (S i) (core_arithmetic_eq_lem_9348 i)
    rw [← hS i] at q
    have d := (hA.degree L Ω t ht V' V' V').drop_eq (ν i) (fun b => coreArithmeticDef_68 (τ b) (f i) (S i)) ((S i).map (f i)) (core_arithmetic_exists_lem_630 i hi).1 q.1
    have hs : ConvexMeasureNs18 (w i • p) := ConvexMeasureNs18.map₂ IsExpNormAbsExistsPred2.both (fun x _ => w i * x) (by simp) hp hp
    have hm := IsExpNormAbsExistsPred2.val_fld_2324.mono IsExpNormAbsExistsPred2.both hs d.1 fun b => by
      have := (core_arithmetic_exists_lem_630 i hi).2 b
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_comm (p b) (w i)]
    rw [IsExpNormAbsExistsPred2.val_fld_2324.smul _ _ hp, ← d.2, q.2] at hm
    linarith [mul_comm (integrable_integral_eq_of_tendsto_lem p) (w i)]
  have hsum : integrable_integral_eq_of_tendsto_lem p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, submoduleDef_78 (ν i) ((S i).map (f i)) + (submoduleDef_78 τ (S n) - submoduleDef_78 τ (S 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => submoduleDef_78 τ (S i)) n, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => key i (Finset.mem_range.1 hi)
  obtain ⟨N, r, e, he, -⟩ := hτ.2
  have : FiniteDimensional Ω (S 0) := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hr : finrank Ω (S n) ≤ finrank Ω (S 0) := Submodule.finrank_mono (hle n)
  have hr' : (finrank Ω (S n) : ℝ) ≤ finrank Ω (S 0) := by exact_mod_cast hr
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ finrank Ω (S n) := Nat.cast_nonneg _
  have h0 := h_deg_eq_hyp_4 (S n) (hle n)
  have h1 : α * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
  have h2 : |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * finrank Ω (S 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  linarith

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
