import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_691 : auxDef_9192 := by
  intro hA Ω V V' _ _ _ _ _ L _ _ t ht τ ν S f p w α n hτ hS h_step_34474 hp aux_sym_5024
  have aux_sym_9774 := hA.mean L Ω t ht
  have aux_sym_8582 := hA.degree L Ω t ht V V' V'
  have hle : ∀ i, S i ≤ S 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hS i]; exact inf_le_left.trans ih
  have aux_sym_4105 : ∀ i, AuxNs1126 τ (S i) := fun i => aux_sym_8582.sub τ (S 0) (S i) hτ (hle i)
  have key : ∀ i < n, aux_sym_181 p * w i ≤
      aux_sym_2348 (ν i) ((S i).map (f i)) + (aux_sym_2348 τ (S (i + 1)) - aux_sym_2348 τ (S i)) := by
    intro i hi
    have q := aux_sym_8582.aux_sym_8109 τ (f i) (S i) (aux_sym_4105 i)
    rw [← hS i] at q
    have d := (hA.degree L Ω t ht V' V' V').drop_eq (ν i) (fun b => aux_decl_310 (τ b) (f i) (S i)) ((S i).map (f i)) (aux_sym_5024 i hi).1 q.1
    have hs : AuxNs46 (w i • p) := AuxNs46.map₂ aux_sym_9774.both (fun x _ => w i * x) (by simp) hp hp
    have hm := aux_sym_9774.fld_1035.mono aux_sym_9774.both hs d.1 fun b => by
      have := (aux_sym_5024 i hi).2 b
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_comm (p b) (w i)]
    rw [aux_sym_9774.fld_1035.smul _ _ hp, ← d.2, q.2] at hm
    linarith [mul_comm (aux_sym_181 p) (w i)]
  have hsum : aux_sym_181 p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, aux_sym_2348 (ν i) ((S i).map (f i)) + (aux_sym_2348 τ (S n) - aux_sym_2348 τ (S 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_range_sub (fun i => aux_sym_2348 τ (S i)) n, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => key i (Finset.mem_range.1 hi)
  obtain ⟨N, r, e, he, -⟩ := hτ.2
  have : FiniteDimensional Ω (S 0) := he ▸ FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have hr : finrank Ω (S n) ≤ finrank Ω (S 0) := Submodule.finrank_mono (hle n)
  have hr' : (finrank Ω (S n) : ℝ) ≤ finrank Ω (S 0) := by exact_mod_cast hr
  have aux_sym_1930 : (0 : ℝ) ≤ finrank Ω (S n) := Nat.cast_nonneg _
  have h0 := h_step_34474 (S n) (hle n)
  have h1 : α * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) :=
    mul_le_mul_of_nonneg_right (le_abs_self α) (by linarith)
  have h2 : |α| * ((finrank Ω (S 0) : ℝ) - finrank Ω (S n)) ≤ |α| * finrank Ω (S 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
  linarith

end aux_sym_5167.AuxNs6291.AuxNs417
