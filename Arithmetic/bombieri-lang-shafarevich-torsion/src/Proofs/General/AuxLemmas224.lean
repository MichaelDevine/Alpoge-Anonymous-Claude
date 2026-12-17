module
public import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs2915
open aux_sym_5167.AuxNs416 aux_sym_5167.AuxNs416.AuxNs4790 aux_sym_5167.V Module

variable {k : Type} [Field k] {V : AuxNs4790 k}

variable (A : V.AuxNs84)

theorem aux_lem_25647 (hC : AuxNs3617) {ι : Type} (U : ι → V.X.affineOpens) (hU : ∀ x, ∃ i, x ∈ (U i).1)
    (a : ι → V.K) (ha : ∀ i, A.auxDef_9563 (U i) (a i)) (y : V.K) {m j : ℕ} (hj : j ≤ m) {f : V.K}
    (hf : A.AuxNs6166 m f) :
    algHomDef_203 k (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y) (2 * m) (y ^ j * f) := by
  intro O hO B hB hb
  obtain ⟨x, hx⟩ := hC k V O hO
  obtain ⟨i, hi⟩ := hU x
  have hu := ha i x hi
  have hai : a i ≠ 0 := fun h => hu.1 (by rw [h, zero_div])
  have hreg : f * A.eqn x ^ m * (a i / A.eqn x) ^ m ∈ aux_sym_5398 x :=
    (aux_sym_5398 x).mul_mem (hf x) ((aux_sym_5398 x).pow_mem hu.2.1 m)
  have heq : f * A.eqn x ^ m * (a i / A.eqn x) ^ m = f * a i ^ m := by
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m (A.aux_ne_zero_lem_859 x))]
  rw [heq] at hreg
  have h1 : O.valuation (f * a i ^ m) ≤ 1 := (O.valuation_le_one_iff _).2 (hx _ hreg)
  have h_step_25762 : O.valuation (a i)⁻¹ ≤ B := hb (Sum.inl i)
  have hy : O.valuation y ≤ B := hb (Sum.inr ())
  have hfB : O.valuation f ≤ B ^ m := by
    have hf' : f = f * a i ^ m * ((a i)⁻¹) ^ m := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hai, one_pow, mul_one]
    rw [hf', map_mul, map_pow]
    calc O.valuation (f * a i ^ m) * O.valuation (a i)⁻¹ ^ m ≤ 1 * B ^ m :=
          mul_le_mul' h1 (pow_le_pow_left₀ zero_le h_step_25762 m)
      _ = B ^ m := one_mul _
  rw [map_mul, map_pow, two_mul, pow_add]
  exact mul_le_mul' ((pow_le_pow_left₀ zero_le hy j).trans (pow_le_pow_right₀ hB hj)) hfB

end aux_sym_5167.AuxNs416.AuxNs2915
