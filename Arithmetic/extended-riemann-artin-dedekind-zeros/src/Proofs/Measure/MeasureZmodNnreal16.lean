module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodPrimeEq60
public import Proofs.Measure.MeasureZmodLog11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3689

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

variable {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' aux_sym_9563 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

theorem of_zmod_lem_100 (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
    (X' : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q' k.1)) (hU : AuxNs2909 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    AuxNs2909 (fun ω k => zmodFinsetDef_18 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((aux_sym_9563 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (aux_sym_9563 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := aux_sym_4249.AuxNs1028.AuxNs1232.aux_lem_17925 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (zmodFinsetDef_18 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, zmodFinsetDef_18]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact aux_lem_19558 h1

end aux_sym_10207.AuxNs3689
