module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94

@[expose] public section

namespace AuxNs3019.AuxNs4389

theorem aux_iff_lem_1359 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs2798 ρ) {E : Type} [Field E] [Algebra k E]
    (z : Fin (r + 1) → E) {c : E} (hc : c ≠ 0) :
    ω.AuxNs5216 (c • z) ↔ ω.AuxNs5216 z := by
  have aux_sym_8036 : ∀ b, (c • z) b ≠ 0 ↔ z b ≠ 0 := fun b => by simp [hc]
  have h_step_28292 : ∀ b, (fun l => (c • z) l / (c • z) b) = fun l => z l / z b := fun b => by
    funext l
    exact mul_div_mul_left _ _ hc
  unfold AuxNs2798.AuxNs5216
  simp_rw [aux_sym_8036, h_step_28292]

end AuxNs3019.AuxNs4389
