module
public import Proofs.NumberField.NumberFieldMvpoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs417 aux_sym_5167.V.aux_sym_7037

namespace NumberFieldMvpolyNs6

private theorem aux_le_lem_1773 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : 1 ≤ G b :=
  (Nat.one_le_pow _ _ (by omega)).trans (hG.2 b)

end NumberFieldMvpolyNs6

open NumberFieldMvpolyNs6 in
theorem aux_lem_22135 : auxDef_4760 := by
  intro h_step_16045 G d hG hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ hd x v h0 aux_sym_6395 aux_sym_6589 h_step_25268
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have hB : aux_sym_5167.V.AuxNs3104.AuxNs203 S d (1 / (n + 1)) (G (n + d)) (G (n + d)) :=
    h_step_16045 S d _ _ _ (by positivity) (aux_le_lem_1773 hG _) (Nat.cast_nonneg _)
      fun lead hlead => hN S lead n d hlead hn hρ
  exact hB F hd x v ⟨h0, aux_sym_6395, aux_sym_6589, h_step_25268⟩

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
