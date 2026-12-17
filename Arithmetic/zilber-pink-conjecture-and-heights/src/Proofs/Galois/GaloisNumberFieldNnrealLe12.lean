module
public import Proofs.Measure.MeasureGaloisNumberField347
public import Proofs.Measure.MeasureGaloisNumberField377

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs5876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

theorem aux_le_lem_6236 (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) (hc : 1000 ≤ c) {P v : ℕ} (hP : (P : ℝ) ≤ sc.T)
    (aux_sym_6589 : v ≤ P) :
    aux_sym_297 (fun o => w.algHomDef_175 1 (w.auxDef_6287 1 aux_sym_7877.X (fun o => ((v : ℤ) : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o)) o ≠
      w.algHomDef_175 1 aux_sym_7877.X o + ((v : ℤ) : 𝓞 L) * w.algHomDef_175 1 (aux_sym_7877.U (.inr aux_sym_7877.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have hv' : |((v : ℤ))| ≤ ((P : ℕ) : ℤ) + 2 := by
    rw [abs_of_nonneg (by positivity)]
    omega
  refine (AuxNs6897.card_le_lem_367 aux_sym_7877 (v : ℤ) hv').trans ?_
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := aux_sym_7877.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have hP2 : (P : ℝ) + 2 ≤ 2 * sc.T := by linarith
  have hN := aux_sym_7877.log_card_fld_4.1
  have hc' : 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T ^ c := by
    calc 2 * sc.T ^ 2 * sc.T ^ 901 ≤ sc.T * sc.T ^ 2 * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 904 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_step_18917 : (0 : ℝ) < sc.T ^ 901 := by positivity
  rw [div_le_iff₀ h_step_7190, inv_mul_eq_div, le_div_iff₀ h_step_18917]
  push_cast
  have hQ : (0 : ℝ) ≤ aux_sym_4014 (.inr aux_sym_7877.j) := Nat.cast_nonneg _
  calc (Fintype.card w.D : ℝ) * ((P + 2) * aux_sym_4014 (.inr aux_sym_7877.j)) * sc.T ^ 901
        = ((Fintype.card w.D : ℝ) * (P + 2)) * sc.T ^ 901 * aux_sym_4014 (.inr aux_sym_7877.j) := by ring
    _ ≤ (sc.T * (2 * sc.T)) * sc.T ^ 901 * aux_sym_4014 (.inr aux_sym_7877.j) := by gcongr
    _ = 2 * sc.T ^ 2 * sc.T ^ 901 * aux_sym_4014 (.inr aux_sym_7877.j) := by ring
    _ ≤ sc.T ^ c * aux_sym_4014 (.inr aux_sym_7877.j) := by gcongr
    _ = aux_sym_4014 (.inr aux_sym_7877.j) * sc.T ^ c := by ring
    _ ≤ N := hN

end aux_sym_9833.Field.AuxNs305.AuxNs5876
