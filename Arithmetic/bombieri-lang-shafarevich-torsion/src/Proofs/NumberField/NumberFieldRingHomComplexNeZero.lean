import Proofs.NumberField.NumberFieldMatrixFinrank28
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.aux_sym_6953.AuxNs4886
open scoped ENNReal NNReal Classical

namespace NumberFieldRingHomNs
variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F] {a : L →+* aux_sym_7787} {ψ : K →+* F} {g : ℕ}
theorem mono {m : AuxNs1953 L K g} {H H' : ℝ} (l : H ≤ H') (h : auxDef_326 m H) : auxDef_326 m H' := by
  obtain ⟨L₁, _, _, b, h⟩ := h
  exact ⟨L₁, inferInstance, inferInstance, b, fun L' K' _ _ _ _ _ c e => (h L' K' c e).imp fun _ p => ⟨p.1, p.2.1, p.2.2.trans l⟩⟩
theorem aux_sym_65 (m : AuxNs1953 L K g) : (m.coeff : K) ≠ 0 := fun e => m.coeff_ne_zero (Subtype.ext e)
theorem aux_decl_198 (al : AuxNs2346) (aux_sym_1303 : AuxNs1853) (h : AuxNs3603 a ψ) (m : AuxNs1953 L K g) : AuxNs146 aux_sym_7787 (fun j => ψ (m.coord j)) ∧
    ∀ σ : aux_sym_7787 →+* ℂ, ringHomComplexEnnrealDef σ (ψ m.coeff) (fun j => ψ (m.coord j)) = m.integralRingHomAlgHomDef (σ.comp a) :=
  have p := (al L K g).1 m
  have q := aux_sym_1303 L K F a ψ h g (m.coeff : K) fun j => (m.coord j : K)
  ⟨q.1.1 p.1, fun σ => (q.2 p.1 (aux_sym_65 m) σ).trans (p.2 _)⟩
theorem aux_sym_7269 {g C : ℕ} (aux_sym_6713 : g ≠ 0) (h : C + 1 ≤ ack 28 (g + 5)) : C + 1 ≤ ack 31 g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero aux_sym_6713
  have a : 28 + 1 + n < ack (28 + 1) n := add_lt_ack _ _
  have b : n + 1 + 5 ≤ ack (28 + 1) n := le_trans (show n + 1 + 5 ≤ 28 + 1 + n by omega) a.le
  exact h.trans ((ack_mono_right 28 b).trans ((ack_succ_succ 28 n).ge.trans (ack_mono_left (n + 1) (show 28 + 1 ≤ 31 by omega))))
def AuxNs1460 : Prop := ∃ (R M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ), (AuxNs585 M₂ fun g M => C₂ g M) ∧
  ∀ g, 0 < R g ∧ Even (R g) ∧ M₂ (8 * g) ∣ R g ∧ C₂ (8 * g) (R g) + 1 ≤ ack 28 (g + 5)
end NumberFieldRingHomNs
end aux_sym_3085.P
