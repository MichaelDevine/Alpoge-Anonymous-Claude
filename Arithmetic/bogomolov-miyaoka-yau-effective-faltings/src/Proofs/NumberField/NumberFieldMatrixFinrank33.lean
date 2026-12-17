import Mathlib.NumberTheory.Height.NumberField
import Proofs.NumberField.NumberFieldMvpolyMatrixEq26

section

open aux_sym_4781.AuxNs326
namespace AuxNs4304

open NumberField Height Matrix Module

variable {g : ℕ}

noncomputable def aux_sym_3115 (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) :
    ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def AuxNs3430 (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ (L : intermediateFieldDef_13) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), aux_sym_3115 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

end AuxNs4304

end

section

open aux_sym_4781.AuxNs6036 aux_sym_4781.AuxNs326
namespace AuxNs4304

theorem of_ring_hom_complex_lem_76 {K : intermediateFieldDef_13} (X : SchemeStruct7 K) (σ : K →+* ℂ) :
    ∃ (U : _) (t : Fin (auxDef_10826 X) → _) (u : _ →+ AuxNs3789 X σ),
      RingHomComplexDerivStruct2 (U := U) t u := by
  obtain ⟨c⟩ := aux_lem_20305 K ⟨X.X, X.grp, X.proper, X.integral⟩
  obtain ⟨u, h⟩ := c.exp σ
  exact ⟨c.U, c.t, u, h.1, h.2, h.3, h.4⟩

end AuxNs4304

end
