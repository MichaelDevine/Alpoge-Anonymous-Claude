import Proofs.General.AuxModule147

section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs5666
open aux_sym_4157 NumberField Height MvPolynomial Module

variable (G : ℕ → ℕ)

def AuxNs1919 : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ]
    (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), AuxNs4315 g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def AuxNs2010 : Prop := ∀ G G', Lift G G' → numberFieldSumDef_3 G → AuxNs1919 G'

end aux_sym_5167.V.aux_sym_7037.AuxNs5666
