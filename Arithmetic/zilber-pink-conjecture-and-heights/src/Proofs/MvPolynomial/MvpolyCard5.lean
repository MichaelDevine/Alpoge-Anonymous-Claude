import Proofs.MvPolynomial.MvpolyPolyRingHomDefs2
import Proofs.Galois.GaloisIntermediateFieldMvpoly3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H
open MvPolynomial W
open MvpolyPolyNs67 (aux_sym_924)

def auxDef_1208 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q (Q w : ℕ) (B : ℝ), Fintype.card κ ≤ n →
  aux_sym_4818 ω j o o' q Q w B → ∃ d, d ≠ 0 ∧ aux_sym_1830 ((Q + B + 2) ^ c) d ∧ aux_sym_5128 q (ω ∘ j) ((Q + B + 2) ^ c) w (d * (ω o / ω o'))
def auxDef_8112 : Prop := ∀ e, ∃ c, AuxNs5672 e c

end aux_sym_6671.aux_sym_7188.H
