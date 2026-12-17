import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace99
import Proofs.Derivation.DerivationMatrixDet44

section

noncomputable section
namespace aux_sym_4781.AuxNs2616.aux_sym_66
open Module aux_sym_4157 Filter AuxNs2616.AuxNs370

def aux_sym_195 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

def AuxNs1230 : Prop := (∀ w x, aux_sym_195 w x = aux_sym_5179 w x) ∧ (∀ q, IsNonarchimedean (aux_sym_195 (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (aux_sym_5179 w x)).Finite ∧ ∑ᶠ w,
    Real.log (aux_sym_5179 w x) = 0 ∧ ∑ᶠ w, |Real.log (aux_sym_5179 w x)| ≤ 2 * ht x

end aux_sym_4781.AuxNs2616.aux_sym_66
