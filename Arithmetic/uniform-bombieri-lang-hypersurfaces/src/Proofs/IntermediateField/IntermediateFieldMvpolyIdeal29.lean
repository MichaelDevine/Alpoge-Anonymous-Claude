import Proofs.General.AuxModule88
import Proofs.General.AuxLemmas1054
import Proofs.General.AuxEqLemmas21
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs12
import Proofs.General.AuxModule83
import Proofs.Galois.GaloisIntermediateFieldValuationEq
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq6
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq8
import Proofs.NumberField.NumberFieldPlaceValuation
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField aux_sym_10583 AuxNs AuxNs6474 aux_sym_1217.aux_sym_7037
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace AuxNs5378

def AuxNs30 {σ : Type} (g : ℕ) (P : MvPolynomial σ aux_sym_7787) : Prop := P.totalDegree ≤ g ∧ ∀ m, AuxStruct196 g (P.coeff m)
def AuxNs620 {σ : Type} (g : ℕ) (I : Ideal (MvPolynomial σ aux_sym_7787)) : Prop := I = Ideal.span {P ∈ I | AuxNs30 g P}
def AuxNs547 {σ k : Type} [Field k] (g : ℕ) (I : Ideal (MvPolynomial σ k)) : Prop := I = Ideal.span {P ∈ I | P.totalDegree ≤ g}
def aux_sym_235 {Ω τ : Type} [Field Ω] [Algebra aux_sym_7787 Ω] (y : τ → Ω) (g : ℕ) (a : Ω) : Prop :=
  ∃ P : MvPolynomial (Option τ) aux_sym_7787, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
section
variable {σ K K' : Type} [Field K] [Algebra aux_sym_7787 K] [Field K'] [Algebra aux_sym_7787 K'] (g : ℕ)
def AuxNs1704 [Fintype σ] (a : σ → K) : Prop := card σ ≤ g ∧ AuxNs620 g (aux_sym_407 aux_sym_7787 a)
def AuxNs7 (w : σ → K) (a : K) : Prop := ∃ p q, AuxNs30 g p ∧ AuxNs30 g q ∧ aeval w q ≠ 0 ∧ aeval w q * a = aeval w p
def aux_sym_10453 (z : σ → K) (z' : σ → K') : Prop := ∀ P, AuxNs30 g P → (aeval z P = 0 ↔ aeval z' P = 0)
def aux_sym_7622 (S : Set (σ → K)) : Prop := ∀ z z', aux_sym_10453 g z z' → z ∈ S → z' ∈ S
def aux_sym_11009 (p : Ideal (MvPolynomial σ aux_sym_7787)) (z : σ → K) : Prop := p ≤ aux_sym_407 aux_sym_7787 z ∧ ∀ P, AuxNs30 g P → aeval z P = 0 → P ∈ p
end
def aux_sym_9676 {ι : Type} [Fintype ι] (a : ι → aux_sym_7787) : ℝ≥0∞ := ENNReal.ofReal (aux_decl_372 a)
section
end

end AuxNs5378
