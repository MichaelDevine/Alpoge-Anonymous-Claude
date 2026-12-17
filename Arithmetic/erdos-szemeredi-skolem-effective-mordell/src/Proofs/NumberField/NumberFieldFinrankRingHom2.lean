import Proofs.Matrix.MatrixDetComplex30

namespace AuxNs4304

open SchemeGaloisNs NumberField in
def numberFieldFinrankRingHomDef (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : AuxStruct297) [NumberField K] (A : AuxNs4256 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ aux_sym_3628 A σ),
    Module.finrank ℚ K ≤ b → dim A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : AuxNs5604 K) (E : AuxNs79 w), n < E.p → AuxNs6688 A w) → RingHomComplexDerivStruct (U := U) t u → P u.ker

def computableListDef_6 : Prop := ∀ b, ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, numberFieldFinrankRingHomDef b n (matrixDetComplexDef_6 (H n) (R n))

def complexComputableFinsetDef_2 : Prop := ∀ b, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ numberFieldFinrankRingHomDef b n fun {g} Λ => ∃ Λ' ∈ S g, linearMapComplexDef_27 Λ Λ'

end AuxNs4304
