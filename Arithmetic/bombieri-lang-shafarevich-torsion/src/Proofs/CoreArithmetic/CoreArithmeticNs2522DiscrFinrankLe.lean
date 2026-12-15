import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixDetExists

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField in
def IsDiscrFinrankLePred (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ ArtinGaloisNs1088 A σ),
    Module.finrank ℚ K ≤ b → dim A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w) → SchemesCurvesStruct78 (U := U) t u → P u.ker

def IsComputableExistsPred106 : Prop := ∀ b, ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, IsDiscrFinrankLePred b n (IsMatrixDetExistsPred8 (H n) (R n))

def IsComputableCardExistsPred4 : Prop := ∀ b, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ IsDiscrFinrankLePred b n fun {g} Λ => ∃ Λ' ∈ S g, IsPolynomialRingsIffPred28 Λ Λ'

end CoreArithmeticNs2522
