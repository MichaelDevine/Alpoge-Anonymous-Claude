import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs422

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CategoryTheory

variable {K : AlgClosureLoc10} {A B : SchemesCurvesNs602 K}

def IsInjExistsPred (φ : CoreArithmeticNs1034 B →+ CoreArithmeticNs1034 A) : Prop :=
  Function.Injective φ ∧ ∃ f : B.X ⟶ A.X, ∀ Q, (φ Q).hom = Q.hom ≫ f

def IsCoreArithmeticNeZeroPred36 (P : ArtinGaloisNs1088 A (RingHom.id K)) : Prop := ∀ (B : SchemesCurvesNs602 K) (φ : CoreArithmeticNs1034 B →+ CoreArithmeticNs1034 A) (n : ℕ),
  IsInjExistsPred φ → dim B < dim A → n ≠ 0 → ArtinGaloisNs1088.map A (algebraMap K AlgebraicNumbers) rfl (n • P) ∉ φ.range

def IsCoreArithmeticEqZeroPred6 (A : SchemesCurvesNs602 K) : Prop := ∀ (B : SchemesCurvesNs602 K) (φ : CoreArithmeticNs1034 B →+ CoreArithmeticNs1034 A), IsInjExistsPred φ → dim B < dim A → dim B = 0

def IsCoreArithmeticEqPred422 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K) (P : ArtinGaloisNs1088 A (RingHom.id K)),
  (IsCoreArithmeticNeZeroPred36 P → IsAbelianHeightsExistsPred38 P) ∧ (IsCoreArithmeticEqZeroPred6 A → ¬ IsOfFinAddOrder P → IsCoreArithmeticNeZeroPred36 P)

def IsCoreArithmeticExistsPred122 : Prop := (∀ g ≠ 0, ∃ N, IsAbelianHeightsNeZeroPred36 g N) ∧ ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K)
  (e : AlgebraicNumbers →+* ℂ), ∃ k, ∀ N ≠ 0, 16 ∣ N → ∃ m, Nonempty (ArtinGaloisNs422 A (e.comp (algebraMap K AlgebraicNumbers)) (dim A) k N m)

end CoreArithmeticNs2522
