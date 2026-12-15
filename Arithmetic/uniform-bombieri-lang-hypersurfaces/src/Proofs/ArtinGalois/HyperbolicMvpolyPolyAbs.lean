import Proofs.SchemesCurves.HyperbolicHyperbolicFinite
import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14

open MvPolynomial

namespace Arithmetic2.Hyperbolic

def MvpolyPolyAbsStruct42 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  NoEntireCurve {y : Space2 N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def MvpolyPolyAbsStruct24 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G ∪ H, ∃ e, g.IsHomogeneous e) →
  IsPolynomialRingsExistsPred476 {y : Space2 N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | (∀ g ∈ G, aeval x.rep g = 0) ∧ ∃ h ∈ H, aeval x.rep h ≠ 0}.Finite

def IsArtinGaloisEqPred678 : Prop :=
  WittSubspaceNs904.MvpolyPolyAbsStruct34 → MvpolyPolyAbsStruct2 → AbsStruct28 → MvpolyPolyAbsStruct42

def IsArtinGaloisEqPred1710 : Prop := WittSubspaceNs904.MvpolyPolyAbsStruct34 → MvpolyPolyAbsStruct2 → MvpolyPolyAbsStruct4 → MvpolyPolyAbsStruct24

end Arithmetic2.Hyperbolic
