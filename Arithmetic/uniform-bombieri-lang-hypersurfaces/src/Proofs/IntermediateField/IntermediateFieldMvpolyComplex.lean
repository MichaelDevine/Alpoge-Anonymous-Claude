import Proofs.Scheme.SchemeSheafIntermediateField2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8

open MvPolynomial

namespace aux_sym_5167.AuxNs5459

def intermediateFieldMvpolyComplexDef_7 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  NoEntireCurve2 {y : AuxStruct22 N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite

def intermediateFieldMvpolyComplexDef_2 : Prop := ∀ (k : Type) [Field k] [CharZero k] [Algebra k ℂ] (N : ℕ)
  (G H : Set (MvPolynomial (Fin N) k)), (⊤ : IntermediateField ℚ k).FG → (∀ g ∈ G ∪ H, ∃ e, g.IsHomogeneous e) →
  HyperbolicModuloInternal {y : AuxStruct22 N | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} {y | ∀ h ∈ H, aeval y h = 0} →
  ∀ (F : Type) [Field F] [Algebra k F] [FiniteDimensional k F],
    {x : Projectivization F (Fin N → F) | (∀ g ∈ G, aeval x.rep g = 0) ∧ ∃ h ∈ H, aeval x.rep h ≠ 0}.Finite

def auxDef_4196 : Prop :=
  AuxNs5216.intermediateFieldMvpolyAevalDef_9 → auxDef_128 → complexDef_145 → intermediateFieldMvpolyComplexDef_7

def auxDef_10975 : Prop := AuxNs5216.intermediateFieldMvpolyAevalDef_9 → auxDef_128 → mvpolyComplexAevalDef_3 → intermediateFieldMvpolyComplexDef_2

end aux_sym_5167.AuxNs5459
