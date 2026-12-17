module
public import Proofs.Scheme.SchemeSheafNumberField3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry NumberField Module

def sheafNumberFieldFinrankDef_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : AuxNs4306 k)
    (D : V.X.IdealSheafData), AuxNs4531 D →
  ∀ (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.sheafIdealAlgHomDef D a (ω i)) →
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
  ∀ P : V.AuxStruct13 F, P.pt ∉ Z → P.pt ∉ D.support →
  ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), AuxNs4306.algHomDef_65 P V.coord y →
    AuxNs4306.algHomDef_65 P ω z →
    Height.logHeight z / finrank k F ≤ V.finrankSumDef D y +
      (Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|) +
      (a + ε) * (Height.logHeight y / finrank k F) + C

def auxDef_3618 : Prop := aux_sym_4157.auxDef_11775 → sheafNumberFieldFinrankDef_2

end aux_sym_5167.V.aux_sym_956
