module
public import Proofs.Matrix.MatrixDetLinIndep2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct

namespace AuxNs6036

variable {F : Type} [Field F]

@[instance_reducible] def schemeDef_172 (A : AuxNs6036 F) (W : A.toOver.left.Opens) :
    Algebra F Γ(A.toOver.left, W) :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

end AuxNs6036

def ringHomComplexDef_71 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.schemeDef_172 W
      IsDomain (ℂ ⊗[F] Γ(A.toOver.left, W))

def auxDef_3058 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F), Algebra.trdeg F A.auxDef_212 ≤ A.dim

def ringHomComplexDef_59 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.schemeDef_172 W
      Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ A.dim

def matrixDetRingHomDef_9 : Prop :=
  ∀ (F : Type) [Field F] (A : AuxNs6036 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AuxNs6036.complex_deriv_aux t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.aux_sym_7692 u N M z)).left ⁻¹ᵁ W) →
      ∃ (s : Fin A.dim → Γ(A.toOver.left, W)) (L : (Fin A.dim → ℂ) ≃L[ℂ] (Fin A.dim → ℂ)),
        HasStrictFDerivAt (fun z i =>
          AuxNs6036.aux_sym_3936 (Additive.toMul (A.aux_sym_7692 u N M z)).left W (s i))
          (L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ)) z₀

def auxDef_1584 : Prop :=
  ringHomComplexDef_71 → auxDef_3058 → ringHomComplexDef_59

def auxDef_9829 : Prop :=
  ringHomComplexDef_71 → ringHomComplexDef_59 → matrixDetRingHomDef_9 → matrixDetLinIndepDef_7

end aux_sym_5167.aux_sym_6953
