module
public import Proofs.Integration.IntegralIntermediateFieldNumberFieldDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module

structure AuxNs6036 (F : Type) [Field F] where
  toOver : Over (Spec (.of F))
  grp : GrpObj toOver
  proper : IsProper toOver.hom
  integral : GeometricallyIntegral toOver.hom

attribute [instance] AuxNs6036.grp AuxNs6036.proper AuxNs6036.integral

namespace AuxNs6036

variable {F : Type} [Field F]

abbrev schemeDef_53 {R : Type} [CommRing R] (i : F →+* R) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom i))

instance (A : AuxNs6036 F) : IsCommMonObj A.toOver :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.toOver

def aux_decl_252 (A : AuxNs6036 F) {R : Type} [CommRing R] (i : F →+* R) : Type :=
  Additive (schemeDef_53 i ⟶ A.toOver)

open MonObj in
instance (A : AuxNs6036 F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.aux_decl_252 i) :=
  inferInstanceAs (AddCommGroup (Additive (schemeDef_53 i ⟶ A.toOver)))

def schemeRingHomDef_20 (A : AuxNs6036 F) {R R' : Type} [CommRing R] [CommRing R'] {i : F →+* R}
    {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') : A.aux_decl_252 i →+ A.aux_decl_252 i' where
  toFun P := Additive.ofMul ((Over.homMk (U := schemeDef_53 i') (V := schemeDef_53 i)
    (Spec.map (CommRingCat.ofHom ψ)) (by
      simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])) ≫ Additive.toMul P)
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' P Q := congrArg Additive.ofMul (MonObj.comp_mul _ (Additive.toMul P) (Additive.toMul Q))

def dim (A : AuxNs6036 F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat

instance (A : AuxNs6036 F) : IsIntegral A.toOver.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom

abbrev auxDef_212 (A : AuxNs6036 F) : Type := A.toOver.left.functionField

instance (A : AuxNs6036 F) : Nonempty (⊤ : A.toOver.left.Opens) :=
  ⟨⟨(inferInstance : Nonempty A.toOver.left).some, trivial⟩⟩

instance (A : AuxNs6036 F) : Algebra F A.auxDef_212 :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.germToFunctionField ⊤).hom.toAlgebra

open Classical in
def aux_sym_3936 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure complex_deriv_aux {A : AuxNs6036 F} {σ : F →+* ℂ} {I : Type} [Fintype I]
    {U : A.toOver.left.Opens} (t : I → Γ(A.toOver.left, U)) (u : (I → ℂ) →+ A.aux_decl_252 σ) : Prop where
  surjective : Function.Surjective u
  aux_sym_4241 : ∀ (V : A.toOver.left.Opens) (s : Γ(A.toOver.left, V)),
    IsOpen {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => aux_sym_3936 (Additive.toMul (u z)).left V s)
      {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ V}
  zero_mem : ⊤ ≤ (Additive.toMul (u 0)).left ⁻¹ᵁ U
  hasFDerivAt : HasFDerivAt (fun z i => aux_sym_3936 (Additive.toMul (u z)).left U (t i))
    (ContinuousLinearMap.id ℂ (I → ℂ)) 0

def matrixDetRingHomDef_5 (A : AuxNs6036 F) (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) :
    Prop :=
  ∃ (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
    (u : (Fin A.dim → ℂ) →+ A.aux_decl_252 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ),
    complex_deriv_aux t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def matrixRingHomComplexDef_12 (A : AuxNs6036 F) : Prop :=
  ∃ (σ : F →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), AuxNs1421 Ω ∧ A.matrixDetRingHomDef_5 σ Ω

section NumberField

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

abbrev algHomDef_191 (A : AuxNs6036 K) : Type := A.aux_decl_252 (algebraMap K (AlgebraicClosure ℚ))

def aux_sym_5431 (A : AuxNs6036 K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.algHomDef_191 →+ A.algHomDef_191 :=
  A.schemeRingHomDef_20 (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)

def AuxNs3302 (w : HeightOneSpectrum (𝓞 K)) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicClosure ℚ →+* PadicAlgCl p),
    (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicClosure ℚ)‖ < 1) ∧
    ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1

def algHomDef_122 (A : AuxNs6036 K) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x), AuxNs3302 w γ →
    ∀ (n : ℕ) (P : A.algHomDef_191), (n : 𝓞 K) ∉ w.asIdeal → n • P = 0 → A.aux_sym_5431 γ hγ P = P

def algHomDef_216 (A : AuxNs6036 K) (n : ℕ) {L : Type} [Field L] [Algebra K L]
    (j : L →ₐ[K] AlgebraicClosure ℚ) : Prop :=
  ∀ (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x),
    (∀ x : L, γ (j x) = j x) → ∀ P : A.algHomDef_191, n • P = 0 → A.aux_sym_5431 γ hγ P = P

end NumberField

end AuxNs6036

def IsCompositumInternal {K L E E' : Type} [Field K] [Field L] [Field E] [Field E'] (a : K →+* L) (b : K →+* E)
    (c : L →+* E') (φ : E →+* E') : Prop :=
  φ.comp b = c.comp a ∧
    (letI := b.toAlgebra; letI := c.toAlgebra
      ∀ (n : ℕ) (x : Fin n → E), LinearIndependent K x → LinearIndependent L (φ ∘ x)) ∧
    Subfield.closure (Set.range c ∪ Set.range φ) = ⊤

end aux_sym_5167.aux_sym_6953
