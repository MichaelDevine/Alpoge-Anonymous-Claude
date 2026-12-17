import Mathlib

namespace SchemeGaloisNs

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Height
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def aux_sym_34 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev aux_sym_4014 := AlgebraicClosure ℚ

abbrev AuxStruct297 := IntermediateField ℚ aux_sym_4014

noncomputable abbrev AuxNs181 (k : AuxStruct297) := aux_sym_34 (k : Set aux_sym_4014)

def ringHomPrimeNormDef_7 {p : ℕ} [Fact p.Prime] (e : aux_sym_4014 →+* PadicAlgCl p) (q : ℕ) (g : RingAut aux_sym_4014) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure AuxNs4256 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AuxNs4256.grp AuxNs4256.proper AuxNs4256.integral

section AuxNs934
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev schemeRingHomDef_27 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (schemeRingHomDef_27 i)

noncomputable def schemeRingHomDef_32 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (schemeRingHomDef_27 ψ) (by
    simp only [Over.mk_hom, schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end AuxNs934

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : AuxNs4256 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def aux_sym_3628 (A : AuxNs4256 F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : AuxNs4256 F) (i : F →+* R) : AddCommGroup (aux_sym_3628 A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def aux_sym_3628.hom {A : AuxNs4256 F} {i : F →+* R} (P : aux_sym_3628 A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def aux_sym_3628.aux_decl_92 {A : AuxNs4256 F} {i : F →+* R} (P : aux_sym_3628 A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem aux_sym_3628.ext {A : AuxNs4256 F} {i : F →+* R} {P Q : aux_sym_3628 A i} (h : P.aux_decl_92 = Q.aux_decl_92) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def aux_sym_3628.map (A : AuxNs4256 F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : aux_sym_3628 A i →+ aux_sym_3628 A i' where
  toFun P := Additive.ofMul (schemeRingHomDef_32 ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (schemeRingHomDef_32 ψ h)
  map_add' P Q := MonObj.comp_mul (schemeRingHomDef_32 ψ h) P.hom Q.hom

noncomputable def dim (A : AuxNs4256 F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : AuxStruct297}

abbrev AuxStruct92 (A : AuxNs4256 K) : Type := aux_sym_3628 A (algebraMap K aux_sym_4014)

theorem ring_hom_alg_hom_eq_lem_40 (g : AuxNs181 K) : (g.1 : aux_sym_4014 →+* aux_sym_4014).comp (algebraMap K aux_sym_4014) = algebraMap K aux_sym_4014 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AuxNs4256 K) : DistribMulAction (AuxNs181 K) (AuxStruct92 A) where
  smul g P := aux_sym_3628.map A (g.1 : aux_sym_4014 →+* aux_sym_4014) (ring_hom_alg_hom_eq_lem_40 g) P
  one_smul P := by
    apply aux_sym_3628.ext
    show schemeRingHomDef_27 (RingHom.id aux_sym_4014) ≫ P.aux_decl_92 = _
    simp [schemeRingHomDef_27]
  mul_smul g h P := by
    apply aux_sym_3628.ext
    show schemeRingHomDef_27 ((g.1 : aux_sym_4014 →+* aux_sym_4014).comp (h.1 : aux_sym_4014 →+* aux_sym_4014)) ≫ P.aux_decl_92 =
      schemeRingHomDef_27 (g.1 : aux_sym_4014 →+* aux_sym_4014) ≫ schemeRingHomDef_27 (h.1 : aux_sym_4014 →+* aux_sym_4014) ≫ P.aux_decl_92
    simp [schemeRingHomDef_27]
  smul_zero g := map_zero (aux_sym_3628.map A _ (ring_hom_alg_hom_eq_lem_40 g))
  smul_add g := map_add (aux_sym_3628.map A _ (ring_hom_alg_hom_eq_lem_40 g))
abbrev AuxNs5604 (K : AuxStruct297) := HeightOneSpectrum (𝓞 K)

structure AuxNs79 (w : AuxNs5604 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : aux_sym_4014 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : aux_sym_4014)‖ < 1

attribute [instance] AuxNs79.prime

def aux_sym_4569 (w : AuxNs5604 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def auxDef_11916 (w : AuxNs5604 K) (g : AuxNs181 K) : Prop := ∃ E : AuxNs79 w, ringHomPrimeNormDef_7 E.e 1 g.1

def auxDef_9939 (A : AuxNs4256 K) (w : AuxNs5604 K) (g : AuxNs181 K) : Prop :=
  ∀ (n : ℕ) (P : AuxStruct92 A), ¬ aux_sym_4569 w n → n • P = 0 → g • P = P

def AuxNs6688 (A : AuxNs4256 K) (w : AuxNs5604 K) : Prop := ∀ g, auxDef_11916 w g → auxDef_9939 A w g

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure RingHomComplexDerivStruct {F : AuxStruct297} {X : AuxNs4256 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ aux_sym_3628 X σ) : Prop where
  surj : Function.Surjective u
  aux_sym_5811 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).aux_decl_92 V s) {z | ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).aux_decl_92 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).aux_decl_92 U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

end SchemeGaloisNs
