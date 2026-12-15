import Mathlib

namespace SchemesCurvesGaloisNs4

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Height
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def ConvexMeasureConeNs2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

abbrev AlgClosureLoc10 := IntermediateField ℚ AlgebraicNumbers

noncomputable abbrev CoreArithmeticNs92 (k : AlgClosureLoc10) := ConvexMeasureConeNs2 (k : Set AlgebraicNumbers)

def IsNormAbsPrimeLePred {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgebraicNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure SchemesCurvesNs602 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] SchemesCurvesNs602.grp SchemesCurvesNs602.proper SchemesCurvesNs602.integral

section SchemesCurvesNs112
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap i)

noncomputable def schemesCurvesDef_860 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMap ψ) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end SchemesCurvesNs112

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : SchemesCurvesNs602 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def ArtinGaloisNs1088 (A : SchemesCurvesNs602 F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : SchemesCurvesNs602 F) (i : F →+* R) : AddCommGroup (ArtinGaloisNs1088 A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def ArtinGaloisNs1088.hom {A : SchemesCurvesNs602 F} {i : F →+* R} (P : ArtinGaloisNs1088 A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def ArtinGaloisNs1088.artinGaloisDef_16 {A : SchemesCurvesNs602 F} {i : F →+* R} (P : ArtinGaloisNs1088 A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem ArtinGaloisNs1088.ext {A : SchemesCurvesNs602 F} {i : F →+* R} {P Q : ArtinGaloisNs1088 A i} (h : P.artinGaloisDef_16 = Q.artinGaloisDef_16) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def ArtinGaloisNs1088.map (A : SchemesCurvesNs602 F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : ArtinGaloisNs1088 A i →+ ArtinGaloisNs1088 A i' where
  toFun P := Additive.ofMul (schemesCurvesDef_860 ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (schemesCurvesDef_860 ψ h)
  map_add' P Q := MonObj.comp_mul (schemesCurvesDef_860 ψ h) P.hom Q.hom

noncomputable def dim (A : SchemesCurvesNs602 F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : AlgClosureLoc10}

abbrev CoreArithmeticNs1034 (A : SchemesCurvesNs602 K) : Type := ArtinGaloisNs1088 A (algebraMap K AlgebraicNumbers)

theorem schemes_curves_eq_lem_3324 (g : CoreArithmeticNs92 K) : (g.1 : AlgebraicNumbers →+* AlgebraicNumbers).comp (algebraMap K AlgebraicNumbers) = algebraMap K AlgebraicNumbers :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : SchemesCurvesNs602 K) : DistribMulAction (CoreArithmeticNs92 K) (CoreArithmeticNs1034 A) where
  smul g P := ArtinGaloisNs1088.map A (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) (schemes_curves_eq_lem_3324 g) P
  one_smul P := by
    apply ArtinGaloisNs1088.ext
    show specMap (RingHom.id AlgebraicNumbers) ≫ P.artinGaloisDef_16 = _
    simp [specMap]
  mul_smul g h P := by
    apply ArtinGaloisNs1088.ext
    show specMap ((g.1 : AlgebraicNumbers →+* AlgebraicNumbers).comp (h.1 : AlgebraicNumbers →+* AlgebraicNumbers)) ≫ P.artinGaloisDef_16 =
      specMap (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ specMap (h.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.artinGaloisDef_16
    simp [specMap]
  smul_zero g := map_zero (ArtinGaloisNs1088.map A _ (schemes_curves_eq_lem_3324 g))
  smul_add g := map_add (ArtinGaloisNs1088.map A _ (schemes_curves_eq_lem_3324 g))
abbrev ArtinGaloisNs2550 (K : AlgClosureLoc10) := HeightOneSpectrum (𝓞 K)

structure CoreArithmeticNs40 (w : ArtinGaloisNs2550 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : AlgebraicNumbers →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicNumbers)‖ < 1

attribute [instance] CoreArithmeticNs40.prime

def CoreArithmeticNs1746 (w : ArtinGaloisNs2550 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def IsCoreArithmeticLePred428 (w : ArtinGaloisNs2550 K) (g : CoreArithmeticNs92 K) : Prop := ∃ E : CoreArithmeticNs40 w, IsNormAbsPrimeLePred E.e 1 g.1

def IsSchemesCurvesEqZeroPred4 (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K) (g : CoreArithmeticNs92 K) : Prop :=
  ∀ (n : ℕ) (P : CoreArithmeticNs1034 A), ¬ CoreArithmeticNs1746 w n → n • P = 0 → g • P = P

def ArtinGaloisNs3078 (A : SchemesCurvesNs602 K) (w : ArtinGaloisNs2550 K) : Prop := ∀ g, IsCoreArithmeticLePred428 w g → IsSchemesCurvesEqZeroPred4 A w g

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure SchemesCurvesStruct78 {F : AlgClosureLoc10} {X : SchemesCurvesNs602 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ ArtinGaloisNs1088 X σ) : Prop where
  surj : Function.Surjective u
  artin_galois_prop_lem_1672 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).artinGaloisDef_16 V s) {z | ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).artinGaloisDef_16 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).artinGaloisDef_16 U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

end SchemesCurvesGaloisNs4
