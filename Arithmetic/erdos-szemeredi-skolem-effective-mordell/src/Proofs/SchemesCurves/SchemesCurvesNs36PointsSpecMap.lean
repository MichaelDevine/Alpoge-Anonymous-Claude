import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602

namespace SchemesCurvesNs36

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain ArtinGaloisNs790
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap i)

noncomputable def schemesCurvesDef_860 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMap ψ) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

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

variable {K F : AlgClosureLoc10}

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

noncomputable def val_iff_lem_8 (w : ArtinGaloisNs2550 K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def IsCoreArithmeticLePred428 (w : ArtinGaloisNs2550 K) (g : CoreArithmeticNs92 K) : Prop := ∃ E : CoreArithmeticNs40 w, IsNormAbsPrimeLePred E.e 1 g.1

variable [NumberField K]
end SchemesCurvesNs36
