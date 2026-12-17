import Proofs.Scheme.SchemeRingHomSubgroupDefs

namespace AuxNs372

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AuxNs1944
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev schemeRingHomDef_27 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (schemeRingHomDef_27 i)

noncomputable def schemeRingHomDef_32 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (schemeRingHomDef_27 ψ) (by
    simp only [Over.mk_hom, schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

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

variable {K F : AuxStruct297}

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

noncomputable def aux_sym_225 (w : AuxNs5604 K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def auxDef_11916 (w : AuxNs5604 K) (g : AuxNs181 K) : Prop := ∃ E : AuxNs79 w, ringHomPrimeNormDef_7 E.e 1 g.1

variable [NumberField K]
end AuxNs372
