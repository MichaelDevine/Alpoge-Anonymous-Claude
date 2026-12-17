import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafSubmoduleEq3
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal12
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Polynomial.PolySubmoduleLinearMapMem
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

universe u

def finsetDef_65 (m : ℕ) (S : Finset (Fin m)) : Finset (ULift.{u} (Fin m)) :=
  S.map ⟨fun j => (ULift.up j : ULift.{u} (Fin m)), fun _ _ h => congrArg ULift.down h⟩

@[simp] theorem iff_of_finset_lem_9 {m : ℕ} (S : Finset (Fin m)) (x : ULift.{u} (Fin m)) :
    x ∈ finsetDef_65.{u} m S ↔ x.down ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact ha
  · intro h
    exact Finset.mem_map.mpr ⟨x.down, h, rfl⟩

theorem iff_of_finset_lem_18 {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ finsetDef_65.{u} m S ↔ j ∈ S :=
  iff_of_finset_lem_9 S _

theorem mem_of_finset_lem_92 {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ finsetDef_65.{u} m S :=
  (iff_of_finset_lem_9 S _).mpr hj

theorem mem_of_finset_lem_40 {m : ℕ} {S : Finset (Fin m)} {x : ULift.{u} (Fin m)}
    (hx : x ∈ finsetDef_65.{u} m S) : x.down ∈ S :=
  (iff_of_finset_lem_9 S x).mp hx

abbrev mvpolyIdealFinsetDef_3 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  finsetDef_119 k (finsetDef_65.{u} m S)

def schemeMvpolyDef_2 (k : Type u) [Field k] (m : ℕ) :
    schemeDef_157 k m ≅ Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)

private theorem eq_of_scheme_lem_387 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(Z, ⊤)) : (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

private theorem scheme_eq_lem_31 {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x)
      = (Scheme.ΓSpecIso S).inv.hom (f.hom x) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso S).hom]
    simp [Scheme.ΓSpecIso_naturality]
  have h2 : ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom x
      = (f ≫ (Scheme.ΓSpecIso S).inv).hom x := by rw [h]
  exact h2

private theorem scheme_mvpoly_lem_24 (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (schemeMvpolyDef_2 k m).inv.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) j)
      = (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j) := by
  apply AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord

private theorem scheme_mvpoly_eq_lem_2 (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (schemeMvpolyDef_2 k m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j))
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  rw [← scheme_mvpoly_lem_24 k m j, ← eq_of_scheme_lem_387, Iso.hom_inv_id]
  simp

private theorem scheme_mvpoly_eq_lem_11 (k : Type u) [Field k] (m : ℕ) :
    (schemeMvpolyDef_2 k m).inv ≫ schemeDef_107 k m
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
  simp [schemeMvpolyDef_2, schemeDef_107]

abbrev schemeFinsetDef (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) : Scheme.{u} :=
  schemeIdealDef_5 (mvpolyIdealFinsetDef_3 k m S)

def finsetDef_437 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    schemeFinsetDef k m S ⟶ schemeDef_157 k m :=
  SchemePolyNs.schemeIdealRingHomDef (mvpolyIdealFinsetDef_3 k m S) ≫ (schemeMvpolyDef_2 k m).inv

private theorem comap_eq_of_finset_lem_2 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (schemeSheafIdealDef_3 (mvpolyIdealFinsetDef_3 k m S)).comap (schemeMvpolyDef_2 k m).hom
      = schemeSheafIdealDef k m S := by
  have : IsAffine (schemeDef_157 k m) := inferInstance
  have h_step_10179 : ((schemeMvpolyDef_2 k m).hom.appTop.hom) ''
      (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom) ''
        ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(finsetDef_65.{u} m S) : Set (ULift.{u} (Fin m)))))
      = (fun i => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (↑S : Set (Fin m)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j.down, Finset.mem_coe.mpr (mem_of_finset_lem_40 (Finset.mem_coe.mp hj)),
        (scheme_mvpoly_eq_lem_2 k m j).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X (ULift.up i)),
        ⟨MvPolynomial.X (ULift.up i),
          ⟨ULift.up i, Finset.mem_coe.mpr (mem_of_finset_lem_92 (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩,
        ?_⟩
      exact scheme_mvpoly_eq_lem_2 k m (ULift.up i)
  have hI : (mvpolyIdealFinsetDef_3 k m S : Ideal (MvPolynomial (ULift.{u} (Fin m)) k))
      = Ideal.span ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(finsetDef_65.{u} m S) : Set (ULift.{u} (Fin m)))) :=
    mvpoly_ideal_eq_of_finset_lem k (finsetDef_65.{u} m S)
  rw [scheme_sheaf_lem_18, Scheme.IdealSheafData.comap_eq_of_ideal_lem, scheme_sheaf_of_finset_lem, hI,
    Ideal.map_span, Ideal.map_span, h_step_10179]

theorem of_finset_lem_140 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    AuxNs5124 (finsetDef_437 k m S) (schemeSheafIdealDef k m S) := by
  rw [← comap_eq_of_finset_lem_2 k m S]
  exact (of_ideal_lem_72 (mvpolyIdealFinsetDef_3 k m S)).comap_of_scheme_sheaf_lem_47
    (schemeMvpolyDef_2 k m).symm

abbrev finsetDef_83 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    ↥(mvpolyIdealFinsetDef_3 k m S) :=
  mvpolyFinsetDef_2 k (finsetDef_65.{u} m S) (ULift.up s) (mem_of_finset_lem_92 hs)

abbrev aux_sym_9361 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :=
  HomogeneousLocalization.Away (polySubmoduleLinearMapDef (mvpolyIdealFinsetDef_3 k m S))
    (idealDef_40 (mvpolyIdealFinsetDef_3 k m S) (finsetDef_83 k m S s hs))

def mvpolyRingHomFinsetDef_5 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    aux_sym_9361 k m S s hs ≃+* MvPolynomial (ULift.{u} (Fin m)) k :=
  @auxDef_7744 k _ (ULift.{u} (Fin m)) (Classical.decEq _) (finsetDef_65.{u} m S) (ULift.up s)
    (mem_of_finset_lem_92 hs)

def mvpolyFinsetDef_16 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    CommRingCat.of (aux_sym_9361 k m S s hs) ≅
      CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) :=
  (mvpolyRingHomFinsetDef_5 k m S s hs).toCommRingCatIso

def schemeMvpolyDef (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (aux_sym_9361 k m S s hs)) ≅
      Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) where
  hom := Spec.map (mvpolyFinsetDef_16 k m S s hs).inv
  inv := Spec.map (mvpolyFinsetDef_16 k m S s hs).hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

def schemeDef_151 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (aux_sym_9361 k m S s hs)) ≅ schemeDef_157 k m :=
  schemeMvpolyDef k m S s hs ≪≫ (schemeMvpolyDef_2 k m).symm

def schemeFinsetDef_2 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∈ S) :
    Spec (CommRingCat.of (aux_sym_9361 k m S s hs)) ⟶ schemeFinsetDef k m S :=
  schemeIdealDef (mvpolyIdealFinsetDef_3 k m S) (finsetDef_83 k m S s hs)

instance h_step_31172 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (hs : s ∈ S) : IsOpenImmersion (schemeFinsetDef_2 k m S s hs) :=
  h_step_10846 (mvpolyIdealFinsetDef_3 k m S) (finsetDef_83 k m S s hs)

private def mvpolyAlgHomFinsetDef (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  @aux_decl_568 k _ (ULift.{u} (Fin m)) (Classical.decEq _) (finsetDef_65.{u} m S) (ULift.up s)

private theorem scheme_eq_of_finset_lem (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    Spec.map (CommRingCat.ofHom (mvpolyAlgHomFinsetDef k m S s).toRingHom)
        ≫ (schemeMvpolyDef_2 k m).inv
      = (schemeMvpolyDef_2 k m).inv ≫ schemeFinsetDef_3 k m S s := by
  refine AffineSpace.hom_ext ?_ ?_
  · show (Spec.map (CommRingCat.ofHom (mvpolyAlgHomFinsetDef k m S s).toRingHom)
          ≫ (schemeMvpolyDef_2 k m).inv) ≫ schemeDef_107 k m
      = ((schemeMvpolyDef_2 k m).inv ≫ schemeFinsetDef_3 k m S s) ≫ schemeDef_107 k m
    rw [Category.assoc, Category.assoc, eq_of_finset_lem_298, scheme_mvpoly_eq_lem_11,
      ← Spec.map_comp]
    congr 1
    ext r
    simp [mvpolyAlgHomFinsetDef]
  · intro i
    show (Spec.map (CommRingCat.ofHom (mvpolyAlgHomFinsetDef k m S s).toRingHom)
          ≫ (schemeMvpolyDef_2 k m).inv).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = ((schemeMvpolyDef_2 k m).inv ≫ schemeFinsetDef_3 k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
    rw [eq_of_scheme_lem_387, eq_of_scheme_lem_387, scheme_mvpoly_lem_24,
      scheme_eq_lem_31, scheme_ne_of_finset_lem]
    by_cases hc : i.down ∈ S ∧ i.down ≠ s
    · rw [if_pos hc, map_mul, scheme_mvpoly_lem_24, scheme_mvpoly_lem_24]
      simp [mvpolyAlgHomFinsetDef, ULift.ext_iff, hc.1, hc.2]
    · rw [if_neg hc, scheme_mvpoly_lem_24]
      simp [mvpolyAlgHomFinsetDef, ULift.ext_iff, hc]

theorem of_finset_lem_231 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    schemeFinsetDef_2 k m S s hs ≫ finsetDef_437 k m S =
      (schemeDef_151 k m S s hs).hom ≫ schemeFinsetDef_3 k m S s := by
  have hcomp : (mvpolyRingHomFinsetDef_5 k m S s hs).symm.toRingHom.comp
      (mvpolyAlgHomFinsetDef k m S s).toRingHom
      = ringHomDef_81 (mvpolyIdealFinsetDef_3 k m S) (finsetDef_83 k m S s hs) :=
    @eq_of_finset_lem_212 k _ (ULift.{u} (Fin m)) (Classical.decEq _)
      (finsetDef_65.{u} m S) (ULift.up s) (mem_of_finset_lem_92 hs)
  have h_step_35653 : CommRingCat.ofHom (ringHomDef_81 (mvpolyIdealFinsetDef_3 k m S) (finsetDef_83 k m S s hs))
      = CommRingCat.ofHom (mvpolyAlgHomFinsetDef k m S s).toRingHom ≫
        CommRingCat.ofHom (mvpolyRingHomFinsetDef_5 k m S s hs).symm.toRingHom := by
    rw [← hcomp]
    rfl
  show schemeIdealDef (mvpolyIdealFinsetDef_3 k m S) (finsetDef_83 k m S s hs) ≫
      (SchemePolyNs.schemeIdealRingHomDef (mvpolyIdealFinsetDef_3 k m S) ≫ (schemeMvpolyDef_2 k m).inv)
    = (schemeDef_151 k m S s hs).hom ≫ schemeFinsetDef_3 k m S s
  rw [← Category.assoc, scheme_alg_hom_of_ideal_lem, alg_hom_of_ideal_lem_3, h_step_35653,
    Spec.map_comp, Category.assoc, scheme_eq_of_finset_lem k m S s, ← Category.assoc]
  rfl

theorem scheme_i_sup_eq_of_finset_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (⨆ i : ↥S, Scheme.Hom.opensRange (schemeFinsetDef_2 k m S i.1 i.2))
      = (⊤ : (schemeFinsetDef k m S).Opens) := by
  refine le_antisymm le_top ?_
  rw [← scheme_i_sup_eq_of_finset_lem_2 k (finsetDef_65.{u} m S)]
  refine iSup_le fun j => ?_
  refine le_iSup_of_le ⟨j.1.down, mem_of_finset_lem_40 j.2⟩ ?_
  exact le_rfl

end AuxNs6572

end
