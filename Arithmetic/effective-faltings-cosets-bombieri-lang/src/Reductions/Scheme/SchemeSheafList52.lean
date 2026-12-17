import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3524

theorem of_scheme_lem_4 {X' X : Scheme.{u}} {g : X' ⟶ X} [AlgebraicGeometry.Smooth g]
    {t : AuxStruct71 X'} {s : AuxStruct71 X} (D : AuxNs3524 g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Smooth (D.comp i hi) := by
  have hsq : IsPullback (D.comp i hi) (t.aux_sym_535 i) (s.aux_sym_535 i) g :=
    le_of_scheme_lem_16 g t s t.length D.comp D.comp_zero
      D.pullback i hi
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  exact hbc.of_isPullback hsq.flip ‹AlgebraicGeometry.Smooth g›

end AuxNs3524

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem aux_eq_lem_8908 (u : AuxNs3839 p I m E) {i j : ℕ} (h : i = j) :
    u.proj i = eqToHom (congrArg (fun n => u.obj n) h) ≫ u.proj j := by
  subst h
  simp

theorem comap_eq_lem_20 (u : AuxNs3839 p I m E) {i j : ℕ} (h : i = j) :
    u.ideal i = (u.ideal j).comap (eqToHom (congrArg (fun n => u.obj n) h)) := by
  subst h
  simp

theorem comap_lem_3 (u : AuxNs3839 p I m E) {i j : ℕ} (h : i = j) :
    u.boundary i =
      (u.boundary j).map (fun A => A.comap (eqToHom (congrArg (fun n => u.obj n) h))) := by
  subst h
  simp

end AuxNs3839

theorem AuxNs1146.aux_lem_439 {X' X : Scheme.{u}} {φ : X' ⟶ X} {B₁ B₂ : AuxStruct71 X'}
    {C₁ C₂ : AuxStruct71 X} (h₁ : B₁ = B₂) (h₂ : C₁ = C₂)
    (hh : AuxNs1146 φ B₁ C₁) : AuxNs1146 φ B₂ C₂ := by
  subst h₁
  subst h₂
  exact hh

theorem AuxNs3524.nonempty_of_scheme_lem {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : AuxStruct71 X'} {s s' : AuxStruct71 X} (h₁ : t = t') (h₂ : s = s')
    (h : Nonempty (AuxNs3524 g t s)) : Nonempty (AuxNs3524 g t' s') := by
  subst h₁
  subst h₂
  exact h

namespace AuxNs1396

@[reducible] noncomputable def schemeDef_183 (S : AuxNs6492.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ S.scheme) : AuxNs6492.{u} :=
  S.aux_sym_1880 Y (g ≫ S.aux_sym_535) g

variable (S : AuxNs6492.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
  (t : AuxNs3839 (schemeDef_183 S g).aux_sym_535 (schemeDef_183 S g).ideal (schemeDef_183 S g).mult
      (schemeDef_183 S g).boundary)
  (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)

include D in
theorem aux_eq_lem_9382 : t.length = s.length :=
  D.length_eq

noncomputable def auxDef_11176 : t.obj t.length ⟶ s.obj s.length :=
  D.auxDef_109

theorem aux_eq_lem_7966 : auxDef_11176 S g s t D = D.auxDef_109 := rfl

@[reducible] noncomputable def sheafListComapDef_4 (L : List (s.obj s.length).IdealSheafData) :
    List (t.obj t.length).IdealSheafData :=
  L.map (fun A => A.comap (auxDef_11176 S g s t D))

private theorem eq_of_scheme_lem_250 {X : Scheme.{u}} (s : AuxStruct71 X) {a b : ℕ}
    (h : a = b) :
    eqToHom (congrArg (fun n => s.auxDef_136 n) h) ≫ s.aux_sym_535 b = s.aux_sym_535 a := by
  subst h
  simp

private theorem aux_lem_11981 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : AuxStruct71 X'} {s : AuxStruct71 X} (D : AuxNs3524 g t s) :
    D.auxDef_109 ≫ s.aux_sym_535 s.length = t.aux_sym_535 t.length ≫ g := by
  have key := le_of_scheme_lem_16 g t s t.length D.comp D.comp_zero
    D.pullback t.length le_rfl
  rw [AuxNs3524.eq_of_scheme_lem_501, Category.assoc, eq_of_scheme_lem_250 s D.length_eq]
  exact key.w

theorem aux_lem_9208 :
    auxDef_11176 S g s t D ≫ (s.proj s.length ≫ S.aux_sym_535) =
      t.proj t.length ≫ (g ≫ S.aux_sym_535) := by
  have h2 : auxDef_11176 S g s t D ≫ s.proj s.length = t.proj t.length ≫ g := by
    rw [AuxNs3839.aux_eq_lem_14248 s s.length,
      AuxNs3839.aux_eq_lem_14248 t t.length]
    exact aux_lem_11981 D
  have h3 : (auxDef_11176 S g s t D ≫ s.proj s.length) ≫ S.aux_sym_535
      = (t.proj t.length ≫ g) ≫ S.aux_sym_535 :=
    congrArg (fun φ : t.obj t.length ⟶ S.scheme => φ ≫ S.aux_sym_535) h2
  exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))

theorem aux_lem_27279 :
    auxDef_11176 S g s t D ≫ (s.proj s.length ≫ S.aux_sym_535) =
      t.proj t.length ≫ (schemeDef_183 S g).aux_sym_535 := by
  have h : g ≫ S.aux_sym_535 = (schemeDef_183 S g).aux_sym_535 :=
    (AuxNs6492.eq_of_scheme_lem_410 S Y (g ≫ S.aux_sym_535) g).symm
  refine (aux_lem_9208 S g s t D).trans ?_
  exact congrArg (fun f => t.proj t.length ≫ f) h

private theorem comap_eq_of_scheme_sheaf_lem_18
    (F : ℕ → Scheme.{u}) (J : ∀ n : ℕ, (F n).IdealSheafData) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (f : Z ⟶ F a) :
    (J a).comap f = (J b).comap (f ≫ eqToHom (congrArg F hab)) := by
  subst hab
  simp

theorem comap_eq_lem_41 :
    t.ideal t.length = (s.ideal s.length).comap (auxDef_11176 S g s t D) := by
  have hL : t.length = s.length := D.length_eq
  have key := AuxNs3839.comap_eq_of_sheaf_lem_8 (I := S.ideal) (m := S.mult) (E := S.boundary)
    (d := s.toAuxStruct155) t D s.aux_sym_8225.aux_sym_1817 t.length le_rfl
  refine key.trans ?_
  rw [s.aux_eq_lem_14118 t.length hL.le]
  exact comap_eq_of_scheme_sheaf_lem_18 s.obj s.ideal hL _

private theorem comap_of_scheme_sheaf_lem_84 {aux_sym_2730 : Type u} [Field aux_sym_2730] {h_step_51272 aux_sym_7814 : Scheme.{u}}
    {qq : h_step_51272 ⟶ Spec (CommRingCat.of aux_sym_2730)} {gg : h_step_51272 ⟶ aux_sym_7814} [AlgebraicGeometry.Flat gg]
    {II : aux_sym_7814.IdealSheafData} {mm : ℕ} {aux_sym_8258 : List aux_sym_7814.IdealSheafData} {aux_sym_4684 : AuxStruct155 aux_sym_7814}
    (tt : AuxNs3839 qq (II.comap gg) mm (aux_sym_8258.map fun A => A.comap gg))
    (aux_sym_687 : AuxNs3524 gg tt.auxDef_2183.toAuxStruct71 aux_sym_4684.auxDef_203)
    (h_step_3918 : ∀ i ≤ aux_sym_4684.length, AlgebraicGeometry.IsLocallyNoetherian (aux_sym_4684.obj i))
    (h_step_41961 : ∀ i ≤ tt.length, AlgebraicGeometry.IsLocallyNoetherian (tt.obj i))
    (i j : ℕ) (hi : i ≤ tt.length) (hij : i = j) :
    tt.boundary i =
      (aux_sym_4684.aux_sym_5934 aux_sym_8258 j).map
        (fun A => A.comap (tt.comapDef_16 aux_sym_687 i hi ≫ eqToHom (congrArg (fun n => aux_sym_4684.obj n) hij))) := by
  subst hij
  simp only [eqToHom_refl, Category.comp_id]
  exact tt.comap_eq_lem_18 aux_sym_687 h_step_3918 h_step_41961 i hi

theorem comap_lem_36 [AlgebraicGeometry.Flat g]
    (h_step_38299 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_step_41961 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i)) :
    t.boundary t.length =
      (s.boundary s.length).map (fun A => A.comap (auxDef_11176 S g s t D)) := by
  have hlen : t.length = s.length := D.length_eq
  have key := comap_of_scheme_sheaf_lem_84 (aux_sym_4684 := s.toAuxStruct155) (II := S.ideal) (mm := S.mult)
    (aux_sym_8258 := S.boundary) (gg := g) t D h_step_38299 h_step_41961 t.length s.length le_rfl hlen
  rw [AuxNs3839.aux_eq_lem_5159 s s.length le_rfl] at key
  exact key

private theorem of_scheme_lem_349 {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (h : Y = Y')
    (hf : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.Smooth (f ≫ eqToHom h) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

private theorem aux_lem_770 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth g] {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (D : AuxNs3524 g t s) : AlgebraicGeometry.Smooth D.auxDef_109 := by
  rw [AuxNs3524.eq_of_scheme_lem_501]
  exact of_scheme_lem_349 _ _ (AuxNs3524.of_scheme_lem_4 D t.length le_rfl)

theorem aux_lem_22701 [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth (auxDef_11176 S g s t D) := by
  rw [aux_eq_lem_7966]
  exact aux_lem_770 D

private theorem surjective_of_scheme_lem_3 {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hf : AlgebraicGeometry.Surjective f) (h : Y = Z) :
    AlgebraicGeometry.Surjective (f ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

private theorem surjective_of_scheme_lem_8 {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (D : AuxNs3524 g t s) : AlgebraicGeometry.Surjective D.auxDef_109 := by
  rw [AuxNs3524.eq_of_scheme_lem_501]
  exact surjective_of_scheme_lem_3 _
    (le_of_scheme_lem_51 g t s t.length D.comp D.comp_zero D.pullback
      t.length le_rfl) _

theorem aux_surjective_lem_10 [AlgebraicGeometry.Surjective g] :
    AlgebraicGeometry.Surjective (auxDef_11176 S g s t D) := by
  rw [aux_eq_lem_7966]
  exact surjective_of_scheme_lem_8 D

private theorem eq_of_scheme_sheaf_lem_70 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)} (hpq : p = q)
    (hp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hq : AlgebraicGeometry.LocallyOfFiniteType q)
    {I J : X.IdealSheafData} (hIJ : I = J) {m n : ℕ} (hmn : m = n) :
    @schemeSheafDef_39 k _ _ X p hp I m = @schemeSheafDef_39 k _ _ X q hq J n := by
  subst hpq
  subst hIJ
  subst hmn
  rfl

theorem comap_eq_of_sheaf_list_lem_2 [AlgebraicGeometry.Smooth g]
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (schemeDef_183 S g).aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).AuxNs91) :
    (sheafDef_21 S s h_step_37070).comap (auxDef_11176 S g s t D) = sheafDef_21 (schemeDef_183 S g) t h_step_18158 := by
  have h_step_30233 : auxDef_11176 S g s t D ≫ (s.proj s.length ≫ S.aux_sym_535)
      = t.proj t.length ≫ (schemeDef_183 S g).aux_sym_535 := aux_lem_27279 S g s t D
  have aux_sym_8526 : t.ideal t.length = (s.ideal s.length).comap (auxDef_11176 S g s t D) :=
    comap_eq_lem_41 S g s t D
  have aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535) := by
    have h0 := hVc.smooth
    rwa [eq_of_sheaf_list_lem_3 S s h_step_37070 extra keep] at h0
  have := h_step_37070
  have := h_step_18158
  have := aux_lem_22701 S g s t D
  have : AlgebraicGeometry.LocallyOfFiniteType
      (auxDef_11176 S g s t D ≫ (s.proj s.length ≫ S.aux_sym_535)) := by
    rw [h_step_30233]
    exact h_step_18158
  rw [aux_lem_24933, aux_lem_24933,
    ← comap_eq_of_scheme_sheaf_lem_191 S.base (s.proj s.length ≫ S.aux_sym_535) (auxDef_11176 S g s t D)
      (s.ideal s.length) S.mult]
  exact eq_of_scheme_sheaf_lem_70 S.base h_step_30233 _ _ aux_sym_8526.symm
    (AuxNs6492.eq_of_scheme_lem_432 S Y (g ≫ S.aux_sym_535) g).symm

theorem sheaf_list_lem_8 [AlgebraicGeometry.Smooth g]
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (schemeDef_183 S g).aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).AuxNs91) :
    ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_1880 (t.obj t.length)
          (auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
          (auxDef_11176 S g s t D)).aux_sym_5079
        (@List.append (t.obj t.length).IdealSheafData (sheafListComapDef_4 S g s t D extra)
          ((t.boundary t.length).drop keep)) =
      AuxNs3509.sheafListDef_2 (schemeDef_183 S g) t h_step_18158 (sheafListComapDef_4 S g s t D extra) keep := by
  have h_step_9727 : auxDef_11176 S g s t D ≫ (s.proj s.length ≫ S.aux_sym_535)
      = t.proj t.length ≫ (schemeDef_183 S g).aux_sym_535 := aux_lem_27279 S g s t D
  have h_step_30888 : (sheafDef_21 S s h_step_37070).comap (auxDef_11176 S g s t D) = sheafDef_21 (schemeDef_183 S g) t h_step_18158 :=
    comap_eq_of_sheaf_list_lem_2 S g s t D h_step_37070 h_step_18158 extra keep hVc
  simp only [AuxNs3509.sheafListDef_2, AuxNs6492.aux_sym_1880, AuxNs6492.aux_sym_5079]
  congr 1

private theorem sheaf_list_eq_of_scheme_lem_2 {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂)
    (E aux_sym_5701 : List X₂.IdealSheafData) (h_step_47012 : List X₁.IdealSheafData) (n : ℕ)
    (h : h_step_47012 = aux_sym_5701.map (fun A' => A'.comap f)) :
    List.map (fun aux_sym_4569 : X₂.IdealSheafData => aux_sym_4569.comap f) (E ++ aux_sym_5701.drop n)
      = List.map (fun aux_sym_4569 : X₂.IdealSheafData => aux_sym_4569.comap f) E ++ h_step_47012.drop n := by
  subst h
  rw [List.map_append, List.map_drop]

private theorem of_scheme_sheaf_lem_155 {P : ℕ → Prop} {aux_sym_4775 : ℕ} {A B : AuxNs588.{u}}
    (hspec : AuxNs6162 P aux_sym_4775 A B) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hP : P T.dim)
    (hO : T.auxDef_7325)
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535) (hD : T.auxDef_9185 hft)
    (h_step_13812 : aux_sym_4775 < T.boundary.length)
    (aux_sym_3093 : Scheme.{u}) (q : aux_sym_3093 ⟶ Spec (CommRingCat.of T.base)) (h : aux_sym_3093 ⟶ T.scheme)
    (aux_sym_4595 : AlgebraicGeometry.Smooth h) (aux_sym_10045 : AlgebraicGeometry.Surjective h)
    (hq : h ≫ T.aux_sym_535 = q) (E' : List aux_sym_3093.IdealSheafData)
    (hbe : AuxNs6492.AuxNs1775 (T.aux_sym_1880 aux_sym_3093 q h).boundary E')
    (h_step_54454 : List.take (aux_sym_4775 + 1) E' = List.take (aux_sym_4775 + 1) (T.aux_sym_1880 aux_sym_3093 q h).boundary)
    (hV2 : ((T.aux_sym_1880 aux_sym_3093 q h).aux_sym_5079 E').AuxNs91)
    (hP2 : P ((T.aux_sym_1880 aux_sym_3093 q h).aux_sym_5079 E').dim)
    (h_step_4870 : ((T.aux_sym_1880 aux_sym_3093 q h).aux_sym_5079 E').auxDef_7325)
    (h_step_32010 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.aux_sym_1880 aux_sym_3093 q h).aux_sym_5079 E').aux_sym_535)
    (aux_sym_8433 : ((T.aux_sym_1880 aux_sym_3093 q h).aux_sym_5079 E').auxDef_9185 h_step_32010)
    (h_step_14918 : aux_sym_4775 < ((T.aux_sym_1880 aux_sym_3093 q h).aux_sym_5079 E').boundary.length) :
    AuxNs1146 h (A ((T.aux_sym_1880 aux_sym_3093 q h).aux_sym_5079 E')).toAuxStruct71
      (A T).toAuxStruct71 := by
  have := aux_sym_4595
  have := aux_sym_10045
  exact hspec.fld_1639 T hV hP hO hD h_step_13812 aux_sym_3093 q h hq E' hbe h_step_54454 hV2 hP2 h_step_4870 aux_sym_8433 h_step_14918

theorem sheaf_comap_nonempty_of_list_lem [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (P : ℕ → Prop) (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u}) (j : ℕ)
    (hspec : AuxNs6162 P j (A j) B)
    (rc : (S' : AuxNs6492.{u}) → S'.dim ≤ T.dim → ℕ → S'.AuxNs274)
    (hrc : ∀ (S' : AuxNs6492.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (schemeDef_183 S g).aux_sym_535))
    (hV : S.AuxNs91) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_38299 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (schemeDef_183 S g).AuxNs91)
    (h_step_27837 : ∀ x : ↥(schemeDef_183 S g).scheme,
      aux_sym_9990 (schemeDef_183 S g).ideal x ≤ (((schemeDef_183 S g).mult : ℕ) : ℕ∞))
    (h_step_41961 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).dim ≤ T.dim)
    (hP : P (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).dim)
    (hVc : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).AuxNs91)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ aux_sym_4569 ∈ (s.boundary s.length).take keep,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (aux_sym_4569.support : Set ↥(s.obj s.length)) = ∅)
    (h_step_302 : (AuxNs3509.sheafListDef_2 (schemeDef_183 S g) t h_step_18158
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep).dim ≤ T.dim)
    (hP' : P (AuxNs3509.sheafListDef_2 (schemeDef_183 S g) t h_step_18158
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep).dim)
    (h_step_4037 : (AuxNs3509.sheafListDef_2 (schemeDef_183 S g) t h_step_18158
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep).AuxNs91)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109)
      ((t.boundary t.length).drop keep)).length)
    (h_step_54826 : ∀ aux_sym_4569 ∈ (t.boundary t.length).take keep,
      aux_sym_2398 (t.ideal t.length) (schemeDef_183 S g).mult ∩
        (aux_sym_4569.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (AuxNs3524 g
      (AuxNs2495.sheafDef_19 hinv T rc (schemeDef_183 S g) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109)
        keep j).auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T rc S s extra keep j).auxDef_2183.toAuxStruct71) := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (auxDef_11176 S g s t D) := aux_lem_22701 S g s t D
  have aux_sym_10045 : AlgebraicGeometry.Surjective (auxDef_11176 S g s t D) := aux_surjective_lem_10 S g s t D
  have h_step_5457 : (schemeDef_183 S g).mult = S.mult :=
    AuxNs6492.eq_of_scheme_lem_432 S Y (g ≫ S.aux_sym_535) g
  have hm' : 1 ≤ (schemeDef_183 S g).mult := le_of_le_of_eq hm h_step_5457.symm
  have hb1 : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).boundary
      = extra ++ (s.boundary s.length).drop keep := rfl
  have aux_sym_7917 : ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_1880 (t.obj t.length)
        (auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
        (auxDef_11176 S g s t D)).boundary
      = sheafListComapDef_4 S g s t D extra ++ (t.boundary t.length).drop keep := by
    refine (AuxNs6492.comap_eq_of_scheme_lem_41 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep)
        (t.obj t.length)
        (auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
        (auxDef_11176 S g s t D)).trans ?_
    exact sheaf_list_eq_of_scheme_lem_2 (auxDef_11176 S g s t D) extra (s.boundary s.length)
      (t.boundary t.length) keep (comap_lem_36 S g s t D h_step_38299 h_step_41961)
  have hbe : AuxNs6492.AuxNs1775
      ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_1880 (t.obj t.length)
        (auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
        (auxDef_11176 S g s t D)).boundary
      (sheafListComapDef_4 S g s t D extra ++ (t.boundary t.length).drop keep) := by
    have hrefl : ∀ L L' : List (t.obj t.length).IdealSheafData,
        L = L' → AuxNs6492.AuxNs1775 L L' := by
      rintro L L' rfl
      exact AuxNs6492.AuxNs1775.aux_sym_169 L
    exact hrefl _ _ aux_sym_7917
  have h_step_54454 : List.take (j + 1) (sheafListComapDef_4 S g s t D extra ++ (t.boundary t.length).drop keep)
      = List.take (j + 1)
          (((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_1880 (t.obj t.length)
            (auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
            (auxDef_11176 S g s t D)).boundary) :=
    congrArg (fun l => List.take (j + 1) l) aux_sym_7917.symm
  have h_step_2030 : ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_1880 (t.obj t.length)
        (auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
        (auxDef_11176 S g s t D)).aux_sym_5079
        (sheafListComapDef_4 S g s t D extra ++ (t.boundary t.length).drop keep)
      = AuxNs3509.sheafListDef_2 (schemeDef_183 S g) t h_step_18158
          (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep :=
    sheaf_list_lem_8 S g s t D h_step_37070 h_step_18158 extra keep hVc
  have h_step_33471 : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).auxDef_7325 :=
    of_sheaf_list_lem_13 h_step_14244 S hV hm hO s h_step_37070 extra keep hVc
  have hD1 := of_sheaf_list_lem_41 h_step_14244 S hV hm hO s h_step_37070 extra keep hVc
  have h_step_19106 : j < (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).boundary.length := by
    rw [hb1]
    exact hj
  have h_step_22849 := of_sheaf_list_lem_13 h_step_14244 (schemeDef_183 S g) hV' hm' h_step_27837 t h_step_18158
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep h_step_4037
  have h_step_6349 := of_sheaf_list_lem_41 h_step_14244 (schemeDef_183 S g) hV' hm' h_step_27837 t h_step_18158
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep h_step_4037
  have h_step_46701 : ∀ T' : AuxNs6492.{u},
      T' = AuxNs3509.sheafListDef_2 (schemeDef_183 S g) t h_step_18158
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep →
      T'.AuxNs91 ∧ P T'.dim ∧ T'.auxDef_7325 ∧ j < T'.boundary.length ∧
        ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T'.aux_sym_535, T'.auxDef_9185 hft := by
    rintro T' rfl
    exact ⟨h_step_4037, hP', h_step_22849, hj', fun _ => h_step_6349⟩
  obtain ⟨hV2, hP2, h_step_4870, h_step_14918, aux_sym_8433⟩ := h_step_46701 _ h_step_2030
  have h0 := of_scheme_sheaf_lem_155 hspec (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep)
      hVc hP h_step_33471 _ hD1 h_step_19106 (t.obj t.length)
      (auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
      (auxDef_11176 S g s t D) aux_sym_4595 aux_sym_10045 rfl
      (sheafListComapDef_4 S g s t D extra ++ (t.boundary t.length).drop keep) hbe h_step_54454
      hV2 hP2 h_step_4870 hV2.fld_2769 (aux_sym_8433 hV2.fld_2769) h_step_14918
  have h_step_52516 : AuxNs1146 (auxDef_11176 S g s t D)
      (A j (AuxNs3509.sheafListDef_2 (schemeDef_183 S g) t h_step_18158
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep)).toAuxStruct71
      (A j (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep)).toAuxStruct71 :=
    AuxNs1146.aux_lem_439 (eq_of_heq ((A j).aux_lem_21527 h_step_2030)) rfl h0
  obtain ⟨h_step_33337, h_step_26927, -⟩ := of_sheaf_lem_4 h_step_14244 hinv T P A B j hspec rc hrc S hV hm hO s
    extra keep h_step_37070 hdim hP hVc hj hsep
  obtain ⟨h_step_49767, h_step_54640, -⟩ := of_sheaf_lem_4 h_step_14244 hinv T P A B j hspec rc hrc (schemeDef_183 S g)
    hV' hm' h_step_27837 t (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.auxDef_109) keep
    h_step_18158 h_step_302 hP' h_step_4037 hj' h_step_54826
  rw [h_step_26927, h_step_54640]
  refine ⟨(AuxNs3839.of_scheme_lem_459 g s _ t _ hinv D ?_).schemeDef_24⟩
  exact (AuxNs1146.aux_lem_439
    (AuxStruct155.aux_eq_lem_1208 _ _ _ _ _ h_step_49767).symm
    (AuxStruct155.aux_eq_lem_1208 _ _ _ _ _ h_step_33337).symm
    ((h_step_52516.of_scheme_lem_298 (AuxStruct155.of_scheme_lem_515 _).symm).of_scheme_lem_358
      (AuxStruct155.of_scheme_lem_515 _).symm)).schemeDef_24

end AuxNs1396

end AuxNs6572

end
