import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComap5
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeComapLe
import Reductions.Scheme.SchemeSheafComapLe8
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafList52
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafListEq26
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq15
import Reductions.Scheme.SchemeSheafList9
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem of_scheme_lem_417 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (t : AuxStruct71 X') (s : AuxStruct71 X) (ht : t.length = 0) (hs : s.length = 0) :
    AuxNs3978 φ t s := by
  refine of_scheme_comap_lem_3 φ t s ht ?_
  intro i hi _ _
  exact absurd hi (by omega)

namespace AuxNs2242

def schemeSheafListDef_31 {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem sheaf_eq_of_scheme_list_lem_3 {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    schemeSheafListDef_31 ((⊤ : X.IdealSheafData) :: L) = schemeSheafListDef_31 L := by
  simp [schemeSheafListDef_31]

private theorem eq_of_scheme_sheaf_lem_300 {X : Scheme.{u}} {D : X.IdealSheafData}
    (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    schemeSheafListDef_31 (D :: L) = D :: schemeSheafListDef_31 L := by
  simp [schemeSheafListDef_31, hD]

theorem list_comap_of_scheme_lem_15 {X Y : Scheme.{u}} (f : Y ⟶ X) (L : List X.IdealSheafData) :
    schemeSheafListDef_31 (List.map (fun D => D.comap f) (schemeSheafListDef_31 L)) =
      schemeSheafListDef_31 (List.map (fun D => D.comap f) L) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      rw [sheaf_eq_of_scheme_list_lem_3, ih]
      simp only [List.map_cons, Scheme.IdealSheafData.comap_top]
      rw [sheaf_eq_of_scheme_list_lem_3]
    · rw [eq_of_scheme_sheaf_lem_300 hD]
      simp only [List.map_cons]
      by_cases hD' : D.comap f = ⊤
      · rw [hD', sheaf_eq_of_scheme_list_lem_3, sheaf_eq_of_scheme_list_lem_3, ih]
      · rw [eq_of_scheme_sheaf_lem_300 hD', eq_of_scheme_sheaf_lem_300 hD', ih]

noncomputable abbrev schemeDef_205 (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    AuxNs6492.{u} :=
  (S.aux_sym_1880 X' (q ≫ S.aux_sym_535) q).aux_sym_5079
    (schemeSheafListDef_31 (S.aux_sym_1880 X' (q ≫ S.aux_sym_535) q).boundary)

def AuxNs703 (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (A : ℕ → AuxNs588.{u}) : Prop :=
  ∀ (h_step_20403 : _root_.AuxNs6572.AuxNs2545.{u}) (h_step_4513 : AuxNs6528.AuxNs1972.{u})
    (h_step_1849 : SchemeSheafNs17.schemeSheafDef_17.{u})
    (h_step_50493 : SchemeSheafNs17.schemeSheafComapDef_26.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : AuxNs588.{u}, (∀ j : ℕ, AuxNs6162 P j (A j) B) →
      AuxNs3821 P A →
      ∀ T T' : AuxNs6492.{u}, P T.dim → P T'.dim →
        ∀ S : AuxNs6492.{u}, S.AuxNs91 →
          (∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞)) →
          S.dim ≤ T.dim →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
                AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H) →
            AuxNs918 S.aux_sym_535 [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (schemeDef_205 S q).AuxNs91 →
              (schemeDef_205 S q).dim ≤ T'.dim →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_205 S q).aux_sym_535],
                  AuxNs4589 (schemeDef_205 S q).base
                    (schemeDef_205 S q).aux_sym_535 (schemeDef_205 S q).ideal
                    (schemeDef_205 S q).mult (H.comap q)) →
              AuxNs918 (schemeDef_205 S q).aux_sym_535 [H.comap q] →
              AuxNs3978 q
                (AuxNs2495.sheafDef_7 hinv T' (auxDef_658 A T') (schemeDef_205 S q)
                  (H.comap q)).auxDef_2183.toAuxStruct71
                (AuxNs2495.sheafDef_7 hinv T (auxDef_658 A T) S H).auxDef_2183.toAuxStruct71

def schemeComapDef_5 (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (A : ℕ → AuxNs588.{u}) : Prop :=
  ∀ T : AuxNs6492.{u}, AuxNs327 P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : AuxStruct71 Y),
      t.length = 0 →
      aux_sym_2398 (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      AuxNs3978 g t (auxDef_12531 hinv A T).toAuxStruct71

noncomputable abbrev schemeSheafListDef_28 (T : AuxNs6492.{u}) {Y : Scheme.{u}}
    (aux_sym_1177 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : AuxNs6492.{u} :=
  ((AuxNs2495.aux_decl_30 T).aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 (schemeSheafListDef_31 E')

theorem of_sheaf_lem_5
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (h_step_21806 : AuxNs3821 P A)
    (h_step_23592 : _root_.AuxNs6572.AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (h_step_366 : SchemeSheafNs17.schemeSheafDef_17.{u})
    (h_step_12497 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (T : AuxNs6492.{u}) (hP : P T.dim)
    (S : AuxNs6492.{u}) (aux_sym_6589 : S.AuxNs91)
    (h_step_26621 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (hdim : S.dim ≤ T.dim)
    (H H' : S.scheme.IdealSheafData)
    (hH : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (h_step_36233 : AuxNs918 S.aux_sym_535 [H])
    (h_step_47210 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H')
    (h_step_54377 : AuxNs918 S.aux_sym_535 [H']) :
    (AuxNs2495.sheafDef_7 hinv T (auxDef_658 A T) S H).auxDef_2183.toAuxStruct71.AuxNs202
      (AuxNs2495.sheafDef_7 hinv T (auxDef_658 A T) S H').auxDef_2183.toAuxStruct71 := by
  have h_step_54595 : AlgebraicGeometry.Smooth (𝟙 S.scheme) := inferInstance
  have h_step_1711 : AlgebraicGeometry.Flat (𝟙 S.scheme) := inferInstance
  have h_step_52175 : AlgebraicGeometry.Surjective (𝟙 S.scheme) := inferInstance
  have h_step_32010 : AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535 := aux_sym_6589.fld_2769
  have hpb : AuxNs1396.schemeDef_183 S (𝟙 S.scheme) = S := by
    simp [AuxNs1396.schemeDef_183, AuxNs6492.aux_sym_1880]
  have h_step_31293 : (AuxNs1396.schemeDef_183 S (𝟙 S.scheme)).AuxNs91 := by rw [hpb]; exact aux_sym_6589
  have h_step_53451 : (AuxNs1396.schemeDef_183 S (𝟙 S.scheme)).dim ≤ T.dim := by rw [hpb]; exact hdim
  have h_step_26184 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs1396.schemeDef_183 S (𝟙 S.scheme)).aux_sym_535],
      AuxNs4589 (AuxNs1396.schemeDef_183 S (𝟙 S.scheme)).base
        (AuxNs1396.schemeDef_183 S (𝟙 S.scheme)).aux_sym_535
        (AuxNs1396.schemeDef_183 S (𝟙 S.scheme)).ideal
        (AuxNs1396.schemeDef_183 S (𝟙 S.scheme)).mult H := by
    intro inst
    exact of_sheaf_lem hpb inst h_step_32010 H H HEq.rfl (@hH h_step_32010)
  have h_step_44689 : AuxNs918 (AuxNs1396.schemeDef_183 S (𝟙 S.scheme)).aux_sym_535 [H] :=
    of_sheaf_list_lem_34 hpb [H] [H] HEq.rfl h_step_36233
  have hA := SchemeSheafNs17.of_scheme_sheaf_lem_236 h_step_23592 aux_sym_7472 h_step_366 h_step_12497 hinv P hmono A B hspec
    T hP S aux_sym_6589 h_step_26621 hdim H hH h_step_36233 (𝟙 S.scheme) h_step_31293 h_step_53451 H h_step_26184 h_step_44689
  have hB := SchemeSheafNs17.of_scheme_sheaf_lem_236 h_step_23592 aux_sym_7472 h_step_366 h_step_12497 hinv P hmono A B hspec
    T hP S aux_sym_6589 h_step_26621 hdim H' h_step_47210 h_step_54377 (𝟙 S.scheme) h_step_31293 h_step_53451 H h_step_26184 h_step_44689
  exact hA.aux_sym_188 hB (AuxStruct71.of_scheme_lem_83 _)

private theorem list_comap_eq_of_scheme_lem_9 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)

private theorem aux_eq_lem_3812 (T : AuxNs6492.{u}) :
    (AuxNs2495.aux_decl_30 T).boundary = schemeSheafListDef_31 T.boundary := by
  rw [AuxNs2495.aux_ne_lem_35]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))

private theorem eq_of_scheme_sheaf_lem_179 {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : AuxNs6492.AuxNs1775 L L') : schemeSheafListDef_31 L = schemeSheafListDef_31 L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : schemeSheafListDef_31 L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = schemeSheafListDef_31 L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)

private theorem list_comap_eq_of_scheme_lem_5 {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : schemeSheafListDef_31 L = schemeSheafListDef_31 L') :
    schemeSheafListDef_31 (List.map (fun D => D.comap g) L)
      = schemeSheafListDef_31 (List.map (fun D => D.comap g) L') := by
  rw [← list_comap_of_scheme_lem_15 g L, ← list_comap_of_scheme_lem_15 g L', hL]

private theorem of_scheme_sheaf_lem_40 {k : Type u} [aux_sym_3939 : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := aux_sym_3939, scheme := Z, aux_sym_535 := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : AuxNs6492.{u}) =
      { base := k, instField := aux_sym_3939, scheme := Z, aux_sym_535 := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl

theorem of_scheme_sheaf_lem_199 (T : AuxNs6492.{u}) {Y : Scheme.{u}}
    (aux_sym_1177 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.aux_sym_535 = aux_sym_1177)
    (E' : List Y.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y aux_sym_1177 h).boundary E')
    (h_step_51492 : (AuxNs2495.aux_decl_30 T).AuxNs91)
    (h_step_45302 : (schemeSheafListDef_28 T aux_sym_1177 h E').AuxNs91)
    [AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 ≫ h)
        (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))] :
    schemeDef_205 (AuxNs3509.auxDef_9862 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302)
        (Limits.pullback.fst
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)) =
      schemeDef_205 (AuxNs3509.auxDef_9862 (AuxNs2495.aux_decl_30 T) h_step_51492)
        (Limits.pullback.snd
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)) := by
  subst hq
  have h_step_28198 :
      Limits.pullback.fst
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
        (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
      = Limits.pullback.snd
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
        AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492 := Limits.pullback.condition
  have h_step_12077 :
      (Limits.pullback.fst
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
        AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302) ≫ h
      = Limits.pullback.snd
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
        AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492 :=
    (Category.assoc _ _ _).trans h_step_28198
  have hti : AuxNs3509.auxDef_710 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302
      = (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492).comap h := by
    have : AlgebraicGeometry.Smooth T.aux_sym_535 := h_step_51492.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := h_step_51492.fld_2769
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.aux_sym_535) := h_step_45302.fld_2769
    exact comap_eq_of_scheme_sheaf_lem_191 T.base T.aux_sym_535 h T.ideal T.mult
  have h_step_23278 := congrArg (fun φ => φ ≫ T.aux_sym_535) h_step_12077
  have aux_sym_4595 :
      Limits.pullback.fst
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
        (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫
          (h ≫ T.aux_sym_535))
      = Limits.pullback.snd
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
        (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492 ≫ T.aux_sym_535) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (h_step_23278.trans (Category.assoc _ _ _)))
  have aux_sym_7635 := congrArg (fun J => (J.comap
      (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302)).comap
      (Limits.pullback.fst
        (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
        (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))) hti
  have aux_sym_4725 :
      (((AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492).comap h).comap
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302)).comap
        (Limits.pullback.fst
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
      = (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492).comap
        (Limits.pullback.fst
            (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
            (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)))
      (Scheme.IdealSheafData.comap_comp
        (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492)
        (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492) _ _).symm
  have aux_sym_5959 := congrArg
      (fun φ => (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492).comap φ) h_step_28198
  have aux_sym_6145 :
      (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492).comap
          (Limits.pullback.snd
              (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
              (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
            AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)
      = ((AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492).comap
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)).comap
        (Limits.pullback.snd
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)) :=
    Scheme.IdealSheafData.comap_comp
      (AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492) _ _
  have h_step_30888 :
      ((AuxNs3509.auxDef_710 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302).comap
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302)).comap
        (Limits.pullback.fst
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
      = ((AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_51492).comap
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)).comap
        (Limits.pullback.snd
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)) :=
    aux_sym_7635.trans (aux_sym_4725.trans (aux_sym_5959.trans aux_sym_6145))
  have h_step_311 : schemeSheafListDef_31 E' = schemeSheafListDef_31 (List.map (fun D => D.comap h) T.boundary) :=
    (eq_of_scheme_sheaf_lem_179 hE).symm
  have aux_sym_8407 :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
            (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)))
        (List.map (fun D => D.comap
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302))
          (schemeSheafListDef_31 E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
              (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
            AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302))
          (schemeSheafListDef_31 E') := list_comap_eq_of_scheme_lem_9 _ _ _
  have hb :
      schemeSheafListDef_31 (List.map (fun D => D.comap
          (Limits.pullback.fst
            (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
            (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)))
        (List.map (fun D => D.comap
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302))
          (schemeSheafListDef_31 E')))
      = schemeSheafListDef_31 (List.map (fun D => D.comap
          (Limits.pullback.snd
            (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
            (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)))
        (List.map (fun D => D.comap
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
          (AuxNs2495.aux_decl_30 T).boundary)) :=
    calc schemeSheafListDef_31 (List.map (fun D => D.comap
          (Limits.pullback.fst
            (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
            (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)))
        (List.map (fun D => D.comap
          (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302))
          (schemeSheafListDef_31 E')))
        = schemeSheafListDef_31 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
                (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
              AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302))
            (schemeSheafListDef_31 E')) := congrArg schemeSheafListDef_31 aux_sym_8407
      _ = schemeSheafListDef_31 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
                (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
              AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302))
            E') := list_comap_of_scheme_lem_15 _ _
      _ = schemeSheafListDef_31 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
                (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
              AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302))
            (List.map (fun D => D.comap h) T.boundary)) := list_comap_eq_of_scheme_lem_5 _ h_step_311
      _ = schemeSheafListDef_31 (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
                (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
              AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302) ≫ h))
            T.boundary) := congrArg schemeSheafListDef_31 (list_comap_eq_of_scheme_lem_9 _ h _)
      _ = schemeSheafListDef_31 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
                (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
              AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
            T.boundary) :=
          congrArg (fun φ => schemeSheafListDef_31 (List.map (fun D => D.comap φ) T.boundary)) h_step_12077
      _ = schemeSheafListDef_31 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
                (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
              AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
            (schemeSheafListDef_31 T.boundary)) := (list_comap_of_scheme_lem_15 _ _).symm
      _ = schemeSheafListDef_31 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
                (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
              AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
            (AuxNs2495.aux_decl_30 T).boundary) :=
          congrArg (fun L => schemeSheafListDef_31 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
                (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
              AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)) L))
            (aux_eq_lem_3812 T).symm
      _ = schemeSheafListDef_31 (List.map (fun D => D.comap
            (Limits.pullback.snd
              (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T (h ≫ T.aux_sym_535) h E') h_step_45302 ≫ h)
              (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)))
          (List.map (fun D => D.comap
            (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
            (AuxNs2495.aux_decl_30 T).boundary)) :=
          congrArg schemeSheafListDef_31 (list_comap_eq_of_scheme_lem_9 _ _ _).symm
  exact of_scheme_sheaf_lem_40 aux_sym_4595 h_step_30888 rfl hb

private theorem eq_of_scheme_sheaf_lem_371 {X : Scheme.{u}}
    (p : X.IdealSheafData → Bool) (hp : ∀ D : X.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (L : List X.IdealSheafData) : L.filter p = schemeSheafListDef_31 L := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      have hpf : p (⊤ : X.IdealSheafData) = false := by
        cases hb : p (⊤ : X.IdealSheafData) with
        | false => rfl
        | true => exact absurd ((hp ⊤).1 hb) (fun aux_sym_8036 => aux_sym_8036 rfl)
      rw [sheaf_eq_of_scheme_list_lem_3]
      simp [hpf, ih]
    · have aux_sym_2202 : p D = true := (hp D).2 hD
      rw [eq_of_scheme_sheaf_lem_300 hD]
      simp [aux_sym_2202, ih]

private theorem aux_eq_lem_5949 (S : AuxNs6492.{u}) :
    AuxNs2495.aux_decl_30 S = S.aux_sym_5079 (schemeSheafListDef_31 S.boundary) := by
  rw [AuxNs2495.aux_ne_lem_22]
  exact congrArg S.aux_sym_5079
    (eq_of_scheme_sheaf_lem_371 _ (fun D => by simp) S.boundary)

private theorem ne_of_scheme_sheaf_lem_5 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ∀ D ∈ schemeSheafListDef_31 L, D ≠ ⊤ := by
  induction L with
  | nil =>
    intro D hD
    simp [schemeSheafListDef_31] at hD
  | cons C L ih =>
    intro D hD
    by_cases hC : C = ⊤
    · subst hC
      rw [sheaf_eq_of_scheme_list_lem_3] at hD
      exact ih D hD
    · rw [eq_of_scheme_sheaf_lem_300 hC] at hD
      rcases List.mem_cons.1 hD with h1 | h1
      · subst h1; exact hC
      · exact ih D h1

private theorem aux_lem_4309 (hinv : SchemeSheafListStruct6.{u})
    (A : ℕ → AuxNs588.{u}) {S₁ S₂ : AuxNs6492.{u}} (hS : S₁ = S₂)
    (hv₁ : S₁.AuxNs91) (hv₂ : S₂.AuxNs91) (e₁ : AuxStruct155 S₁.scheme) (e₂ : AuxStruct155 S₂.scheme)
    (hee : HEq e₁ e₂)
    (hd : AuxNs1146 (AuxNs3509.auxDef_11962 S₁ hv₁)
        (AuxNs3509.auxDef_5696 S₁ hv₁ hinv (auxDef_658 A S₁)).auxDef_203 e₁.auxDef_203) :
    AuxNs1146 (AuxNs3509.auxDef_11962 S₂ hv₂)
        (AuxNs3509.auxDef_5696 S₂ hv₂ hinv (auxDef_658 A S₂)).auxDef_203 e₂.auxDef_203 := by
  subst hS
  cases hee
  exact hd

private theorem aux_lem_25764 {P : ℕ → Prop} {S₁ S₂ : AuxNs6492.{u}}
    (hS : S₁ = S₂) (hy : AuxNs327 P S₁) : AuxNs327 P S₂ := by
  subst hS
  exact hy

private theorem of_scheme_lem_501 {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Flat h] {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    (hf₁ : AlgebraicGeometry.Flat c₁) (hs₁ : AlgebraicGeometry.Surjective c₁)
    (hf₂ : AlgebraicGeometry.Flat c₂) (hs₂ : AlgebraicGeometry.Surjective c₂)
    (t₁ : AuxStruct71 C₁) (t₂ : AuxStruct71 C₂) (s₁ : AuxStruct71 X) (s₂ : AuxStruct71 Y)
    (hd₁ : AuxNs1146 c₁ t₁ s₁) (hd₂ : AuxNs1146 c₂ t₂ s₂)
    (h_step_51539 : ∀ i, i < t₂.length → t₂.center i ≠ ⊤)
    (hcomp : ∀ v v' : AuxStruct71 (Limits.pullback (c₂ ≫ h) c₁),
      AuxNs1146 (Limits.pullback.fst (c₂ ≫ h) c₁) v t₂ →
      AuxNs1146 (Limits.pullback.snd (c₂ ≫ h) c₁) v' t₁ →
      v.aux_decl_619.AuxNs202 v'.aux_decl_619) :
    AuxNs3978 h s₂ s₁ := by
  have := hf₁
  have := hs₁
  have := hf₂
  have := hs₂
  have hfc : AlgebraicGeometry.Flat (c₂ ≫ h) :=
    CategoryTheory.MorphismProperty.comp_mem _ c₂ h inferInstance inferInstance
  have h_step_47739 : AlgebraicGeometry.Flat (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have h_step_17029 : AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hw : AuxNs1146 h (s₁.schemeComapDef_4 h) s₁ :=
    of_scheme_lem_425 s₁ h
  refine (AuxNs1146.of_scheme_lem_252 hw).aux_lem_132 ?_
  have hu : AuxNs1146 (c₂ ≫ h) (s₁.schemeComapDef_4 (c₂ ≫ h)) s₁ :=
    of_scheme_lem_425 s₁ (c₂ ≫ h)
  have hu' : AuxNs1146 c₂ (s₁.schemeComapDef_4 (c₂ ≫ h)) (s₁.schemeComapDef_4 h) :=
    hu.of_scheme_lem_6
  have aux_sym_6589 : AuxNs1146 (Limits.pullback.fst (c₂ ≫ h) c₁)
      ((s₁.schemeComapDef_4 (c₂ ≫ h)).schemeComapDef_4 (Limits.pullback.fst (c₂ ≫ h) c₁))
      (s₁.schemeComapDef_4 (c₂ ≫ h)) := of_scheme_lem_425 _ _
  have aux_sym_3543 : AuxNs1146 (Limits.pullback.fst (c₂ ≫ h) c₁)
      (t₂.schemeComapDef_4 (Limits.pullback.fst (c₂ ≫ h) c₁)) t₂ :=
    of_scheme_lem_425 _ _
  have hv1 : AuxNs1146 (Limits.pullback.snd (c₂ ≫ h) c₁)
      (t₁.schemeComapDef_4 (Limits.pullback.snd (c₂ ≫ h) c₁)) t₁ :=
    of_scheme_lem_425 _ _
  have e1 : AuxNs1146 (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      ((s₁.schemeComapDef_4 (c₂ ≫ h)).schemeComapDef_4 (Limits.pullback.fst (c₂ ≫ h) c₁)) s₁ :=
    (aux_sym_6589.comp hu).of_scheme_lem_3 Limits.pullback.condition
  have e2 : AuxNs1146 (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      (t₁.schemeComapDef_4 (Limits.pullback.snd (c₂ ≫ h) c₁)) s₁ := hv1.comp hd₁
  have aux_sym_7858 : ((s₁.schemeComapDef_4 (c₂ ≫ h)).schemeComapDef_4
      (Limits.pullback.fst (c₂ ≫ h) c₁)).AuxNs202
      (t₁.schemeComapDef_4 (Limits.pullback.snd (c₂ ≫ h) c₁)) := e1.aux_lem_392 e2
  have hmid : (s₁.schemeComapDef_4 (c₂ ≫ h)).aux_decl_619.AuxNs202 t₂.aux_decl_619 :=
    AuxNs1146.aux_sym_188 aux_sym_6589.aux_decl_619 aux_sym_3543.aux_decl_619
      ((aux_sym_7858.aux_decl_619).trans (hcomp _ _ aux_sym_3543 hv1).symm)
  have hfin : (s₁.schemeComapDef_4 h).aux_decl_619.AuxNs202 s₂.aux_decl_619 :=
    AuxNs1146.aux_sym_188 hu'.aux_decl_619 hd₂.aux_decl_619 hmid
  exact hfin.trans (AuxStruct71.of_scheme_lem_11 s₂
    (fun i hi => hd₂.lt_of_scheme_lem_9 h_step_51539 i hi))

private theorem surjective_of_scheme_lem_2 {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Smooth h]
    {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    [AlgebraicGeometry.Smooth c₁] [AlgebraicGeometry.Smooth c₂]
    [AlgebraicGeometry.Surjective c₁] :
    AlgebraicGeometry.Smooth (Limits.pullback.fst (c₂ ≫ h) c₁) ∧
      AlgebraicGeometry.Smooth (Limits.pullback.snd (c₂ ≫ h) c₁) ∧
        AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := by
  have hcc : AlgebraicGeometry.Smooth (c₂ ≫ h) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem eq_of_scheme_lem_204 (S : AuxNs6492.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) :
    schemeDef_205 S q = AuxNs2495.aux_decl_30 (S.aux_sym_1880 X' (q ≫ S.aux_sym_535) q) :=
  (aux_eq_lem_5949 (S.aux_sym_1880 X' (q ≫ S.aux_sym_535) q)).symm

private theorem aux_ne_lem_151 {S₁ S₂ : AuxNs6492.{u}} (hS : S₁ = S₂)
    (hb : ∀ D ∈ S₁.boundary, D ≠ ⊤) : ∀ D ∈ S₂.boundary, D ≠ ⊤ := by
  subst hS
  exact hb

private theorem aux_ne_lem_156 (S : AuxNs6492.{u}) (aux_sym_6589 : S.AuxNs91)
    [AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 S aux_sym_6589)]
    (hb : ∀ D ∈ S.boundary, D ≠ ⊤) :
    ∀ D ∈ (AuxNs3509.auxDef_9862 S aux_sym_6589).boundary, D ≠ ⊤ := by
  refine aux_ne_lem_151 (SchemeSheafNs24.aux_lem_23016 S aux_sym_6589).symm ?_
  intro D hD
  have aux_sym_8433 : D ∈ List.map (fun D₀ : S.scheme.IdealSheafData =>
      D₀.comap (AuxNs3509.auxDef_11962 S aux_sym_6589)) S.boundary := hD
  obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 aux_sym_8433
  exact (comap_iff_of_scheme_sheaf_lem_8 (AuxNs3509.auxDef_11962 S aux_sym_6589) D₀).2 (hb D₀ h_step_19176)

private theorem aux_le_lem_9127 (h_step_23592 : _root_.AuxNs6572.AuxNs2545.{u})
    (horder : AuxNs1650.{u}) (S : AuxNs6492.{u}) (aux_sym_6589 : S.AuxNs91)
    (h_step_26621 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (hmax : SheafStruct S.ideal S.mult) :
    ∀ x : ↥(AuxNs3509.auxDef_9862 S aux_sym_6589).scheme,
      aux_sym_9990 (AuxNs3509.auxDef_9862 S aux_sym_6589).ideal x
        ≤ ((AuxNs3509.auxDef_9862 S aux_sym_6589).mult : ℕ∞) := by
  have h_step_52168 := AuxNs3509.aux_lem_25791 S aux_sym_6589 (h_step_23592.h_step_53125 S aux_sym_6589 h_step_26621)
  have h_step_8070 : (AuxNs3509.auxDef_9862 S aux_sym_6589).AuxNs91 :=
    h_step_23592.h_step_42130 S aux_sym_6589 h_step_26621 h_step_52168
  have aux_sym_4595 : AlgebraicGeometry.Smooth S.aux_sym_535 := aux_sym_6589.smooth
  have hft : AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535 := aux_sym_6589.fld_2769
  have hcz : CharZero S.base := aux_sym_6589.charZero
  have h_step_27135 : IsNoetherianRing S.base := inferInstance
  have h_step_33567 : AlgebraicGeometry.Smooth (AuxNs3509.auxDef_11962 S aux_sym_6589) :=
    AuxNs3509.aux_lem_11847 S aux_sym_6589
  have hs : 1 ≤ AuxNs3509.auxDef_11811 S := h_step_8070.one_le_mult
  have h_step_43160 : sheafDef_27 (AuxNs3509.auxDef_710 S aux_sym_6589) (AuxNs3509.auxDef_11811 S) :=
    horder.aux_sym_10154 S.base S.scheme S.aux_sym_535 S.ideal S.mult aux_sym_6589.one_le_mult hmax
      (AuxNs3509.auxDef_11811 S) hs
  have h_step_12846 : ∀ y : ↥S.scheme, aux_sym_9990 (AuxNs3509.auxDef_710 S aux_sym_6589) y
      ≤ ((AuxNs3509.auxDef_11811 S : ℕ) : ℕ∞) := h_step_43160
  intro x
  show aux_sym_9990 ((AuxNs3509.auxDef_710 S aux_sym_6589).comap (AuxNs3509.auxDef_11962 S aux_sym_6589)) x
      ≤ ((AuxNs3509.auxDef_11811 S : ℕ) : ℕ∞)
  rw [aux_sym_7727 S.base S.aux_sym_535 (AuxNs3509.auxDef_11962 S aux_sym_6589)
    (AuxNs3509.auxDef_710 S aux_sym_6589) x]
  exact h_step_12846 _

private theorem of_scheme_lem_27
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (hshift : AuxNs3821 P A)
    (h_step_23592 : _root_.AuxNs6572.AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (h_step_366 : SchemeSheafNs17.schemeSheafDef_17.{u})
    (h_step_12497 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (h_step_25383 : AuxNs703 hinv P A) (htv : auxDef_9576.{u})
    (S₁ S₂ : AuxNs6492.{u}) (hv₁ : S₁.AuxNs91) (hv₂ : S₂.AuxNs91)
    (hP₁ : P S₁.dim) (hP₂ : P S₂.dim)
    (h_step_2524 : ∀ x : ↥S₁.scheme, aux_sym_9990 S₁.ideal x ≤ (S₁.mult : ℕ∞))
    (h_step_7617 : ∀ x : ↥S₂.scheme, aux_sym_9990 S₂.ideal x ≤ (S₂.mult : ℕ∞))
    (h_step_31357 : (aux_sym_2398 S₁.ideal S₁.mult).Nonempty)
    (h_step_30012 : (aux_sym_2398 S₂.ideal S₂.mult).Nonempty)
    (h_step_54354 : ∀ D ∈ S₁.boundary, D ≠ ⊤) (h_step_2217 : ∀ D ∈ S₂.boundary, D ≠ ⊤)
    (h_step_6612 : AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 S₁ hv₁))
    (h_step_27411 : AlgebraicGeometry.Surjective (AuxNs3509.auxDef_11962 S₂ hv₂))
    (h_step_52746 : ∀ x : ↥(AuxNs3509.auxDef_9862 S₁ hv₁).scheme,
      aux_sym_9990 (AuxNs3509.auxDef_9862 S₁ hv₁).ideal x
        ≤ ((AuxNs3509.auxDef_9862 S₁ hv₁).mult : ℕ∞))
    (h_step_33332 : ∀ x : ↥(AuxNs3509.auxDef_9862 S₂ hv₂).scheme,
      aux_sym_9990 (AuxNs3509.auxDef_9862 S₂ hv₂).ideal x
        ≤ ((AuxNs3509.auxDef_9862 S₂ hv₂).mult : ℕ∞))
    {Q : Scheme.{u}}
    (π₁ : Q ⟶ (AuxNs3509.auxDef_9862 S₁ hv₁).scheme)
    (π₂ : Q ⟶ (AuxNs3509.auxDef_9862 S₂ hv₂).scheme)
    (h_step_36693 : AlgebraicGeometry.Smooth π₁) (h_step_53774 : AlgebraicGeometry.Smooth π₂)
    (h_step_30024 : schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂
      = schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁)
    (hqc : AlgebraicGeometry.QuasiCompact
      (π₁ ≫ (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535))
    (hdim : (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).dim ≤ S₂.dim)
    (v v' : AuxStruct71 Q)
    (h_step_51869 : AuxNs1146 π₂ v
      (AuxNs3509.auxDef_5696 S₂ hv₂ hinv (auxDef_658 A S₂)).auxDef_203)
    (hvv' : AuxNs1146 π₁ v'
      (AuxNs3509.auxDef_5696 S₁ hv₁ hinv (auxDef_658 A S₁)).auxDef_203) :
    v.aux_decl_619.AuxNs202 v'.aux_decl_619 := by
  have := hqc
  have := h_step_6612
  have := h_step_27411
  have := h_step_36693
  have := h_step_53774
  have h_step_2956 := AuxNs3509.aux_lem_25791 S₁ hv₁ (h_step_23592.h_step_53125 S₁ hv₁ h_step_2524)
  have h_step_15440 := AuxNs3509.aux_lem_25791 S₂ hv₂ (h_step_23592.h_step_53125 S₂ hv₂ h_step_7617)
  have h_step_46072 : (AuxNs3509.auxDef_9862 S₁ hv₁).AuxNs91 :=
    h_step_23592.h_step_42130 S₁ hv₁ h_step_2524 h_step_2956
  have h_step_3415 : (AuxNs3509.auxDef_9862 S₂ hv₂).AuxNs91 :=
    h_step_23592.h_step_42130 S₂ hv₂ h_step_7617 h_step_15440
  have : AlgebraicGeometry.Smooth (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535 := h_step_46072.smooth
  have : AlgebraicGeometry.Smooth (AuxNs3509.auxDef_9862 S₂ hv₂).aux_sym_535 := h_step_3415.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535 := h_step_46072.fld_2769
  have : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.auxDef_9862 S₂ hv₂).aux_sym_535 := h_step_3415.fld_2769
  have : CharZero (AuxNs3509.auxDef_9862 S₁ hv₁).base := h_step_46072.charZero
  have : CharZero (AuxNs3509.auxDef_9862 S₂ hv₂).base := h_step_3415.charZero
  have hm₁ : 1 ≤ (AuxNs3509.auxDef_9862 S₁ hv₁).mult := h_step_46072.one_le_mult
  have hm₂ : 1 ≤ (AuxNs3509.auxDef_9862 S₂ hv₂).mult := h_step_3415.one_le_mult
  have h_step_46677 : (AuxNs3509.auxDef_9862 S₁ hv₁).dim ≤ S₁.dim :=
    h_step_23592.aux_le_lem_6586 S₁ hv₁
  have h_step_21945 : (AuxNs3509.auxDef_9862 S₂ hv₂).dim ≤ S₂.dim :=
    h_step_23592.aux_le_lem_6586 S₂ hv₂
  have h_step_32277 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535],
      AuxNs4589 (AuxNs3509.auxDef_9862 S₁ hv₁).base
        (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535
        (AuxNs3509.auxDef_9862 S₁ hv₁).ideal
        (AuxNs3509.auxDef_9862 S₁ hv₁).mult
        (AuxNs3509.sheafDef_10 S₁ hv₁) := by
    intro _inst
    exact h_step_23592.h_step_28568 S₁ hv₁ h_step_2956
  have h_step_37602 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.auxDef_9862 S₂ hv₂).aux_sym_535],
      AuxNs4589 (AuxNs3509.auxDef_9862 S₂ hv₂).base
        (AuxNs3509.auxDef_9862 S₂ hv₂).aux_sym_535
        (AuxNs3509.auxDef_9862 S₂ hv₂).ideal
        (AuxNs3509.auxDef_9862 S₂ hv₂).mult
        (AuxNs3509.sheafDef_10 S₂ hv₂) := by
    intro _inst
    exact h_step_23592.h_step_28568 S₂ hv₂ h_step_15440
  have h_step_26434 : AuxNs918 (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535
      [AuxNs3509.sheafDef_10 S₁ hv₁] := h_step_23592.h_step_37650 S₁ hv₁ h_step_2956
  have h_step_25821 : AuxNs918 (AuxNs3509.auxDef_9862 S₂ hv₂).aux_sym_535
      [AuxNs3509.sheafDef_10 S₂ hv₂] := h_step_23592.h_step_37650 S₂ hv₂ h_step_15440
  have h_step_899 : ∀ D ∈ (AuxNs3509.auxDef_9862 S₁ hv₁).boundary, D ≠ ⊤ :=
    aux_ne_lem_156 S₁ hv₁ h_step_54354
  have h_step_31636 : ∀ D ∈ (AuxNs3509.auxDef_9862 S₂ hv₂).boundary, D ≠ ⊤ :=
    aux_ne_lem_156 S₂ hv₂ h_step_2217
  have h_step_3892 : ((AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_1880 Q
      (π₁ ≫ (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535) π₁).AuxNs91 :=
    aux_sym_7472.scheme_fld_9 (AuxNs3509.auxDef_9862 S₁ hv₁) h_step_46072 Q
      (π₁ ≫ (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535) π₁ rfl
  have h_step_26599 : (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).AuxNs91 := by
    rw [eq_of_scheme_lem_204]
    exact htv _ h_step_3892
  have h_step_19801 : (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).AuxNs91 := by
    rw [h_step_30024]
    exact h_step_26599
  have h_step_54380 : (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).dim ≤ S₂.dim := by
    rw [h_step_30024]
    exact hdim
  have h_step_19861 : ∀ x : ↥(schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).scheme,
      aux_sym_9990 (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).ideal x
        ≤ ((schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).mult : ℕ∞) :=
    fun x => SchemeSheafNs17.le_of_scheme_lem_28 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁ h_step_46072 h_step_52746 x
  have h_step_8749 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).aux_sym_535],
      AuxNs4589 (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).base
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).aux_sym_535
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).ideal
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).mult
        ((AuxNs3509.sheafDef_10 S₁ hv₁).comap π₁) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₁ ≫ (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535) := inst
    exact h_step_12497 (AuxNs3509.auxDef_9862 S₁ hv₁).base
      (AuxNs3509.auxDef_9862 S₁ hv₁).scheme (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535
      Q π₁ (AuxNs3509.auxDef_9862 S₁ hv₁).ideal (AuxNs3509.auxDef_9862 S₁ hv₁).mult
      hm₁ (AuxNs3509.sheafDef_10 S₁ hv₁) h_step_32277
  have h_step_46139 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).aux_sym_535],
      AuxNs4589 (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).base
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).aux_sym_535
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).ideal
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).mult
        ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₂ ≫ (AuxNs3509.auxDef_9862 S₂ hv₂).aux_sym_535) := inst
    exact h_step_12497 (AuxNs3509.auxDef_9862 S₂ hv₂).base
      (AuxNs3509.auxDef_9862 S₂ hv₂).scheme (AuxNs3509.auxDef_9862 S₂ hv₂).aux_sym_535
      Q π₂ (AuxNs3509.auxDef_9862 S₂ hv₂).ideal (AuxNs3509.auxDef_9862 S₂ hv₂).mult
      hm₂ (AuxNs3509.sheafDef_10 S₂ hv₂) h_step_37602
  have h_step_2132 : AuxNs918 (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).aux_sym_535
      [(AuxNs3509.sheafDef_10 S₁ hv₁).comap π₁] :=
    comap_of_scheme_sheaf_lem_7 (AuxNs3509.auxDef_9862 S₁ hv₁).aux_sym_535 π₁
      (AuxNs3509.sheafDef_10 S₁ hv₁) h_step_26434
  have h_step_3719 : AuxNs918 (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).aux_sym_535
      [(AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂] :=
    comap_of_scheme_sheaf_lem_7 (AuxNs3509.auxDef_9862 S₂ hv₂).aux_sym_535 π₂
      (AuxNs3509.sheafDef_10 S₂ hv₂) h_step_25821
  have hA : AuxNs3978 π₁
      (AuxNs2495.sheafDef_7 hinv S₂ (auxDef_658 A S₂)
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁)
        ((AuxNs3509.sheafDef_10 S₁ hv₁).comap π₁)).auxDef_2183.toAuxStruct71
      (AuxNs3509.auxDef_5696 S₁ hv₁ hinv (auxDef_658 A S₁)).auxDef_203 :=
    h_step_25383 h_step_23592 aux_sym_7472 h_step_366 h_step_12497 hmono B hspec hshift S₁ S₂ hP₁ hP₂
      (AuxNs3509.auxDef_9862 S₁ hv₁) h_step_46072 h_step_52746 h_step_46677
      (AuxNs3509.sheafDef_10 S₁ hv₁) h_step_32277 h_step_26434 h_step_899 π₁ h_step_26599 hdim h_step_8749 h_step_2132
  have hB : AuxNs3978 π₂
      (AuxNs2495.sheafDef_7 hinv S₂ (auxDef_658 A S₂)
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂)
        ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂)).auxDef_2183.toAuxStruct71
      (AuxNs3509.auxDef_5696 S₂ hv₂ hinv (auxDef_658 A S₂)).auxDef_203 :=
    h_step_25383 h_step_23592 aux_sym_7472 h_step_366 h_step_12497 hmono B hspec hshift S₂ S₂ hP₂ hP₂
      (AuxNs3509.auxDef_9862 S₂ hv₂) h_step_3415 h_step_33332 h_step_21945
      (AuxNs3509.sheafDef_10 S₂ hv₂) h_step_37602 h_step_25821 h_step_31636 π₂ h_step_19801 h_step_54380 h_step_46139 h_step_3719
  have hu : (AuxNs2495.sheafDef_7 hinv S₂ (auxDef_658 A S₂)
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂)
        ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂)).auxDef_2183.toAuxStruct71
      = (AuxNs2495.sheafDef_7 hinv S₂ (auxDef_658 A S₂)
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁)
        ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂)).auxDef_2183.toAuxStruct71 :=
    eq_of_heq (of_sheaf_lem_42 hinv S₂ (auxDef_658 A S₂) h_step_30024
      ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂)
      ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂) HEq.rfl)
  have h_step_5531 : AuxNs918 (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).aux_sym_535
      [(AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂] :=
    of_sheaf_list_lem_34 h_step_30024.symm
      [(AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂]
      [(AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂] HEq.rfl h_step_3719
  have h_step_40020 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).aux_sym_535],
      AuxNs4589 (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).base
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).aux_sym_535
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).ideal
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁).mult
        ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂) := by
    intro inst
    have h_step_32010 : AlgebraicGeometry.LocallyOfFiniteType
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₂ hv₂) π₂).aux_sym_535 := by
      rw [h_step_30024]
      exact inst
    exact of_sheaf_lem h_step_30024.symm inst h_step_32010
      ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂)
      ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂) HEq.rfl (@h_step_46139 h_step_32010)
  have hmid : (AuxNs2495.sheafDef_7 hinv S₂ (auxDef_658 A S₂)
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁)
        ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂)).auxDef_2183.toAuxStruct71.AuxNs202
      (AuxNs2495.sheafDef_7 hinv S₂ (auxDef_658 A S₂)
        (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁)
        ((AuxNs3509.sheafDef_10 S₁ hv₁).comap π₁)).auxDef_2183.toAuxStruct71 :=
    of_sheaf_lem_5 hinv P hmono A B hspec hshift h_step_23592
      aux_sym_7472 h_step_366 h_step_12497
      S₂ hP₂ (schemeDef_205 (AuxNs3509.auxDef_9862 S₁ hv₁) π₁) h_step_26599 h_step_19861 hdim
      ((AuxNs3509.sheafDef_10 S₂ hv₂).comap π₂)
      ((AuxNs3509.sheafDef_10 S₁ hv₁).comap π₁)
      h_step_40020 h_step_5531 h_step_8749 h_step_2132
  have e₂ := AuxNs3978.aux_decl_377 h_step_51869.of_scheme_lem_252 hB
  have e₁ := AuxNs3978.aux_decl_377 hvv'.of_scheme_lem_252 hA
  rw [hu] at e₂
  exact e₂.trans (hmid.trans e₁.symm)

theorem of_scheme_sheaf_lem_59
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (hshift : AuxNs3821 P A)
    (h_step_23592 : _root_.AuxNs6572.AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (h_step_366 : SchemeSheafNs17.schemeSheafDef_17.{u})
    (h_step_12497 : SchemeSheafNs17.schemeSheafComapDef_26.{u})
    (h_step_25383 : AuxNs703 hinv P A) (h_step_17180 : schemeComapDef_5 hinv P A)
    (aux_sym_9274 : AuxNs2545 hinv P A) (h_step_23904 : auxDef_3012 hinv P A)
    (hff : auxDef_3422.{u} P) (htv : auxDef_9576.{u}) (htm : auxDef_10311.{u})
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hP : P T.dim)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (aux_sym_1177 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.aux_sym_535 = aux_sym_1177)
    (E' : List Y.IdealSheafData)
    (hE : AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y aux_sym_1177 h).boundary E')
    (hv' : ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E').AuxNs91)
    (hP' : P ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E').dim)
    (h_step_51492 : (AuxNs2495.aux_decl_30 T).AuxNs91)
    (h_step_45302 : (schemeSheafListDef_28 T aux_sym_1177 h E').AuxNs91)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) ≫
        (AuxNs3509.auxDef_9862 (AuxNs2495.aux_decl_30 T) h_step_51492).aux_sym_535))
    (h_step_19588 : schemeDef_59
        (Limits.pullback (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 ≫ h)
          (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)) ≤
      (T.aux_sym_1880 Y aux_sym_1177 h).dim) :
    AuxNs3978 h
      (auxDef_12531 hinv A ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E')).toAuxStruct71
      (auxDef_12531 hinv A T).toAuxStruct71 := by
  have horder : AuxNs1650.{u} :=
    h_step_23592.fld_2868.aux_sym_3536
  have h_step_7617 : ∀ x : ↥((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E').scheme,
      aux_sym_9990 ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E').ideal x
        ≤ ((((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E').mult : ℕ) : ℕ∞) :=
    fun x => SchemeSheafNs17.le_of_scheme_lem_28 T h aux_sym_6589 h_step_26621 x
  by_cases h_step_23323 : aux_sym_2398 (T.ideal.comap h) T.mult = (∅ : Set ↥Y)
  · have h_step_14924 :
        (auxDef_12531 hinv A ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E')).toAuxStruct71.length = 0 :=
      aux_eq_zero_lem_1807 hinv P A _ hv' hP' h_step_7617 h_step_23323
    by_cases h_step_786 : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)
    · exact of_scheme_lem_417 h _ _ h_step_14924
        (aux_eq_zero_lem_1807 hinv P A T aux_sym_6589 hP h_step_26621 h_step_786)
    · exact h_step_17180 T ⟨hP, h_step_26621, Set.nonempty_iff_ne_empty.mpr h_step_786, aux_sym_6589⟩ h _ h_step_14924 h_step_23323
  · have h_step_52525 : (aux_sym_2398 (T.ideal.comap h) T.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr h_step_23323
    have h_step_43803 : (aux_sym_2398 T.ideal T.mult).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro aux_sym_6647
      exact h_step_23323 (comap_eq_of_scheme_lem_24 T aux_sym_6589 h aux_sym_6647)
    have h_step_47957 : AuxNs327 P T := ⟨hP, h_step_26621, h_step_43803, aux_sym_6589⟩
    have h_step_6690 : AuxNs327 P ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E') := ⟨hP', h_step_7617, h_step_52525, hv'⟩
    obtain ⟨d₁, hd₁, he₁⟩ := aux_eq_lem_9203 aux_sym_9274 h_step_23904 htv htm T h_step_47957
    obtain ⟨d₂, hd₂, he₂⟩ := aux_eq_lem_9203 aux_sym_9274 h_step_23904 htv htm
      ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E') h_step_6690
    have h_step_25474 : AuxNs2495.aux_decl_30 ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E')
        = schemeSheafListDef_28 T aux_sym_1177 h E' :=
      (aux_eq_lem_5949 ((T.aux_sym_1880 Y aux_sym_1177 h).aux_sym_5079 E')).trans rfl
    have h_step_23281 : AuxNs327 P (AuxNs2495.aux_decl_30 T) := h_step_47957.aux_lem_9489 htv
    have h_step_11008 : AuxNs327 P (schemeSheafListDef_28 T aux_sym_1177 h E') :=
      aux_lem_25764 h_step_25474 (h_step_6690.aux_lem_9489 htv)
    have h_step_5003 : AuxNs1146 (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)
        (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) h_step_51492 hinv
          (auxDef_658 A (AuxNs2495.aux_decl_30 T))).auxDef_203 d₁.auxDef_203 := hd₁
    have h_step_54461 : AuxNs1146 (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302)
        (AuxNs3509.auxDef_5696 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 hinv
          (auxDef_658 A (schemeSheafListDef_28 T aux_sym_1177 h E'))).auxDef_203 d₂.auxDef_203 :=
      aux_lem_4309 hinv A h_step_25474 ((h_step_6690.aux_lem_9489 htv).valid) h_step_45302 d₂ d₂
        HEq.rfl hd₂
    have h_step_7679 : AlgebraicGeometry.Flat
        (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) :=
      (hff (AuxNs2495.aux_decl_30 T) h_step_23281).2
    have h_step_30475 : AlgebraicGeometry.Surjective
        (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) :=
      (hff (AuxNs2495.aux_decl_30 T) h_step_23281).1
    have h_step_122 : AlgebraicGeometry.Flat
        (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302) :=
      (hff (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_11008).2
    have h_step_1463 : AlgebraicGeometry.Surjective
        (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302) :=
      (hff (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_11008).1
    have h_step_51539 : ∀ i, i < (AuxNs3509.auxDef_5696 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 hinv
          (auxDef_658 A (schemeSheafListDef_28 T aux_sym_1177 h E'))).auxDef_203.length →
        (AuxNs3509.auxDef_5696 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 hinv
          (auxDef_658 A (schemeSheafListDef_28 T aux_sym_1177 h E'))).auxDef_203.center i ≠ ⊤ :=
      fun i hi => aux_sym_9274.aux_sym_3232 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_11008 i hi
    have h_step_34882 : AlgebraicGeometry.Smooth
        (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492) :=
      AuxNs3509.aux_lem_11847 _ h_step_51492
    have h_step_30827 : AlgebraicGeometry.Smooth
        (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302) :=
      AuxNs3509.aux_lem_11847 _ h_step_45302
    have h_step_12058 := @surjective_of_scheme_lem_2 T.scheme Y h ‹AlgebraicGeometry.Smooth h› _ _
      (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)
      (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302)
      h_step_34882 h_step_30827 h_step_30475
    have h_step_41062 : ∀ D ∈ (AuxNs2495.aux_decl_30 T).boundary, D ≠ ⊤ :=
      aux_ne_lem_151 (aux_eq_lem_5949 T).symm
        (fun D hD => ne_of_scheme_sheaf_lem_5 T.boundary D hD)
    have h_step_37541 : ∀ D ∈ (schemeSheafListDef_28 T aux_sym_1177 h E').boundary, D ≠ ⊤ :=
      fun D hD => ne_of_scheme_sheaf_lem_5 E' D hD
    have h_step_17963 : SheafStruct (AuxNs2495.aux_decl_30 T).ideal (AuxNs2495.aux_decl_30 T).mult :=
      ⟨h_step_23281.aux_sym_10154, h_step_23281.fld_1585⟩
    have h_step_55985 : SheafStruct (schemeSheafListDef_28 T aux_sym_1177 h E').ideal
        (schemeSheafListDef_28 T aux_sym_1177 h E').mult :=
      ⟨h_step_11008.aux_sym_10154, h_step_11008.fld_1585⟩
    have h_step_52746 := aux_le_lem_9127 h_step_23592 horder (AuxNs2495.aux_decl_30 T) h_step_51492 h_step_26621 h_step_17963
    have h_step_33332 := aux_le_lem_9127 h_step_23592 horder (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302
      h_step_7617 h_step_55985
    have h_step_30024 := @of_scheme_sheaf_lem_199 T Y aux_sym_1177 h ‹AlgebraicGeometry.Smooth h› hq E' hE
      h_step_51492 h_step_45302 h_step_1463 h_step_12058.2.2
    rw [he₁, he₂]
    refine of_scheme_lem_501 h
      (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492)
      (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302)
      h_step_7679 h_step_30475 h_step_122 h_step_1463
      (AuxNs3509.auxDef_5696 (AuxNs2495.aux_decl_30 T) h_step_51492 hinv
        (auxDef_658 A (AuxNs2495.aux_decl_30 T))).auxDef_203
      (AuxNs3509.auxDef_5696 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 hinv
        (auxDef_658 A (schemeSheafListDef_28 T aux_sym_1177 h E'))).auxDef_203
      d₁.auxDef_203 d₂.auxDef_203 h_step_5003 h_step_54461 h_step_51539 ?_
    intro v v' h_step_51869 hvv'
    exact of_scheme_lem_27 hinv P hmono A B hspec hshift h_step_23592 aux_sym_7472 h_step_366 h_step_12497 h_step_25383 htv
      (AuxNs2495.aux_decl_30 T) (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_51492 h_step_45302 hP hP'
      h_step_26621 h_step_7617 h_step_23281.fld_1585 h_step_11008.fld_1585 h_step_41062 h_step_37541
      h_step_30475 h_step_1463 h_step_52746 h_step_33332
      (Limits.pullback.snd (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 ≫ h)
        (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
      (Limits.pullback.fst (AuxNs3509.auxDef_11962 (schemeSheafListDef_28 T aux_sym_1177 h E') h_step_45302 ≫ h)
        (AuxNs3509.auxDef_11962 (AuxNs2495.aux_decl_30 T) h_step_51492))
      h_step_12058.2.1 h_step_12058.1 h_step_30024 hqc h_step_19588 v v' h_step_51869 hvv'

end AuxNs2242

end AuxNs6572

end
