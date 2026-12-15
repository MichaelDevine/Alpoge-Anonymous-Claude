import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart8
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart27
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart86
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart59
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_scheme_lem_698 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (t : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X) (ht : t.length = 0) (hs : s.length = 0) :
    SchemesCurvesNs566 φ t s := by
  refine schemes_curves_prop_of_scheme_lem_260 φ t s ht ?_
  intro i hi _ _
  exact absurd hi (by omega)

namespace SchemesCurvesNs308

def idealSchemeIdealDef_8 {X : Scheme.{u}} (L : List X.IdealSheafData) : List X.IdealSheafData :=
  L.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem ideal_eq_of_scheme_lem_124 {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    idealSchemeIdealDef_8 ((⊤ : X.IdealSheafData) :: L) = idealSchemeIdealDef_8 L := by
  simp [idealSchemeIdealDef_8]

private theorem schemes_curves_prop_of_ideal_scheme_lem_484 {X : Scheme.{u}} {D : X.IdealSheafData}
    (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    idealSchemeIdealDef_8 (D :: L) = D :: idealSchemeIdealDef_8 L := by
  simp [idealSchemeIdealDef_8, hD]

theorem schemes_curves_eq_of_ideal_scheme_lem_1062 {X Y : Scheme.{u}} (f : Y ⟶ X) (L : List X.IdealSheafData) :
    idealSchemeIdealDef_8 (List.map (fun D => D.comap f) (idealSchemeIdealDef_8 L)) =
      idealSchemeIdealDef_8 (List.map (fun D => D.comap f) L) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      rw [ideal_eq_of_scheme_lem_124, ih]
      simp only [List.map_cons, Scheme.IdealSheafData.comap_top]
      rw [ideal_eq_of_scheme_lem_124]
    · rw [schemes_curves_prop_of_ideal_scheme_lem_484 hD]
      simp only [List.map_cons]
      by_cases hD' : D.comap f = ⊤
      · rw [hD', ideal_eq_of_scheme_lem_124, ideal_eq_of_scheme_lem_124, ih]
      · rw [schemes_curves_prop_of_ideal_scheme_lem_484 hD', schemes_curves_prop_of_ideal_scheme_lem_484 hD', ih]

noncomputable abbrev schemeDef_192 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    SchemesCurvesNs932.{u} :=
  (S.schemeDef_36 X' (q ≫ S.schemesCurvesDef_52) q).idealDef_138
    (idealSchemeIdealDef_8 (S.schemeDef_36 X' (q ≫ S.schemesCurvesDef_52) q).boundary)

def SchemesCurvesNs76 (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (A : ℕ → SchemesCurvesNs54.{u}) : Prop :=
  ∀ (h_step_hyp_23036 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (h_step_hyp_5126 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (h_step_hyp_2144 : SchemesCurvesNs384.IdealSchemeStruct6.{u})
    (h_step_hyp_57048 : SchemesCurvesNs384.IdealSchemeStruct52.{u}),
    (∀ a b : ℕ, a ≤ b → P b → P a) →
    ∀ B : SchemesCurvesNs54.{u}, (∀ j : ℕ, SchemesCurvesNs880 P j (A j) B) →
      SchemesCurvesNs544 P A →
      ∀ T T' : SchemesCurvesNs932.{u}, P T.dim → P T'.dim →
        ∀ S : SchemesCurvesNs932.{u}, S.CoreArithmeticModelNs →
          (∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞)) →
          S.dim ≤ T.dim →
          ∀ H : S.scheme.IdealSheafData,
            (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
                SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H) →
            SchemesCurvesNs108 S.schemesCurvesDef_52 [H] →
            (∀ D ∈ S.boundary, D ≠ ⊤) →
            ∀ {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q],
              (schemeDef_192 S q).CoreArithmeticModelNs →
              (schemeDef_192 S q).dim ≤ T'.dim →
              (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType (schemeDef_192 S q).schemesCurvesDef_52],
                  SchemesCurvesNs646 (schemeDef_192 S q).base
                    (schemeDef_192 S q).schemesCurvesDef_52 (schemeDef_192 S q).ideal
                    (schemeDef_192 S q).mult (H.comap q)) →
              SchemesCurvesNs108 (schemeDef_192 S q).schemesCurvesDef_52 [H.comap q] →
              SchemesCurvesNs566 q
                (SchemesCurvesNs346.idealDef_50 hinv T' (IsSchemesCurvesLePred2 A T') (schemeDef_192 S q)
                  (H.comap q)).schemesCurvesDef_138.toSchemesCurvesNs174
                (SchemesCurvesNs346.idealDef_50 hinv T (IsSchemesCurvesLePred2 A T) S H).schemesCurvesDef_138.toSchemesCurvesNs174

def IsSchemesCurvesPropPred48 (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (A : ℕ → SchemesCurvesNs54.{u}) : Prop :=
  ∀ T : SchemesCurvesNs932.{u}, MatrixLinearNs104 P T →
    ∀ {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] (t : SchemesCurvesNs174 Y),
      t.length = 0 →
      IsIdealAbsIdealIffPred2 (T.ideal.comap g) T.mult = (∅ : Set ↥Y) →
      SchemesCurvesNs566 g t (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174

noncomputable abbrev idealSchemeDef_60 (T : SchemesCurvesNs932.{u}) {Y : Scheme.{u}}
    (mvpolyPolyMvpolyDef_40 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : SchemesCurvesNs932.{u} :=
  ((SchemesCurvesNs346.schemesCurvesDef_4 T).schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 (idealSchemeIdealDef_8 E')

theorem schemes_curves_prop_lem_138
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (h_step_hyp_24638 : SchemesCurvesNs544 P A)
    (h_step_hyp_26666 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (h_le_hyp_88 : SchemesCurvesNs384.IdealSchemeStruct6.{u})
    (h_step_hyp_14174 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (T : SchemesCurvesNs932.{u}) (hP : P T.dim)
    (S : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (hdim : S.dim ≤ T.dim)
    (H H' : S.scheme.IdealSheafData)
    (hH : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (h_step_hyp_41032 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H])
    (h_lt_hyp_1960 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H')
    (h_step_hyp_61448 : SchemesCurvesNs108 S.schemesCurvesDef_52 [H']) :
    (SchemesCurvesNs346.idealDef_50 hinv T (IsSchemesCurvesLePred2 A T) S H).schemesCurvesDef_138.toSchemesCurvesNs174.SchemesCurvesNs26
      (SchemesCurvesNs346.idealDef_50 hinv T (IsSchemesCurvesLePred2 A T) S H').schemesCurvesDef_138.toSchemesCurvesNs174 := by
  have h_step_hyp_61696 : AlgebraicGeometry.Smooth (𝟙 S.scheme) := inferInstance
  have h_step_hyp_1976 : AlgebraicGeometry.Flat (𝟙 S.scheme) := inferInstance
  have h_surj_hyp_74 : AlgebraicGeometry.Surjective (𝟙 S.scheme) := inferInstance
  have h_finite_hyp_128 : AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52 := core_arithmetic_eq_lem_15176.val_fld_6262
  have hpb : SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme) = S := by
    simp [SchemesCurvesNs182.schemeDef_170, SchemesCurvesNs932.schemeDef_36]
  have h_eq_hyp_5430 : (SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme)).CoreArithmeticModelNs := by rw [hpb]; exact core_arithmetic_eq_lem_15176
  have h_le_hyp_14748 : (SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme)).dim ≤ T.dim := by rw [hpb]; exact hdim
  have h_step_hyp_29630 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme)).schemesCurvesDef_52],
      SchemesCurvesNs646 (SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme)).base
        (SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme)).schemesCurvesDef_52
        (SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme)).ideal
        (SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme)).mult H := by
    intro inst
    exact schemes_curves_prop_of_ideal_lem_4 hpb inst h_finite_hyp_128 H H HEq.rfl (@hH h_finite_hyp_128)
  have h_step_hyp_50498 : SchemesCurvesNs108 (SchemesCurvesNs182.schemeDef_170 S (𝟙 S.scheme)).schemesCurvesDef_52 [H] :=
    schemes_curves_prop_of_ideal_lem_178 hpb [H] [H] HEq.rfl h_step_hyp_41032
  have hA := SchemesCurvesNs384.schemes_curves_prop_of_ideal_lem_294 h_step_hyp_26666 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 hinv P hmono A B hspec
    T hP S core_arithmetic_eq_lem_15176 h_step_hyp_30152 hdim H hH h_step_hyp_41032 (𝟙 S.scheme) h_eq_hyp_5430 h_le_hyp_14748 H h_step_hyp_29630 h_step_hyp_50498
  have hB := SchemesCurvesNs384.schemes_curves_prop_of_ideal_lem_294 h_step_hyp_26666 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 hinv P hmono A B hspec
    T hP S core_arithmetic_eq_lem_15176 h_step_hyp_30152 hdim H' h_lt_hyp_1960 h_step_hyp_61448 (𝟙 S.scheme) h_eq_hyp_5430 h_le_hyp_14748 H h_step_hyp_29630 h_step_hyp_50498
  exact hA.core_arithmetic_prop_lem_28 hB (SchemesCurvesNs174.closed_scheme_lt_lem _)

private theorem schemes_curves_eq_of_ideal_scheme_lem_718 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)

private theorem schemes_curves_eq_lem_910 (T : SchemesCurvesNs932.{u}) :
    (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary = idealSchemeIdealDef_8 T.boundary := by
  rw [SchemesCurvesNs346.schemes_curves_ne_lem_8]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))

private theorem schemes_curves_eq_of_ideal_scheme_lem_524 {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : SchemesCurvesNs932.SchemesCurvesNs256 L L') : idealSchemeIdealDef_8 L = idealSchemeIdealDef_8 L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : idealSchemeIdealDef_8 L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = idealSchemeIdealDef_8 L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)

private theorem schemes_curves_eq_of_ideal_scheme_lem_446 {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : idealSchemeIdealDef_8 L = idealSchemeIdealDef_8 L') :
    idealSchemeIdealDef_8 (List.map (fun D => D.comap g) L)
      = idealSchemeIdealDef_8 (List.map (fun D => D.comap g) L') := by
  rw [← schemes_curves_eq_of_ideal_scheme_lem_1062 g L, ← schemes_curves_eq_of_ideal_scheme_lem_1062 g L', hL]

private theorem schemes_curves_eq_of_ideal_scheme_lem_148 {k : Type u} [matrix_linear_le_lem_842 : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := matrix_linear_le_lem_842, scheme := Z, schemesCurvesDef_52 := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : SchemesCurvesNs932.{u}) =
      { base := k, instField := matrix_linear_le_lem_842, scheme := Z, schemesCurvesDef_52 := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl

theorem schemes_curves_prop_of_ideal_surj_lem_10 (T : SchemesCurvesNs932.{u}) {Y : Scheme.{u}}
    (mvpolyPolyMvpolyDef_40 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.schemesCurvesDef_52 = mvpolyPolyMvpolyDef_40)
    (E' : List Y.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).boundary E')
    (h_eq_hyp_8992 : (SchemesCurvesNs346.schemesCurvesDef_4 T).CoreArithmeticModelNs)
    (h_eq_hyp_7868 : (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E').CoreArithmeticModelNs)
    [AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 ≫ h)
        (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))] :
    schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868)
        (Limits.pullback.fst
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)) =
      schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)
        (Limits.pullback.snd
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)) := by
  subst hq
  have h_diff_on_diff_eventually_hyp :
      Limits.pullback.fst
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
        (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
      = Limits.pullback.snd
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
        SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992 := Limits.pullback.condition
  have h_step_hyp_13684 :
      (Limits.pullback.fst
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
        SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868) ≫ h
      = Limits.pullback.snd
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
        SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992 :=
    (Category.assoc _ _ _).trans h_diff_on_diff_eventually_hyp
  have hti : SchemesCurvesNs504.IsIdealIdealLePred (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868
      = (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992).comap h := by
    have : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := h_eq_hyp_8992.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := h_eq_hyp_8992.val_fld_6262
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.schemesCurvesDef_52) := h_eq_hyp_7868.val_fld_6262
    exact schemes_curves_eq_of_ideal_scheme_lem_940 T.base T.schemesCurvesDef_52 h T.ideal T.mult
  have h_step_hyp_26332 := congrArg (fun φ => φ ≫ T.schemesCurvesDef_52) h_step_hyp_13684
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 :
      Limits.pullback.fst
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
        (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫
          (h ≫ T.schemesCurvesDef_52))
      = Limits.pullback.snd
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
        (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992 ≫ T.schemesCurvesDef_52) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (h_step_hyp_26332.trans (Category.assoc _ _ _)))
  have core_arithmetic_le_lem_4728 := congrArg (fun J => (J.comap
      (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868)).comap
      (Limits.pullback.fst
        (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
        (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))) hti
  have core_arithmetic_le_lem_2850 :
      (((SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992).comap h).comap
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868)).comap
        (Limits.pullback.fst
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
      = (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992).comap
        (Limits.pullback.fst
            (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
            (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)))
      (Scheme.IdealSheafData.comap_comp
        (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)
        (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) _ _).symm
  have core_arithmetic_le_lem_3670 := congrArg
      (fun φ => (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992).comap φ) h_diff_on_diff_eventually_hyp
  have core_arithmetic_le_lem_3792 :
      (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992).comap
          (Limits.pullback.snd
              (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
              (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
            SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)
      = ((SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992).comap
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)).comap
        (Limits.pullback.snd
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)) :=
    Scheme.IdealSheafData.comap_comp
      (SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) _ _
  have h_ideal_norm_ideal_le_hyp_10 :
      ((SchemesCurvesNs504.IsIdealIdealLePred (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868).comap
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868)).comap
        (Limits.pullback.fst
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
      = ((SchemesCurvesNs504.IsIdealIdealLePred (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992).comap
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)).comap
        (Limits.pullback.snd
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)) :=
    core_arithmetic_le_lem_4728.trans (core_arithmetic_le_lem_2850.trans (core_arithmetic_le_lem_3670.trans core_arithmetic_le_lem_3792))
  have h_step_hyp_398 : idealSchemeIdealDef_8 E' = idealSchemeIdealDef_8 (List.map (fun D => D.comap h) T.boundary) :=
    (schemes_curves_eq_of_ideal_scheme_lem_524 hE).symm
  have mvpoly_poly_eq_lem_1986 :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
            (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)))
        (List.map (fun D => D.comap
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868))
          (idealSchemeIdealDef_8 E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
              (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
            SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868))
          (idealSchemeIdealDef_8 E') := schemes_curves_eq_of_ideal_scheme_lem_718 _ _ _
  have hb :
      idealSchemeIdealDef_8 (List.map (fun D => D.comap
          (Limits.pullback.fst
            (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
            (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)))
        (List.map (fun D => D.comap
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868))
          (idealSchemeIdealDef_8 E')))
      = idealSchemeIdealDef_8 (List.map (fun D => D.comap
          (Limits.pullback.snd
            (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
            (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)))
        (List.map (fun D => D.comap
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
          (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary)) :=
    calc idealSchemeIdealDef_8 (List.map (fun D => D.comap
          (Limits.pullback.fst
            (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
            (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)))
        (List.map (fun D => D.comap
          (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868))
          (idealSchemeIdealDef_8 E')))
        = idealSchemeIdealDef_8 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
                (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
              SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868))
            (idealSchemeIdealDef_8 E')) := congrArg idealSchemeIdealDef_8 mvpoly_poly_eq_lem_1986
      _ = idealSchemeIdealDef_8 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
                (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
              SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868))
            E') := schemes_curves_eq_of_ideal_scheme_lem_1062 _ _
      _ = idealSchemeIdealDef_8 (List.map (fun D => D.comap
            (Limits.pullback.fst
                (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
                (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
              SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868))
            (List.map (fun D => D.comap h) T.boundary)) := schemes_curves_eq_of_ideal_scheme_lem_446 _ h_step_hyp_398
      _ = idealSchemeIdealDef_8 (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
                (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
              SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868) ≫ h))
            T.boundary) := congrArg idealSchemeIdealDef_8 (schemes_curves_eq_of_ideal_scheme_lem_718 _ h _)
      _ = idealSchemeIdealDef_8 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
                (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
              SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
            T.boundary) :=
          congrArg (fun φ => idealSchemeIdealDef_8 (List.map (fun D => D.comap φ) T.boundary)) h_step_hyp_13684
      _ = idealSchemeIdealDef_8 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
                (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
              SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
            (idealSchemeIdealDef_8 T.boundary)) := (schemes_curves_eq_of_ideal_scheme_lem_1062 _ _).symm
      _ = idealSchemeIdealDef_8 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
                (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
              SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
            (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary) :=
          congrArg (fun L => idealSchemeIdealDef_8 (List.map (fun D => D.comap
            (Limits.pullback.snd
                (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
                (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
              SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)) L))
            (schemes_curves_eq_lem_910 T).symm
      _ = idealSchemeIdealDef_8 (List.map (fun D => D.comap
            (Limits.pullback.snd
              (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T (h ≫ T.schemesCurvesDef_52) h E') h_eq_hyp_7868 ≫ h)
              (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)))
          (List.map (fun D => D.comap
            (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
            (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary)) :=
          congrArg idealSchemeIdealDef_8 (schemes_curves_eq_of_ideal_scheme_lem_718 _ _ _).symm
  exact schemes_curves_eq_of_ideal_scheme_lem_148 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_ideal_norm_ideal_le_hyp_10 rfl hb

private theorem schemes_curves_eq_of_ideal_scheme_lem_1088 {X : Scheme.{u}}
    (p : X.IdealSheafData → Bool) (hp : ∀ D : X.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (L : List X.IdealSheafData) : L.filter p = idealSchemeIdealDef_8 L := by
  induction L with
  | nil => rfl
  | cons D L ih =>
    by_cases hD : D = ⊤
    · subst hD
      have hpf : p (⊤ : X.IdealSheafData) = false := by
        cases hb : p (⊤ : X.IdealSheafData) with
        | false => rfl
        | true => exact absurd ((hp ⊤).1 hb) (fun coeff_ne_zero_of_val_lem => coeff_ne_zero_of_val_lem rfl)
      rw [ideal_eq_of_scheme_lem_124]
      simp [hpf, ih]
    · have matrix_linear_exists_lem_288 : p D = true := (hp D).2 hD
      rw [schemes_curves_prop_of_ideal_scheme_lem_484 hD]
      simp [matrix_linear_exists_lem_288, ih]

private theorem schemes_curves_eq_lem_1468 (S : SchemesCurvesNs932.{u}) :
    SchemesCurvesNs346.schemesCurvesDef_4 S = S.idealDef_138 (idealSchemeIdealDef_8 S.boundary) := by
  rw [SchemesCurvesNs346.schemes_curves_ne_lem_4]
  exact congrArg S.idealDef_138
    (schemes_curves_eq_of_ideal_scheme_lem_1088 _ (fun D => by simp) S.boundary)

private theorem schemes_curves_ne_of_ideal_scheme_lem_10 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ∀ D ∈ idealSchemeIdealDef_8 L, D ≠ ⊤ := by
  induction L with
  | nil =>
    intro D hD
    simp [idealSchemeIdealDef_8] at hD
  | cons C L ih =>
    intro D hD
    by_cases hC : C = ⊤
    · subst hC
      rw [ideal_eq_of_scheme_lem_124] at hD
      exact ih D hD
    · rw [schemes_curves_prop_of_ideal_scheme_lem_484 hC] at hD
      rcases List.mem_cons.1 hD with h1 | h1
      · subst h1; exact hC
      · exact ih D h1

private theorem schemes_curves_prop_lem_204 (hinv : IdealSchemeStruct56.{u})
    (A : ℕ → SchemesCurvesNs54.{u}) {S₁ S₂ : SchemesCurvesNs932.{u}} (hS : S₁ = S₂)
    (hv₁ : S₁.CoreArithmeticModelNs) (hv₂ : S₂.CoreArithmeticModelNs) (e₁ : SchemesCurvesNs430 S₁.scheme) (e₂ : SchemesCurvesNs430 S₂.scheme)
    (hee : HEq e₁ e₂)
    (hd : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 S₁ hv₁)
        (SchemesCurvesNs504.schemesCurvesDef_376 S₁ hv₁ hinv (IsSchemesCurvesLePred2 A S₁)).schemesCurvesDef_28 e₁.schemesCurvesDef_28) :
    SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 S₂ hv₂)
        (SchemesCurvesNs504.schemesCurvesDef_376 S₂ hv₂ hinv (IsSchemesCurvesLePred2 A S₂)).schemesCurvesDef_28 e₂.schemesCurvesDef_28 := by
  subst hS
  cases hee
  exact hd

private theorem schemes_curves_prop_lem_1282 {P : ℕ → Prop} {S₁ S₂ : SchemesCurvesNs932.{u}}
    (hS : S₁ = S₂) (hy : MatrixLinearNs104 P S₁) : MatrixLinearNs104 P S₂ := by
  subst hS
  exact hy

private theorem schemes_curves_prop_of_surj_scheme_lem_16 {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Flat h] {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    (hf₁ : AlgebraicGeometry.Flat c₁) (hs₁ : AlgebraicGeometry.Surjective c₁)
    (hf₂ : AlgebraicGeometry.Flat c₂) (hs₂ : AlgebraicGeometry.Surjective c₂)
    (t₁ : SchemesCurvesNs174 C₁) (t₂ : SchemesCurvesNs174 C₂) (s₁ : SchemesCurvesNs174 X) (s₂ : SchemesCurvesNs174 Y)
    (hd₁ : SchemesCurvesNs138 c₁ t₁ s₁) (hd₂ : SchemesCurvesNs138 c₂ t₂ s₂)
    (h_eq_hyp_9002 : ∀ i, i < t₂.length → t₂.center i ≠ ⊤)
    (hcomp : ∀ v v' : SchemesCurvesNs174 (Limits.pullback (c₂ ≫ h) c₁),
      SchemesCurvesNs138 (Limits.pullback.fst (c₂ ≫ h) c₁) v t₂ →
      SchemesCurvesNs138 (Limits.pullback.snd (c₂ ≫ h) c₁) v' t₁ →
      v.schemesCurvesDef_272.SchemesCurvesNs26 v'.schemesCurvesDef_272) :
    SchemesCurvesNs566 h s₂ s₁ := by
  have := hf₁
  have := hs₁
  have := hf₂
  have := hs₂
  have hfc : AlgebraicGeometry.Flat (c₂ ≫ h) :=
    CategoryTheory.MorphismProperty.comp_mem _ c₂ h inferInstance inferInstance
  have h_step_hyp_53940 : AlgebraicGeometry.Flat (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have h_surj_hyp_20 : AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := inferInstance
  have hw : SchemesCurvesNs138 h (s₁.schemeDef_66 h) s₁ :=
    schemes_curves_prop_of_scheme_lem_712 s₁ h
  refine (SchemesCurvesNs138.schemes_curves_prop_of_scheme_lem_422 hw).core_arithmetic_prop_lem_14 ?_
  have hu : SchemesCurvesNs138 (c₂ ≫ h) (s₁.schemeDef_66 (c₂ ≫ h)) s₁ :=
    schemes_curves_prop_of_scheme_lem_712 s₁ (c₂ ≫ h)
  have hu' : SchemesCurvesNs138 c₂ (s₁.schemeDef_66 (c₂ ≫ h)) (s₁.schemeDef_66 h) :=
    hu.schemes_curves_prop_of_scheme_lem_10
  have core_arithmetic_eq_lem_15176 : SchemesCurvesNs138 (Limits.pullback.fst (c₂ ≫ h) c₁)
      ((s₁.schemeDef_66 (c₂ ≫ h)).schemeDef_66 (Limits.pullback.fst (c₂ ≫ h) c₁))
      (s₁.schemeDef_66 (c₂ ≫ h)) := schemes_curves_prop_of_scheme_lem_712 _ _
  have matrix_linear_eq_lem_4296 : SchemesCurvesNs138 (Limits.pullback.fst (c₂ ≫ h) c₁)
      (t₂.schemeDef_66 (Limits.pullback.fst (c₂ ≫ h) c₁)) t₂ :=
    schemes_curves_prop_of_scheme_lem_712 _ _
  have hv1 : SchemesCurvesNs138 (Limits.pullback.snd (c₂ ≫ h) c₁)
      (t₁.schemeDef_66 (Limits.pullback.snd (c₂ ≫ h) c₁)) t₁ :=
    schemes_curves_prop_of_scheme_lem_712 _ _
  have e1 : SchemesCurvesNs138 (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      ((s₁.schemeDef_66 (c₂ ≫ h)).schemeDef_66 (Limits.pullback.fst (c₂ ≫ h) c₁)) s₁ :=
    (core_arithmetic_eq_lem_15176.comp hu).schemes_curves_prop_of_scheme_lem_4 Limits.pullback.condition
  have e2 : SchemesCurvesNs138 (Limits.pullback.snd (c₂ ≫ h) c₁ ≫ c₁)
      (t₁.schemeDef_66 (Limits.pullback.snd (c₂ ≫ h) c₁)) s₁ := hv1.comp hd₁
  have matrix_linear_eq_lem_9940 : ((s₁.schemeDef_66 (c₂ ≫ h)).schemeDef_66
      (Limits.pullback.fst (c₂ ≫ h) c₁)).SchemesCurvesNs26
      (t₁.schemeDef_66 (Limits.pullback.snd (c₂ ≫ h) c₁)) := e1.convex_measure_mem_lem_14 e2
  have hmid : (s₁.schemeDef_66 (c₂ ≫ h)).schemesCurvesDef_272.SchemesCurvesNs26 t₂.schemesCurvesDef_272 :=
    SchemesCurvesNs138.core_arithmetic_prop_lem_28 core_arithmetic_eq_lem_15176.schemesCurvesDef_272 matrix_linear_eq_lem_4296.schemesCurvesDef_272
      ((matrix_linear_eq_lem_9940.schemesCurvesDef_272).trans (hcomp _ _ matrix_linear_eq_lem_4296 hv1).symm)
  have hfin : (s₁.schemeDef_66 h).schemesCurvesDef_272.SchemesCurvesNs26 s₂.schemesCurvesDef_272 :=
    SchemesCurvesNs138.core_arithmetic_prop_lem_28 hu'.schemesCurvesDef_272 hd₂.schemesCurvesDef_272 hmid
  exact hfin.trans (SchemesCurvesNs174.schemes_curves_prop_of_scheme_lem_20 s₂
    (fun i hi => hd₂.schemes_curves_ne_of_scheme_lem_6 h_eq_hyp_9002 i hi))

private theorem surj_prop_of_scheme_lem_2 {X Y : Scheme.{u}} (h : Y ⟶ X)
    [AlgebraicGeometry.Smooth h]
    {C₁ C₂ : Scheme.{u}} (c₁ : C₁ ⟶ X) (c₂ : C₂ ⟶ Y)
    [AlgebraicGeometry.Smooth c₁] [AlgebraicGeometry.Smooth c₂]
    [AlgebraicGeometry.Surjective c₁] :
    AlgebraicGeometry.Smooth (Limits.pullback.fst (c₂ ≫ h) c₁) ∧
      AlgebraicGeometry.Smooth (Limits.pullback.snd (c₂ ≫ h) c₁) ∧
        AlgebraicGeometry.Surjective (Limits.pullback.fst (c₂ ≫ h) c₁) := by
  have hcc : AlgebraicGeometry.Smooth (c₂ ≫ h) := inferInstance
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem schemes_curves_eq_of_scheme_lem_440 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) :
    schemeDef_192 S q = SchemesCurvesNs346.schemesCurvesDef_4 (S.schemeDef_36 X' (q ≫ S.schemesCurvesDef_52) q) :=
  (schemes_curves_eq_lem_1468 (S.schemeDef_36 X' (q ≫ S.schemesCurvesDef_52) q)).symm

private theorem schemes_curves_ne_lem_42 {S₁ S₂ : SchemesCurvesNs932.{u}} (hS : S₁ = S₂)
    (hb : ∀ D ∈ S₁.boundary, D ≠ ⊤) : ∀ D ∈ S₂.boundary, D ≠ ⊤ := by
  subst hS
  exact hb

private theorem schemes_curves_ne_of_surj_lem (S : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs)
    [AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 S core_arithmetic_eq_lem_15176)]
    (hb : ∀ D ∈ S.boundary, D ≠ ⊤) :
    ∀ D ∈ (SchemesCurvesNs504.schemesCurvesDef_618 S core_arithmetic_eq_lem_15176).boundary, D ≠ ⊤ := by
  refine schemes_curves_ne_lem_42 (SchemesCurvesNs680.schemes_curves_eq_lem_2778 S core_arithmetic_eq_lem_15176).symm ?_
  intro D hD
  have val_fld_5152 : D ∈ List.map (fun D₀ : S.scheme.IdealSheafData =>
      D₀.comap (SchemesCurvesNs504.schemesCurvesDef_756 S core_arithmetic_eq_lem_15176)) S.boundary := hD
  obtain ⟨D₀, h_eq_hyp_3386, rfl⟩ := List.mem_map.1 val_fld_5152
  exact (schemes_curves_iff_of_ideal_surj_lem (SchemesCurvesNs504.schemesCurvesDef_756 S core_arithmetic_eq_lem_15176) D₀).2 (hb D₀ h_eq_hyp_3386)

private theorem schemes_curves_le_lem_394 (h_step_hyp_26666 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u})
    (horder : SchemesCurvesNs236.{u}) (S : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (hmax : IdealStruct26 S.ideal S.mult) :
    ∀ x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 S core_arithmetic_eq_lem_15176).scheme,
      idealIdealDef_62 (SchemesCurvesNs504.schemesCurvesDef_618 S core_arithmetic_eq_lem_15176).ideal x
        ≤ ((SchemesCurvesNs504.schemesCurvesDef_618 S core_arithmetic_eq_lem_15176).mult : ℕ∞) := by
  have h_step_hyp_58940 := SchemesCurvesNs504.schemes_curves_prop_lem_1284 S core_arithmetic_eq_lem_15176 (h_step_hyp_26666.val_fld_6400 S core_arithmetic_eq_lem_15176 h_step_hyp_30152)
  have h_exp_le_hyp_16 : (SchemesCurvesNs504.schemesCurvesDef_618 S core_arithmetic_eq_lem_15176).CoreArithmeticModelNs :=
    h_step_hyp_26666.val_fld_5128 S core_arithmetic_eq_lem_15176 h_step_hyp_30152 h_step_hyp_58940
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth S.schemesCurvesDef_52 := core_arithmetic_eq_lem_15176.smooth
  have hft : AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52 := core_arithmetic_eq_lem_15176.val_fld_6262
  have hcz : CharZero S.base := core_arithmetic_eq_lem_15176.charZero
  have h_step_hyp_30736 : IsNoetherianRing S.base := inferInstance
  have h_step_hyp_38016 : AlgebraicGeometry.Smooth (SchemesCurvesNs504.schemesCurvesDef_756 S core_arithmetic_eq_lem_15176) :=
    SchemesCurvesNs504.schemes_curves_prop_lem_552 S core_arithmetic_eq_lem_15176
  have hs : 1 ≤ SchemesCurvesNs504.schemesCurvesDef_746 S := h_exp_le_hyp_16.one_le_mult
  have h_step_hyp_48764 : IsIdealIdealIffPred (SchemesCurvesNs504.IsIdealIdealLePred S core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.schemesCurvesDef_746 S) :=
    horder.schemes_curves_prop_of_ideal_scheme_lem_544 S.base S.scheme S.schemesCurvesDef_52 S.ideal S.mult core_arithmetic_eq_lem_15176.one_le_mult hmax
      (SchemesCurvesNs504.schemesCurvesDef_746 S) hs
  have h_step_hyp_14570 : ∀ y : ↥S.scheme, idealIdealDef_62 (SchemesCurvesNs504.IsIdealIdealLePred S core_arithmetic_eq_lem_15176) y
      ≤ ((SchemesCurvesNs504.schemesCurvesDef_746 S : ℕ) : ℕ∞) := h_step_hyp_48764
  intro x
  show idealIdealDef_62 ((SchemesCurvesNs504.IsIdealIdealLePred S core_arithmetic_eq_lem_15176).comap (SchemesCurvesNs504.schemesCurvesDef_756 S core_arithmetic_eq_lem_15176)) x
      ≤ ((SchemesCurvesNs504.schemesCurvesDef_746 S : ℕ) : ℕ∞)
  rw [schemes_curves_eq_of_ideal_scheme_lem_772 S.base S.schemesCurvesDef_52 (SchemesCurvesNs504.schemesCurvesDef_756 S core_arithmetic_eq_lem_15176)
    (SchemesCurvesNs504.IsIdealIdealLePred S core_arithmetic_eq_lem_15176) x]
  exact h_step_hyp_14570 _

private theorem schemes_curves_prop_lem_78
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (hshift : SchemesCurvesNs544 P A)
    (h_step_hyp_26666 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (h_le_hyp_88 : SchemesCurvesNs384.IdealSchemeStruct6.{u})
    (h_step_hyp_14174 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (h_step_hyp_28732 : SchemesCurvesNs76 hinv P A) (htv : IsSchemesCurvesEqPred290.{u})
    (S₁ S₂ : SchemesCurvesNs932.{u}) (hv₁ : S₁.CoreArithmeticModelNs) (hv₂ : S₂.CoreArithmeticModelNs)
    (hP₁ : P S₁.dim) (hP₂ : P S₂.dim)
    (h_step_hyp_2926 : ∀ x : ↥S₁.scheme, idealIdealDef_62 S₁.ideal x ≤ (S₁.mult : ℕ∞))
    (h_step_hyp_8664 : ∀ x : ↥S₂.scheme, idealIdealDef_62 S₂.ideal x ≤ (S₂.mult : ℕ∞))
    (h_step_hyp_35566 : (IsIdealAbsIdealIffPred2 S₁.ideal S₁.mult).Nonempty)
    (h_step_hyp_34056 : (IsIdealAbsIdealIffPred2 S₂.ideal S₂.mult).Nonempty)
    (h_ne_hyp_442 : ∀ D ∈ S₁.boundary, D ≠ ⊤) (h_ne_hyp_16 : ∀ D ∈ S₂.boundary, D ≠ ⊤)
    (h_surj_hyp_8 : AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 S₁ hv₁))
    (h_surj_hyp_40 : AlgebraicGeometry.Surjective (SchemesCurvesNs504.schemesCurvesDef_756 S₂ hv₂))
    (h_step_hyp_59600 : ∀ x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).scheme,
      idealIdealDef_62 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).ideal x
        ≤ ((SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).mult : ℕ∞))
    (h_step_hyp_37746 : ∀ x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).scheme,
      idealIdealDef_62 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).ideal x
        ≤ ((SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).mult : ℕ∞))
    {Q : Scheme.{u}}
    (π₁ : Q ⟶ (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).scheme)
    (π₂ : Q ⟶ (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).scheme)
    (h_step_hyp_41588 : AlgebraicGeometry.Smooth π₁) (h_step_hyp_60764 : AlgebraicGeometry.Smooth π₂)
    (h_step_hyp_34070 : schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂
      = schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁)
    (hqc : AlgebraicGeometry.QuasiCompact
      (π₁ ≫ (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52))
    (hdim : (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).dim ≤ S₂.dim)
    (v v' : SchemesCurvesNs174 Q)
    (h_eq_hyp_9068 : SchemesCurvesNs138 π₂ v
      (SchemesCurvesNs504.schemesCurvesDef_376 S₂ hv₂ hinv (IsSchemesCurvesLePred2 A S₂)).schemesCurvesDef_28)
    (hvv' : SchemesCurvesNs138 π₁ v'
      (SchemesCurvesNs504.schemesCurvesDef_376 S₁ hv₁ hinv (IsSchemesCurvesLePred2 A S₁)).schemesCurvesDef_28) :
    v.schemesCurvesDef_272.SchemesCurvesNs26 v'.schemesCurvesDef_272 := by
  have := hqc
  have := h_surj_hyp_8
  have := h_surj_hyp_40
  have := h_step_hyp_41588
  have := h_step_hyp_60764
  have h_eq_hyp_470 := SchemesCurvesNs504.schemes_curves_prop_lem_1284 S₁ hv₁ (h_step_hyp_26666.val_fld_6400 S₁ hv₁ h_step_hyp_2926)
  have h_eq_hyp_2680 := SchemesCurvesNs504.schemes_curves_prop_lem_1284 S₂ hv₂ (h_step_hyp_26666.val_fld_6400 S₂ hv₂ h_step_hyp_8664)
  have h_eq_hyp_8014 : (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).CoreArithmeticModelNs :=
    h_step_hyp_26666.val_fld_5128 S₁ hv₁ h_step_hyp_2926 h_eq_hyp_470
  have h_eq_hyp_564 : (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).CoreArithmeticModelNs :=
    h_step_hyp_26666.val_fld_5128 S₂ hv₂ h_step_hyp_8664 h_eq_hyp_2680
  have : AlgebraicGeometry.Smooth (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52 := h_eq_hyp_8014.smooth
  have : AlgebraicGeometry.Smooth (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).schemesCurvesDef_52 := h_eq_hyp_564.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52 := h_eq_hyp_8014.val_fld_6262
  have : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).schemesCurvesDef_52 := h_eq_hyp_564.val_fld_6262
  have : CharZero (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).base := h_eq_hyp_8014.charZero
  have : CharZero (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).base := h_eq_hyp_564.charZero
  have hm₁ : 1 ≤ (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).mult := h_eq_hyp_8014.one_le_mult
  have hm₂ : 1 ≤ (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).mult := h_eq_hyp_564.one_le_mult
  have h_le_hyp_12964 : (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).dim ≤ S₁.dim :=
    h_step_hyp_26666.schemes_curves_le_lem_278 S₁ hv₁
  have h_le_hyp_6096 : (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).dim ≤ S₂.dim :=
    h_step_hyp_26666.schemes_curves_le_lem_278 S₂ hv₂
  have h_step_hyp_36572 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52],
      SchemesCurvesNs646 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).base
        (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52
        (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).ideal
        (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).mult
        (SchemesCurvesNs504.idealDef_108 S₁ hv₁) := by
    intro _inst
    exact h_step_hyp_26666.val_fld_3488 S₁ hv₁ h_eq_hyp_470
  have h_step_hyp_42598 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).schemesCurvesDef_52],
      SchemesCurvesNs646 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).base
        (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).schemesCurvesDef_52
        (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).ideal
        (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).mult
        (SchemesCurvesNs504.idealDef_108 S₂ hv₂) := by
    intro _inst
    exact h_step_hyp_26666.val_fld_3488 S₂ hv₂ h_eq_hyp_2680
  have h_step_hyp_29944 : SchemesCurvesNs108 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52
      [SchemesCurvesNs504.idealDef_108 S₁ hv₁] := h_step_hyp_26666.val_fld_4582 S₁ hv₁ h_eq_hyp_470
  have h_step_hyp_29224 : SchemesCurvesNs108 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).schemesCurvesDef_52
      [SchemesCurvesNs504.idealDef_108 S₂ hv₂] := h_step_hyp_26666.val_fld_4582 S₂ hv₂ h_eq_hyp_2680
  have h_mem_hyp_80 : ∀ D ∈ (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).boundary, D ≠ ⊤ :=
    schemes_curves_ne_of_surj_lem S₁ hv₁ h_ne_hyp_442
  have h_mem_hyp_2452 : ∀ D ∈ (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).boundary, D ≠ ⊤ :=
    schemes_curves_ne_of_surj_lem S₂ hv₂ h_ne_hyp_16
  have h_step_hyp_4434 : ((SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemeDef_36 Q
      (π₁ ≫ (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52) π₁).CoreArithmeticModelNs :=
    core_arithmetic_prop_lem_2620.scheme_fld_14 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) h_eq_hyp_8014 Q
      (π₁ ≫ (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52) π₁ rfl
  have h_eq_hyp_4590 : (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).CoreArithmeticModelNs := by
    rw [schemes_curves_eq_of_scheme_lem_440]
    exact htv _ h_step_hyp_4434
  have h_eq_hyp_3484 : (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).CoreArithmeticModelNs := by
    rw [h_step_hyp_34070]
    exact h_eq_hyp_4590
  have h_le_hyp_14974 : (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).dim ≤ S₂.dim := by
    rw [h_step_hyp_34070]
    exact hdim
  have h_step_hyp_22468 : ∀ x : ↥(schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).scheme,
      idealIdealDef_62 (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).ideal x
        ≤ ((schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).mult : ℕ∞) :=
    fun x => SchemesCurvesNs384.schemes_curves_le_of_scheme_lem_44 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁ h_eq_hyp_8014 h_step_hyp_59600 x
  have h_step_hyp_9942 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).schemesCurvesDef_52],
      SchemesCurvesNs646 (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).base
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).schemesCurvesDef_52
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).ideal
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).mult
        ((SchemesCurvesNs504.idealDef_108 S₁ hv₁).comap π₁) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₁ ≫ (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52) := inst
    exact h_step_hyp_14174 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).base
      (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).scheme (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52
      Q π₁ (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).ideal (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).mult
      hm₁ (SchemesCurvesNs504.idealDef_108 S₁ hv₁) h_step_hyp_36572
  have h_step_hyp_52106 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).schemesCurvesDef_52],
      SchemesCurvesNs646 (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).base
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).schemesCurvesDef_52
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).ideal
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).mult
        ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂) := by
    intro inst
    have : AlgebraicGeometry.LocallyOfFiniteType
        (π₂ ≫ (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).schemesCurvesDef_52) := inst
    exact h_step_hyp_14174 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).base
      (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).scheme (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).schemesCurvesDef_52
      Q π₂ (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).ideal (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).mult
      hm₂ (SchemesCurvesNs504.idealDef_108 S₂ hv₂) h_step_hyp_42598
  have h_step_hyp_2484 : SchemesCurvesNs108 (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).schemesCurvesDef_52
      [(SchemesCurvesNs504.idealDef_108 S₁ hv₁).comap π₁] :=
    schemes_curves_prop_of_ideal_lem_14 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁).schemesCurvesDef_52 π₁
      (SchemesCurvesNs504.idealDef_108 S₁ hv₁) h_step_hyp_29944
  have h_step_hyp_4220 : SchemesCurvesNs108 (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).schemesCurvesDef_52
      [(SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂] :=
    schemes_curves_prop_of_ideal_lem_14 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂).schemesCurvesDef_52 π₂
      (SchemesCurvesNs504.idealDef_108 S₂ hv₂) h_step_hyp_29224
  have hA : SchemesCurvesNs566 π₁
      (SchemesCurvesNs346.idealDef_50 hinv S₂ (IsSchemesCurvesLePred2 A S₂)
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁)
        ((SchemesCurvesNs504.idealDef_108 S₁ hv₁).comap π₁)).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs504.schemesCurvesDef_376 S₁ hv₁ hinv (IsSchemesCurvesLePred2 A S₁)).schemesCurvesDef_28 :=
    h_step_hyp_28732 h_step_hyp_26666 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 hmono B hspec hshift S₁ S₂ hP₁ hP₂
      (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) h_eq_hyp_8014 h_step_hyp_59600 h_le_hyp_12964
      (SchemesCurvesNs504.idealDef_108 S₁ hv₁) h_step_hyp_36572 h_step_hyp_29944 h_mem_hyp_80 π₁ h_eq_hyp_4590 hdim h_step_hyp_9942 h_step_hyp_2484
  have hB : SchemesCurvesNs566 π₂
      (SchemesCurvesNs346.idealDef_50 hinv S₂ (IsSchemesCurvesLePred2 A S₂)
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂)
        ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂)).schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs504.schemesCurvesDef_376 S₂ hv₂ hinv (IsSchemesCurvesLePred2 A S₂)).schemesCurvesDef_28 :=
    h_step_hyp_28732 h_step_hyp_26666 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 hmono B hspec hshift S₂ S₂ hP₂ hP₂
      (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) h_eq_hyp_564 h_step_hyp_37746 h_le_hyp_6096
      (SchemesCurvesNs504.idealDef_108 S₂ hv₂) h_step_hyp_42598 h_step_hyp_29224 h_mem_hyp_2452 π₂ h_eq_hyp_3484 h_le_hyp_14974 h_step_hyp_52106 h_step_hyp_4220
  have hu : (SchemesCurvesNs346.idealDef_50 hinv S₂ (IsSchemesCurvesLePred2 A S₂)
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂)
        ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂)).schemesCurvesDef_138.toSchemesCurvesNs174
      = (SchemesCurvesNs346.idealDef_50 hinv S₂ (IsSchemesCurvesLePred2 A S₂)
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁)
        ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂)).schemesCurvesDef_138.toSchemesCurvesNs174 :=
    eq_of_heq (schemes_curves_prop_of_ideal_lem_342 hinv S₂ (IsSchemesCurvesLePred2 A S₂) h_step_hyp_34070
      ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂)
      ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂) HEq.rfl)
  have h_step_hyp_6328 : SchemesCurvesNs108 (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).schemesCurvesDef_52
      [(SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂] :=
    schemes_curves_prop_of_ideal_lem_178 h_step_hyp_34070.symm
      [(SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂]
      [(SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂] HEq.rfl h_step_hyp_4220
  have h_step_hyp_45336 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
      (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).schemesCurvesDef_52],
      SchemesCurvesNs646 (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).base
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).schemesCurvesDef_52
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).ideal
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁).mult
        ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂) := by
    intro inst
    have h_finite_hyp_128 : AlgebraicGeometry.LocallyOfFiniteType
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₂ hv₂) π₂).schemesCurvesDef_52 := by
      rw [h_step_hyp_34070]
      exact inst
    exact schemes_curves_prop_of_ideal_lem_4 h_step_hyp_34070.symm inst h_finite_hyp_128
      ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂)
      ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂) HEq.rfl (@h_step_hyp_52106 h_finite_hyp_128)
  have hmid : (SchemesCurvesNs346.idealDef_50 hinv S₂ (IsSchemesCurvesLePred2 A S₂)
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁)
        ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂)).schemesCurvesDef_138.toSchemesCurvesNs174.SchemesCurvesNs26
      (SchemesCurvesNs346.idealDef_50 hinv S₂ (IsSchemesCurvesLePred2 A S₂)
        (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁)
        ((SchemesCurvesNs504.idealDef_108 S₁ hv₁).comap π₁)).schemesCurvesDef_138.toSchemesCurvesNs174 :=
    schemes_curves_prop_lem_138 hinv P hmono A B hspec hshift h_step_hyp_26666
      core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174
      S₂ hP₂ (schemeDef_192 (SchemesCurvesNs504.schemesCurvesDef_618 S₁ hv₁) π₁) h_eq_hyp_4590 h_step_hyp_22468 hdim
      ((SchemesCurvesNs504.idealDef_108 S₂ hv₂).comap π₂)
      ((SchemesCurvesNs504.idealDef_108 S₁ hv₁).comap π₁)
      h_step_hyp_45336 h_step_hyp_6328 h_step_hyp_9942 h_step_hyp_2484
  have e₂ := SchemesCurvesNs566.absDef_28 h_eq_hyp_9068.schemes_curves_prop_of_scheme_lem_422 hB
  have e₁ := SchemesCurvesNs566.absDef_28 hvv'.schemes_curves_prop_of_scheme_lem_422 hA
  rw [hu] at e₂
  exact e₂.trans (hmid.trans e₁.symm)

theorem schemes_curves_prop_lem_342
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (hshift : SchemesCurvesNs544 P A)
    (h_step_hyp_26666 : _root_.SchemesCurvesNs936.SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (h_le_hyp_88 : SchemesCurvesNs384.IdealSchemeStruct6.{u})
    (h_step_hyp_14174 : SchemesCurvesNs384.IdealSchemeStruct52.{u})
    (h_step_hyp_28732 : SchemesCurvesNs76 hinv P A) (h_mem_hyp_1406 : IsSchemesCurvesPropPred48 hinv P A)
    (polynomial_rings_eq_of_mvpoly_poly_lem_1140 : SchemesCurvesNs356 hinv P A) (h_finrank_le_hyp_74 : IsSchemesCurvesPropPred24 hinv P A)
    (hff : IsSurjEqPred.{u} P) (htv : IsSchemesCurvesEqPred290.{u}) (htm : IsSchemesCurvesEqPred310.{u})
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) (hP : P T.dim)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    {Y : Scheme.{u}} (mvpolyPolyMvpolyDef_40 : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Flat h]
    (hq : h ≫ T.schemesCurvesDef_52 = mvpolyPolyMvpolyDef_40)
    (E' : List Y.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).boundary E')
    (hv' : ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E').CoreArithmeticModelNs)
    (hP' : P ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E').dim)
    (h_eq_hyp_8992 : (SchemesCurvesNs346.schemesCurvesDef_4 T).CoreArithmeticModelNs)
    (h_eq_hyp_7868 : (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E').CoreArithmeticModelNs)
    (hqc : AlgebraicGeometry.QuasiCompact
      (Limits.pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992).schemesCurvesDef_52))
    (h_step_hyp_22150 : schemeSchemeDef_8
        (Limits.pullback (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 ≫ h)
          (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)) ≤
      (T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).dim) :
    SchemesCurvesNs566 h
      (schemesCurvesDef_776 hinv A ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E')).toSchemesCurvesNs174
      (schemesCurvesDef_776 hinv A T).toSchemesCurvesNs174 := by
  have horder : SchemesCurvesNs236.{u} :=
    h_step_hyp_26666.val_fld_6468.schemes_curves_eq_lem_1250
  have h_step_hyp_8664 : ∀ x : ↥((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E').scheme,
      idealIdealDef_62 ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E').ideal x
        ≤ ((((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E').mult : ℕ) : ℕ∞) :=
    fun x => SchemesCurvesNs384.schemes_curves_le_of_scheme_lem_44 T h core_arithmetic_eq_lem_15176 h_step_hyp_30152 x
  by_cases h_step_hyp_26372 : IsIdealAbsIdealIffPred2 (T.ideal.comap h) T.mult = (∅ : Set ↥Y)
  · have h_eq_hyp_2596 :
        (schemesCurvesDef_776 hinv A ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E')).toSchemesCurvesNs174.length = 0 :=
      schemes_curves_eq_zero_lem_160 hinv P A _ hv' hP' h_step_hyp_8664 h_step_hyp_26372
    by_cases h_step_hyp_950 : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme)
    · exact schemes_curves_prop_of_scheme_lem_698 h _ _ h_eq_hyp_2596
        (schemes_curves_eq_zero_lem_160 hinv P A T core_arithmetic_eq_lem_15176 hP h_step_hyp_30152 h_step_hyp_950)
    · exact h_mem_hyp_1406 T ⟨hP, h_step_hyp_30152, Set.nonempty_iff_ne_empty.mpr h_step_hyp_950, core_arithmetic_eq_lem_15176⟩ h _ h_eq_hyp_2596 h_step_hyp_26372
  · have h_eq_hyp_9168 : (IsIdealAbsIdealIffPred2 (T.ideal.comap h) T.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr h_step_hyp_26372
    have h_eq_hyp_7640 : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro witt_subspace_eq_zero_lem_174
      exact h_step_hyp_26372 (schemes_curves_eq_of_scheme_lem_558 T core_arithmetic_eq_lem_15176 h witt_subspace_eq_zero_lem_174)
    have h_step_hyp_54174 : MatrixLinearNs104 P T := ⟨hP, h_step_hyp_30152, h_eq_hyp_7640, core_arithmetic_eq_lem_15176⟩
    have h_step_hyp_7620 : MatrixLinearNs104 P ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E') := ⟨hP', h_step_hyp_8664, h_eq_hyp_9168, hv'⟩
    obtain ⟨d₁, hd₁, he₁⟩ := schemes_curves_prop_lem_904 polynomial_rings_eq_of_mvpoly_poly_lem_1140 h_finrank_le_hyp_74 htv htm T h_step_hyp_54174
    obtain ⟨d₂, hd₂, he₂⟩ := schemes_curves_prop_lem_904 polynomial_rings_eq_of_mvpoly_poly_lem_1140 h_finrank_le_hyp_74 htv htm
      ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E') h_step_hyp_7620
    have h_step_hyp_28834 : SchemesCurvesNs346.schemesCurvesDef_4 ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E')
        = idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E' :=
      (schemes_curves_eq_lem_1468 ((T.schemeDef_36 Y mvpolyPolyMvpolyDef_40 h).idealDef_138 E')).trans rfl
    have h_step_hyp_26334 : MatrixLinearNs104 P (SchemesCurvesNs346.schemesCurvesDef_4 T) := h_step_hyp_54174.ideal_eq_lem_144 htv
    have h_step_hyp_12476 : MatrixLinearNs104 P (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') :=
      schemes_curves_prop_lem_1282 h_step_hyp_28834 (h_step_hyp_7620.ideal_eq_lem_144 htv)
    have h_step_hyp_5718 : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)
        (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992 hinv
          (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).schemesCurvesDef_28 d₁.schemesCurvesDef_28 := hd₁
    have h_step_hyp_61542 : SchemesCurvesNs138 (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868)
        (SchemesCurvesNs504.schemesCurvesDef_376 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 hinv
          (IsSchemesCurvesLePred2 A (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E'))).schemesCurvesDef_28 d₂.schemesCurvesDef_28 :=
      schemes_curves_prop_lem_204 hinv A h_step_hyp_28834 ((h_step_hyp_7620.ideal_eq_lem_144 htv).valid) h_eq_hyp_7868 d₂ d₂
        HEq.rfl hd₂
    have h_step_hyp_8740 : AlgebraicGeometry.Flat
        (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) :=
      (hff (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_26334).2
    have h_surj_hyp_44 : AlgebraicGeometry.Surjective
        (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) :=
      (hff (SchemesCurvesNs346.schemesCurvesDef_4 T) h_step_hyp_26334).1
    have h_step_hyp_164 : AlgebraicGeometry.Flat
        (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868) :=
      (hff (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_step_hyp_12476).2
    have h_surj_hyp : AlgebraicGeometry.Surjective
        (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868) :=
      (hff (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_step_hyp_12476).1
    have h_eq_hyp_9002 : ∀ i, i < (SchemesCurvesNs504.schemesCurvesDef_376 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 hinv
          (IsSchemesCurvesLePred2 A (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E'))).schemesCurvesDef_28.length →
        (SchemesCurvesNs504.schemesCurvesDef_376 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 hinv
          (IsSchemesCurvesLePred2 A (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E'))).schemesCurvesDef_28.center i ≠ ⊤ :=
      fun i hi => polynomial_rings_eq_of_mvpoly_poly_lem_1140.schemes_curves_ne_of_scheme_lem_2 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_step_hyp_12476 i hi
    have h_step_hyp_39482 : AlgebraicGeometry.Smooth
        (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992) :=
      SchemesCurvesNs504.schemes_curves_prop_lem_552 _ h_eq_hyp_8992
    have h_step_hyp_34968 : AlgebraicGeometry.Smooth
        (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868) :=
      SchemesCurvesNs504.schemes_curves_prop_lem_552 _ h_eq_hyp_7868
    have h_eq_hyp_2114 := @surj_prop_of_scheme_lem_2 T.scheme Y h ‹AlgebraicGeometry.Smooth h› _ _
      (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)
      (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868)
      h_step_hyp_39482 h_step_hyp_34968 h_surj_hyp_44
    have h_step_hyp_46494 : ∀ D ∈ (SchemesCurvesNs346.schemesCurvesDef_4 T).boundary, D ≠ ⊤ :=
      schemes_curves_ne_lem_42 (schemes_curves_eq_lem_1468 T).symm
        (fun D hD => schemes_curves_ne_of_ideal_scheme_lem_10 T.boundary D hD)
    have h_mem_hyp_2890 : ∀ D ∈ (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E').boundary, D ≠ ⊤ :=
      fun D hD => schemes_curves_ne_of_ideal_scheme_lem_10 E' D hD
    have h_step_hyp_20306 : IdealStruct26 (SchemesCurvesNs346.schemesCurvesDef_4 T).ideal (SchemesCurvesNs346.schemesCurvesDef_4 T).mult :=
      ⟨h_step_hyp_26334.schemes_curves_prop_of_ideal_scheme_lem_544, h_step_hyp_26334.val_fld_3588⟩
    have h_mem_hyp_4374 : IdealStruct26 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E').ideal
        (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E').mult :=
      ⟨h_step_hyp_12476.schemes_curves_prop_of_ideal_scheme_lem_544, h_step_hyp_12476.val_fld_3588⟩
    have h_step_hyp_59600 := schemes_curves_le_lem_394 h_step_hyp_26666 horder (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992 h_step_hyp_30152 h_step_hyp_20306
    have h_step_hyp_37746 := schemes_curves_le_lem_394 h_step_hyp_26666 horder (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868
      h_step_hyp_8664 h_mem_hyp_4374
    have h_step_hyp_34070 := @schemes_curves_prop_of_ideal_surj_lem_10 T Y mvpolyPolyMvpolyDef_40 h ‹AlgebraicGeometry.Smooth h› hq E' hE
      h_eq_hyp_8992 h_eq_hyp_7868 h_surj_hyp h_eq_hyp_2114.2.2
    rw [he₁, he₂]
    refine schemes_curves_prop_of_surj_scheme_lem_16 h
      (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992)
      (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868)
      h_step_hyp_8740 h_surj_hyp_44 h_step_hyp_164 h_surj_hyp
      (SchemesCurvesNs504.schemesCurvesDef_376 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992 hinv
        (IsSchemesCurvesLePred2 A (SchemesCurvesNs346.schemesCurvesDef_4 T))).schemesCurvesDef_28
      (SchemesCurvesNs504.schemesCurvesDef_376 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 hinv
        (IsSchemesCurvesLePred2 A (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E'))).schemesCurvesDef_28
      d₁.schemesCurvesDef_28 d₂.schemesCurvesDef_28 h_step_hyp_5718 h_step_hyp_61542 h_eq_hyp_9002 ?_
    intro v v' h_eq_hyp_9068 hvv'
    exact schemes_curves_prop_lem_78 hinv P hmono A B hspec hshift h_step_hyp_26666 core_arithmetic_prop_lem_2620 h_le_hyp_88 h_step_hyp_14174 h_step_hyp_28732 htv
      (SchemesCurvesNs346.schemesCurvesDef_4 T) (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_8992 h_eq_hyp_7868 hP hP'
      h_step_hyp_30152 h_step_hyp_8664 h_step_hyp_26334.val_fld_3588 h_step_hyp_12476.val_fld_3588 h_step_hyp_46494 h_mem_hyp_2890
      h_surj_hyp_44 h_surj_hyp h_step_hyp_59600 h_step_hyp_37746
      (Limits.pullback.snd (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 ≫ h)
        (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
      (Limits.pullback.fst (SchemesCurvesNs504.schemesCurvesDef_756 (idealSchemeDef_60 T mvpolyPolyMvpolyDef_40 h E') h_eq_hyp_7868 ≫ h)
        (SchemesCurvesNs504.schemesCurvesDef_756 (SchemesCurvesNs346.schemesCurvesDef_4 T) h_eq_hyp_8992))
      h_eq_hyp_2114.2.1 h_eq_hyp_2114.1 h_step_hyp_34070 hqc h_step_hyp_22150 v v' h_eq_hyp_9068 hvv'

end SchemesCurvesNs308

end SchemesCurvesNs936

end
