import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936CombinationAbsExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealAbs20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs634
import Reductions.SchemesCurves.SchemesCurvesNs936SuppAbsIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

section Transport

theorem ideal_eq_of_scheme_lem_126 (B : Scheme.{u}) (E : List B.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (𝟙 B)) E = E := by
  have h : ∀ D : B.IdealSheafData, D.comap (𝟙 B) = D := fun D => by simp
  induction E with
  | nil => rfl
  | cons D E ih => rw [List.map_cons, h D, ih]

theorem schemes_curves_eq_of_ideal_scheme_lem_710 {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (c : ℕ) :
    IsIdealAbsIdealIffPred2 (J.comap (eqToHom h)) c = (eqToHom h).base ⁻¹' IsIdealAbsIdealIffPred2 J c := by
  subst h
  simp

theorem schemes_curves_prop_of_ideal_scheme_lem_508 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F)
    (h : (SchemesCurvesNs932.mk k A p I m E).CoreArithmeticModelNs) :
    (SchemesCurvesNs932.mk k A q J n F).CoreArithmeticModelNs := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem schemes_curves_eq_of_ideal_scheme_lem_738 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs590 p I m E) (i : ℕ) (hi : i ≤ s.length) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.idealAbsDef_24 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_462]
      exact s.boundary_zero.symm
  | succ i ih =>
      intro hi
      have hlt : i < s.length := hi
      rw [SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_144, ih (Nat.le_of_lt hlt)]
      exact (s.prop_fld_34 i hlt).symm

end Transport

section h_step_hyp_36792

abbrev IsSchemesCurvesLePred30 (T : SchemesCurvesNs932.{u}) (A : SchemesCurvesNs54.{u}) :
    (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → S.ArtinGaloisNs56 :=
  fun S _ => A S

private theorem schemes_curves_prop_of_scheme_lem_216 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.IsNoetherian X) : AlgebraicGeometry.QuasiCompact f := by
  have := h
  infer_instance

private theorem schemes_curves_finite_of_scheme_lem_2 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

theorem schemes_curves_prop_lem_1230 (h_step_hyp_24558 : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := by
  have hlen : s.length ≤ s.schemesCurvesDef_138.length :=
    le_of_eq (SchemesCurvesDataNs.schemes_curves_eq_lem_2562 s).symm
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth (s.proj s.length ≫ T.schemesCurvesDef_52) := by
    have h := SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 hT s.schemesCurvesDef_138
      s.length hlen
    rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_432] at h
  have hnz : SchemesCurvesNs420 (s.ideal s.length) := by
    have h := SchemesCurvesNs590.schemes_curves_le_lem_90 ideal_scheme_eq_lem_54 hT
      s.schemesCurvesDef_138 s.length hlen
    rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_2166] at h
  have h_step_hyp_59650 : SchemesCurvesNs108 (s.proj s.length ≫ T.schemesCurvesDef_52) (s.boundary s.length) := by
    have h := SchemesCurvesNs590.schemes_curves_le_lem_456 ideal_scheme_eq_lem_54 hT s.schemesCurvesDef_138
      s.length hlen
    rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_432, SchemesCurvesDataNs.schemes_curves_eq_lem_314] at h
  have hno : AlgebraicGeometry.IsNoetherian (s.obj s.length) := by
    have h := SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hT s.schemesCurvesDef_138
      s.length hlen
    rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_3960] at h
  exact ⟨hT.charZero, schemes_curves_finite_of_scheme_lem_2 _ polynomial_rings_eq_of_mvpoly_poly_lem_560, hnz, hT.one_le_mult,
    schemes_curves_prop_of_scheme_lem_216 _ hno, polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_59650⟩

theorem schemes_curves_le_of_ideal_lem_108 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (idealDef_128 T s J μ).dim ≤ T.dim := by
  rw [schemes_curves_eq_of_ideal_lem_144]
  have hlen : s.length ≤ s.schemesCurvesDef_138.length :=
    le_of_eq (SchemesCurvesDataNs.schemes_curves_eq_lem_2562 s).symm
  have h := hG.val_fld_4510.prop_fld_70 T hT s.schemesCurvesDef_138 s.length hlen
  rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_3960] at h

theorem schemes_curves_prop_lem_768 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    SchemesCurvesNs874 (s.boundary s.length) (s.ideal s.length)
      (idealIdealDef_36 (s.boundary s.length) (s.ideal s.length)) (idealDef_228 T s) := by
  have h := hG.schemes_curves_prop_lem_1276 (idealDef_128 T s (s.ideal s.length) T.mult)
    (schemes_curves_prop_lem_1230 hG hT s)
  exact h

theorem schemes_curves_le_lem_298 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) :
    ∃ B : ℕ, ∀ x : ↥(s.obj s.length), idealIdealDef_62 (idealDef_228 T s) x ≤ (B : ℕ∞) := by
  have core_arithmetic_eq_lem_15176 := schemes_curves_prop_lem_1230 hG hT s
  have hnz : SchemesCurvesNs420 (s.ideal s.length) := core_arithmetic_eq_lem_15176.val_fld_2740
  have hsplit := schemes_curves_prop_lem_768 hG hT s
  have h_step_hyp_25994 : SchemesCurvesNs420 (idealDef_228 T s) :=
    hsplit.schemes_curves_prop_lem_614 hnz
  exact hG.val_fld_4510.prop_fld_1904 (idealDef_128 T s (s.ideal s.length) T.mult) core_arithmetic_eq_lem_15176
    (idealDef_228 T s) h_step_hyp_25994

theorem schemes_curves_le_lem_214 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (x : ↥(s.obj s.length)) :
    idealIdealDef_62 (idealDef_228 T s) x ≤ ((schemesCurvesDef_534 T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := schemes_curves_le_lem_298 hG hT s
  have h : schemesCurvesDef_534 T s = IsIdealAbsIdealExistsPred4 (idealDef_228 T s) := rfl
  rw [h]
  exact schemes_curves_le_of_ideal_lem_28 (idealDef_228 T s) hB x

abbrev schemesCurvesDef_660 (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) : SchemesCurvesNs932.{u} :=
  idealDef_128 T s (idealDef_228 T s) (schemesCurvesDef_534 T s)

theorem schemes_curves_prop_lem_886 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (hcont : IsSchemesCurvesPropPred76 T s) :
    (schemesCurvesDef_660 T s).CoreArithmeticModelNs := by
  have hbase : (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := schemes_curves_prop_lem_1230 hG hT s
  have hsplit : SchemesCurvesNs874 (s.boundary s.length) (s.ideal s.length)
      (idealIdealDef_36 (s.boundary s.length) (s.ideal s.length)) (idealDef_228 T s) :=
    schemes_curves_prop_lem_768 hG hT s
  have h_step_hyp_58812 : SchemesCurvesNs420 (s.ideal s.length) := hbase.val_fld_2740
  have hnz : SchemesCurvesNs420 (idealDef_228 T s) :=
    hsplit.schemes_curves_prop_lem_614 h_step_hyp_58812
  have h_step_hyp_6248 : 1 ≤ schemesCurvesDef_534 T s :=
    le_trans hT.one_le_mult ((schemes_curves_iff_lem_40 T s).1 hcont).1
  exact ⟨hbase.charZero, hbase.val_fld_6262, hnz, h_step_hyp_6248, hbase.quasiCompact, hbase.smooth,
    hbase.val_fld_1686⟩

end h_step_hyp_36792

section Round

theorem schemes_curves_prop_lem_1108 (hG : SchemesCurvesNs656.{u}) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
          (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
            (schemes_curves_le_of_ideal_lem_108 hG hT s _ _))).toSchemesCurvesNs430.SchemesCurvesNs808
      (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hμ : T.mult ≤ schemesCurvesDef_534 T s := ((schemes_curves_iff_lem_40 T s).1 hcont).1
  have hTop : (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := schemes_curves_prop_lem_1230 hG hT s
  have haux : (schemesCurvesDef_660 T s).CoreArithmeticModelNs := schemes_curves_prop_lem_886 hG hT s hcont
  have hsplit : SchemesCurvesNs874 (s.boundary s.length) (s.ideal s.length)
      (idealIdealDef_36 (s.boundary s.length) (s.ideal s.length)) (idealDef_228 T s) :=
    schemes_curves_prop_lem_768 hG hT s
  have h_le_hyp_68 : (schemesCurvesDef_660 T s).dim ≤ n :=
    le_trans (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s)) hdim
  have h_eq_hyp_9796 : (schemesCurvesDef_660 T s).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 (schemesCurvesDef_660 T s)).2 fun x =>
      schemes_curves_le_lem_214 hG hT s x
  have h_step_hyp_30152 := hspec.order_le (schemesCurvesDef_660 T s) haux h_le_hyp_68 h_eq_hyp_9796
  exact schemes_curves_prop_of_ideal_lem_166 hG hTop hsplit hμ
    (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))) h_step_hyp_30152

def schemesCurvesDef_840 (hG : SchemesCurvesNs656.{u}) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    SchemesCurvesDataNs (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  SchemesCurvesNs430.idealSchemeDef_92
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
          (schemes_curves_le_of_ideal_lem_108 hG hT s _ _))).toSchemesCurvesNs430
    (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult (s.boundary s.length)
    (schemes_curves_prop_lem_1108 hG hspec hT hdim s hcont)

@[simp]
theorem schemes_curves_eq_lem_1068 (hG : SchemesCurvesNs656.{u}) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    (schemesCurvesDef_840 hG hspec hT hdim s hcont).length =
      (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
        (schemes_curves_le_of_ideal_lem_108 hG hT s _ _)).length := by
  exact SchemesCurvesDataNs.schemes_curves_eq_lem_2732
    (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s _ _))

private theorem schemes_curves_nonempty_of_ideal_scheme_lem {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : AlgebraicGeometry.Smooth p) (e : Y ≅ X) (N : X.IdealSheafData) (c : ℕ)
    (coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 N c).Nonempty) :
    (IsIdealAbsIdealIffPred2 (N.comap e.hom) c).Nonempty := by
  have := hp
  have : AlgebraicGeometry.Smooth e.inv := inferInstance
  obtain ⟨x, hx⟩ := coeff_ne_zero_of_val_lem
  have hcomp : (N.comap e.hom).comap e.inv = N := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
    simp
  have hsub := schemes_curves_subset_of_ideal_lem_4 k p e.inv (N.comap e.hom) c
  rw [hcomp] at hsub
  exact ⟨_, hsub (Set.mem_image_of_mem _ hx)⟩

theorem schemes_curves_lt_lem_84 (hG : SchemesCurvesNs656.{u}) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    0 < (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s _ _)).length := by
  have haux : (schemesCurvesDef_660 T s).CoreArithmeticModelNs := schemes_curves_prop_lem_886 hG hT s hcont
  have h_le_hyp_68 : (schemesCurvesDef_660 T s).dim ≤ n :=
    le_trans (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s)) hdim
  have h_eq_hyp_9796 : (schemesCurvesDef_660 T s).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 (schemesCurvesDef_660 T s)).2 fun x =>
      schemes_curves_le_lem_214 hG hT s x
  have key : 0 < (A (schemesCurvesDef_660 T s)).length := by
    by_contra witt_subspace_eq_zero_lem_174
    have hlen : (A (schemesCurvesDef_660 T s)).length = 0 := by omega
    have hres := hspec.schemes_curves_prop_of_ideal_scheme_lem_80 (schemesCurvesDef_660 T s) haux h_le_hyp_68 h_eq_hyp_9796
    rw [SchemesCurvesNs590.schemes_curves_iff_lem_168] at hres
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_1822] at hres
    rw [hlen] at hres
    rw [SchemesCurvesNs590.matrix_linear_eq_zero_of_mvpoly_poly_lem_48] at hres
    have := haux.charZero
    have h_le_hyp_5208 : AlgebraicGeometry.Smooth ((A (schemesCurvesDef_660 T s)).schemesCurvesDef_454 0) :=
      SchemesCurvesNs590.schemes_curves_prop_lem_730 ideal_scheme_eq_lem_54 haux
        (A (schemesCurvesDef_660 T s)) 0 (Nat.zero_le _)
    have coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 ((schemesCurvesDef_660 T s).ideal.comap
        (A (schemesCurvesDef_660 T s)).isoZero.hom) (schemesCurvesDef_660 T s).mult).Nonempty :=
      schemes_curves_nonempty_of_ideal_scheme_lem ((A (schemesCurvesDef_660 T s)).schemesCurvesDef_454 0) h_le_hyp_5208
        (A (schemesCurvesDef_660 T s)).isoZero (schemesCurvesDef_660 T s).ideal
        (schemesCurvesDef_660 T s).mult (((schemes_curves_iff_lem_40 T s).1 hcont).2)
    exact absurd hres (Set.nonempty_iff_ne_empty.mp coeff_ne_zero_of_val_lem)
  exact key

theorem schemes_curves_eq_lem_642 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (hcont : IsSchemesCurvesPropPred76 T s) :
    schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) s =
      s.schemesCurvesDef_40 (schemesCurvesDef_840 hG hspec hT hdim s hcont) hinv := by
  have h := schemes_curves_prop_lem_126 hinv T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
    (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))
    (schemes_curves_prop_lem_1108 hG hspec hT hdim s hcont)
  exact h

private theorem ideal_eq_of_scheme_lem_96 {A B : Scheme.{u}} (hAB : A = B)
    (F : List B.IdealSheafData) (J : B.IdealSheafData) :
    IsIdealIdealExistsPred6 (List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB)) F)
        (J.comap (eqToHom hAB)) = (IsIdealIdealExistsPred6 F J).comap (eqToHom hAB) := by
  subst hAB
  simp only [eqToHom_refl]
  rw [ideal_eq_of_scheme_lem_126]
  simp

theorem schemes_curves_eq_lem_2362 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ T.schemesCurvesDef_52) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (ht : 0 < t.length)
    (h : (s.schemesCurvesDef_40 t hinv).obj (s.schemesCurvesDef_40 t hinv).length = t.obj t.length) :
    idealDef_228 T (s.schemesCurvesDef_40 t hinv) =
      (IsIdealIdealExistsPred6 (t.boundary t.length) (t.ideal t.length)).comap (eqToHom h) := by
  have key : ∀ D : SchemesCurvesNs634.{u} T.base,
      D = (s.schemesCurvesDef_40 t hinv).log_exp_le_of_norm_lem_12 (s.schemesCurvesDef_40 t hinv).length →
      ∀ hh : D.matrix_linear_exists_of_lin_indep_matrix_lem = t.obj t.length,
        IsIdealIdealExistsPred6 D.boundary D.ideal =
          (IsIdealIdealExistsPred6 (t.boundary t.length) (t.ideal t.length)).comap (eqToHom hh) := by
    intro D hD
    subst hD
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3490 s t hinv ht]
    intro hh
    simp only [SchemesCurvesNs634.schemes_curves_eq_of_scheme_lem_1084, SchemesCurvesNs634.schemes_curves_eq_of_scheme_lem_840]
    exact ideal_eq_of_scheme_lem_96 hh (t.boundary t.length) (t.ideal t.length)
  exact key ((s.schemesCurvesDef_40 t hinv).log_exp_le_of_norm_lem_12 (s.schemesCurvesDef_40 t hinv).length) rfl h

private def schemeDef_48 {k : Type u} [Field k] (D : SchemesCurvesNs634.{u} k) : ℕ :=
  IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 D.boundary D.ideal)

private theorem schemes_curves_eq_of_scheme_lem_796 {k : Type u} [Field k] (D : SchemesCurvesNs634.{u} k)
    {Y : Scheme.{u}} (hY : Y = D.matrix_linear_exists_of_lin_indep_matrix_lem) :
    schemeDef_48 (D.convex_measure_le_lem_14 (eqToIso hY)) = schemeDef_48 D := by
  subst hY
  rw [eqToIso_refl, SchemesCurvesNs634.schemes_curves_eq_lem_1726]

private theorem schemes_curves_prop_of_ideal_scheme_lem_120 {X : Scheme.{u}}
    {E F : List X.IdealSheafData} {I J M N : X.IdealSheafData} (hE : E = F) (hI : I = J)
    (h : SchemesCurvesNs874 F J M N) : SchemesCurvesNs874 E I M N := by
  subst hE
  subst hI
  exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_766 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs590 p I m E) (J : X.IdealSheafData) (c : ℕ) (i : ℕ) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.idealAbsDef_8 J c i
      = SchemesCurvesNs590.idealAbsDef_22 s J c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      exact congrArg
        (fun Z : (s.IsAbsEqPred4 i).IdealSheafData =>
          mvpolyPolyDef_18 (Z.comap (s.schemesCurvesDef_78 i)) (s.mvpoly_poly_tot_deg_ne_zero_lem_28 i) c) ih

private theorem schemes_curves_lt_lem_92 (hG : SchemesCurvesNs656.{u}) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    0 < (schemesCurvesDef_840 hG hspec hT hdim s hcont).length := by
  rw [schemes_curves_eq_lem_1068 hG hspec hT hdim s hcont]
  exact schemes_curves_lt_lem_84 hG hspec hT hdim s hcont

private theorem schemes_curves_eq_lem_466 (hG : SchemesCurvesNs656.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    (schemesCurvesDef_840 hG hspec hT hdim s hcont).boundary
        (schemesCurvesDef_840 hG hspec hT hdim s hcont).length
      = (A (schemesCurvesDef_660 T s)).boundary (A (schemesCurvesDef_660 T s)).length :=
  schemes_curves_eq_of_ideal_scheme_lem_738 (A (schemesCurvesDef_660 T s)) (A (schemesCurvesDef_660 T s)).length le_rfl

private theorem schemes_curves_eq_lem_508 (hG : SchemesCurvesNs656.{u}) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    (schemesCurvesDef_840 hG hspec hT hdim s hcont).ideal (schemesCurvesDef_840 hG hspec hT hdim s hcont).length
      = SchemesCurvesNs590.idealAbsDef_22 (A (schemesCurvesDef_660 T s))
          (idealDef_128 T s (s.ideal s.length) T.mult).ideal
          (idealDef_128 T s (s.ideal s.length) T.mult).mult
          (A (schemesCurvesDef_660 T s)).length :=
  schemes_curves_eq_of_ideal_scheme_lem_766
    (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s)))
    (s.ideal s.length) T.mult
    (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))).length

private theorem schemes_curves_prop_lem_626 (hG : SchemesCurvesNs656.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    IsIdealIdealExistsPred6
        ((schemesCurvesDef_840 hG hspec hT hdim s hcont).boundary
          (schemesCurvesDef_840 hG hspec hT hdim s hcont).length)
        ((schemesCurvesDef_840 hG hspec hT hdim s hcont).ideal
          (schemesCurvesDef_840 hG hspec hT hdim s hcont).length)
      = (A (schemesCurvesDef_660 T s)).ideal (A (schemesCurvesDef_660 T s)).length := by
  have h_eq_hyp_9392 : T.mult ≤ schemesCurvesDef_534 T s := ((schemes_curves_iff_lem_40 T s).1 hcont).1
  have hTop : (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := schemes_curves_prop_lem_1230 hG hT s
  have haux : (schemesCurvesDef_660 T s).CoreArithmeticModelNs := schemes_curves_prop_lem_886 hG hT s hcont
  have hsplit : SchemesCurvesNs874 (s.boundary s.length) (s.ideal s.length)
      (idealIdealDef_36 (s.boundary s.length) (s.ideal s.length)) (idealDef_228 T s) :=
    schemes_curves_prop_lem_768 hG hT s
  have h_le_hyp_68 : (schemesCurvesDef_660 T s).dim ≤ n :=
    le_trans (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s)) hdim
  have h_eq_hyp_9796 : (schemesCurvesDef_660 T s).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 (schemesCurvesDef_660 T s)).2 fun x =>
      schemes_curves_le_lem_214 hG hT s x
  have h_supp_mem_hyp_20 := hspec.order_le (schemesCurvesDef_660 T s) haux h_le_hyp_68 h_eq_hyp_9796
  have mvpoly_poly_submodule_exists_lem_6 := (schemes_curves_lt_of_ideal_lem_16 hG hTop hsplit h_eq_hyp_9392 (A (schemesCurvesDef_660 T s)) h_supp_mem_hyp_20
      (A (schemesCurvesDef_660 T s)).length le_rfl).1
  have hvalid := schemes_curves_prop_lem_1230 hG hTop (schemesCurvesDef_840 hG hspec hT hdim s hcont)
  exact hG.schemes_curves_eq_of_ideal_scheme_lem_978 _ hvalid _ _
    (schemes_curves_prop_of_ideal_scheme_lem_120 (schemes_curves_eq_lem_466 hG hspec hT hdim s hcont)
      (schemes_curves_eq_lem_508 hG hspec hT hdim s hcont) mvpoly_poly_submodule_exists_lem_6)

private theorem schemes_curves_lt_lem_134 (hG : SchemesCurvesNs656.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) :
    IsIdealAbsIdealExistsPred4 ((A (schemesCurvesDef_660 T s)).ideal (A (schemesCurvesDef_660 T s)).length)
      < schemesCurvesDef_534 T s := by
  have h_eq_hyp_9392 : T.mult ≤ schemesCurvesDef_534 T s := ((schemes_curves_iff_lem_40 T s).1 hcont).1
  have h_le_hyp_8766 : 1 ≤ schemesCurvesDef_534 T s := le_trans hT.one_le_mult h_eq_hyp_9392
  have haux : (schemesCurvesDef_660 T s).CoreArithmeticModelNs := schemes_curves_prop_lem_886 hG hT s hcont
  have h_le_hyp_68 : (schemesCurvesDef_660 T s).dim ≤ n :=
    le_trans (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s)) hdim
  have h_eq_hyp_9796 : (schemesCurvesDef_660 T s).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 (schemesCurvesDef_660 T s)).2 fun x =>
      schemes_curves_le_lem_214 hG hT s x
  have hres := hspec.schemes_curves_prop_of_ideal_scheme_lem_80 (schemesCurvesDef_660 T s) haux h_le_hyp_68 h_eq_hyp_9796
  rw [SchemesCurvesNs590.schemes_curves_iff_lem_168, SchemesCurvesNs590.schemes_curves_eq_lem_1822] at hres
  exact schemes_curves_lt_of_ideal_scheme_lem_10 (A (schemesCurvesDef_660 T s))
    (hspec.order_le (schemesCurvesDef_660 T s) haux h_le_hyp_68 h_eq_hyp_9796) hres h_le_hyp_8766

theorem schemes_curves_lt_lem_6 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary) (hcont : IsSchemesCurvesPropPred76 T s) :
    schemesCurvesDef_534 T (schemesCurvesDef_774 hinv T (IsSchemesCurvesLePred30 T A) s) < schemesCurvesDef_534 T s := by
  have ht : 0 < (schemesCurvesDef_840 hG hspec hT hdim s hcont).length :=
    schemes_curves_lt_lem_92 hG hspec hT hdim s hcont
  have hconv : schemesCurvesDef_534 T (s.schemesCurvesDef_40 (schemesCurvesDef_840 hG hspec hT hdim s hcont) hinv)
      = IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6
          ((schemesCurvesDef_840 hG hspec hT hdim s hcont).boundary
            (schemesCurvesDef_840 hG hspec hT hdim s hcont).length)
          ((schemesCurvesDef_840 hG hspec hT hdim s hcont).ideal
            (schemesCurvesDef_840 hG hspec hT hdim s hcont).length)) := by
    show schemeDef_48 ((s.schemesCurvesDef_40 (schemesCurvesDef_840 hG hspec hT hdim s hcont) hinv).log_exp_le_of_norm_lem_12
      (s.schemesCurvesDef_40 (schemesCurvesDef_840 hG hspec hT hdim s hcont) hinv).length) = _
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3490 s (schemesCurvesDef_840 hG hspec hT hdim s hcont) hinv ht]
    exact schemes_curves_eq_of_scheme_lem_796 _ _
  rw [schemes_curves_eq_lem_642 hG hinv hspec hT hdim s hcont, hconv,
    schemes_curves_prop_lem_626 hG hspec hT hdim s hcont]
  exact schemes_curves_lt_lem_134 hG hspec hT hdim s hcont

end Round

section h_step_hyp_49180

private theorem schemes_curves_eq_lem_3708 (T : SchemesCurvesNs932.{u}) :
    schemesCurvesDef_534 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) =
      IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) := by
  rfl

private theorem schemes_curves_le_lem_406 (hG : SchemesCurvesNs656.{u})
    (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (N : ℕ)
    (core_arithmetic_eq_lem_7230 : ∀ f : ℕ, f ≤ N → IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f)) (f : ℕ) :
    f ≤ N →
      schemesCurvesDef_534 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f) + f ≤
        IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) := by
  induction f with
  | zero =>
      intro _
      have h0 : schemesCurvesDef_534 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) 0) =
          IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) := by
        rw [schemes_curves_eq_lem_1038 hinv T (IsSchemesCurvesLePred30 T A)]
        exact schemes_curves_eq_lem_3708 T
      omega
  | succ f ih =>
      intro hf
      have hf' : f ≤ N := by omega
      have hc := core_arithmetic_eq_lem_7230 f hf'
      have core_arithmetic_exists_lem_630 := schemes_curves_eq_lem_2330 hinv T (IsSchemesCurvesLePred30 T A) f hc
      have hlt := schemes_curves_lt_lem_6 hG hinv hspec hT hdim
        (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f) hc
      have h_eq_hyp_6674 := ih hf'
      rw [core_arithmetic_exists_lem_630]
      omega

theorem schemes_curves_prop_lem_1172 (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (rc : (S : SchemesCurvesNs932.{u}) → S.dim ≤ T.dim → S.ArtinGaloisNs56) {f g : ℕ} (hgf : g ≤ f)
    (h : IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T rc f)) :
    IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T rc g) := by
  by_contra hn
  have he := schemes_curves_le_lem_196 hinv T rc g hn f hgf
  rw [he] at h
  exact hn h

theorem schemes_curves_le_lem_276 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (f : ℕ)
    (hcont : IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f)) :
    schemesCurvesDef_534 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f) + f ≤
      IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) :=
  schemes_curves_le_lem_406 hG hinv hspec hT hdim f
    (fun _g hg => schemes_curves_prop_lem_1172 hinv T (IsSchemesCurvesLePred30 T A) hg hcont) f le_rfl

theorem schemes_curves_not_lem_10 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) :
    ¬ IsSchemesCurvesPropPred76 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) := by
  intro hcont
  rw [schemes_curves_eq_lem_1006 hinv T (IsSchemesCurvesLePred30 T A)] at hcont
  have core_arithmetic_eq_lem_7230 : ∀ f : ℕ, f ≤ IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1 →
      IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f) := by
    intro f hf
    by_contra hnc
    have he := schemes_curves_le_lem_196 hinv T (IsSchemesCurvesLePred30 T A) f hnc
      (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1) hf
    rw [he] at hcont
    exact hnc hcont
  have hfin := schemes_curves_le_lem_406 hG hinv hspec hT hdim
    (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1) core_arithmetic_eq_lem_7230
    (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1) le_rfl
  omega

theorem schemes_curves_eq_lem_2560 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (g : ℕ)
    (hg : IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1 ≤ g) :
    IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) g = schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A) := by
  have hnc : ¬ IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A)
      (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1)) := by
    rw [← schemes_curves_eq_lem_1006 hinv T (IsSchemesCurvesLePred30 T A)]
    exact schemes_curves_not_lem_10 hG hinv hspec hT hdim
  rw [schemes_curves_eq_lem_1006 hinv T (IsSchemesCurvesLePred30 T A)]
  exact schemes_curves_le_lem_196 hinv T (IsSchemesCurvesLePred30 T A)
    (IsIdealAbsIdealExistsPred4 (IsIdealIdealExistsPred6 T.boundary T.ideal) + 1) hnc g hg

private theorem schemes_curves_prop_of_ideal_supp_lem_50 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (t : SchemesCurvesDataNs p I m E) (μ i : ℕ)
    (coeff_ne_zero_of_val_lem : (↑(t.center i).support : Set ↥(t.obj i)).Nonempty)
    (h_eq_hyp_6184 : SchemesCurvesNs542 (t.obj i) (t.proj i ≫ p) (t.ideal i) μ
      (t.schemesCurvesDef_138.IsSuppIffPred i) (t.center i)) :
    SuppStruct12 μ (t.log_exp_le_of_norm_lem_12 i) := by
  refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3286]
  exact h_eq_hyp_6184

private theorem schemes_curves_prop_lem_1236 (hG : SchemesCurvesNs656.{u}) {n : ℕ} {A B : SchemesCurvesNs54.{u}}
    (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    (hdim : T.dim ≤ n) (s : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hcont : IsSchemesCurvesPropPred76 T s) (i : ℕ)
    (hi : i < (schemesCurvesDef_840 hG hspec hT hdim s hcont).length) :
    SuppStruct12 T.mult ((schemesCurvesDef_840 hG hspec hT hdim s hcont).log_exp_le_of_norm_lem_12 i) := by
  have haux : (schemesCurvesDef_660 T s).CoreArithmeticModelNs := schemes_curves_prop_lem_886 hG hT s hcont
  have h_le_hyp_68 : (schemesCurvesDef_660 T s).dim ≤ n :=
    le_trans (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s)) hdim
  have h_eq_hyp_9796 : (schemesCurvesDef_660 T s).IsSchemesCurvesIffPred20 :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 (schemesCurvesDef_660 T s)).2 fun x =>
      schemes_curves_le_lem_214 hG hT s x
  have h_eq_hyp_9392 : T.mult ≤ schemesCurvesDef_534 T s := ((schemes_curves_iff_lem_40 T s).1 hcont).1
  have hTop : (idealDef_128 T s (s.ideal s.length) T.mult).CoreArithmeticModelNs := schemes_curves_prop_lem_1230 hG hT s
  have hsplit := schemes_curves_prop_lem_768 hG hT s
  have h_step_hyp_30152 := hspec.order_le (schemesCurvesDef_660 T s) haux h_le_hyp_68 h_eq_hyp_9796
  have h_eq_hyp_7316 := hspec.cert (schemesCurvesDef_660 T s) haux h_le_hyp_68 h_eq_hyp_9796
  have coeff_ne_zero_of_val_lem := hspec.center_nonempty (schemesCurvesDef_660 T s) haux h_le_hyp_68 h_eq_hyp_9796
  rw [schemes_curves_eq_lem_1068 hG hspec hT hdim s hcont] at hi
  have hprinc := schemes_curves_prop_of_ideal_lem_42 hG hTop hsplit h_eq_hyp_9392
    (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
      (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))) h_step_hyp_30152 h_eq_hyp_7316 i hi
  have hidl : (schemesCurvesDef_840 hG hspec hT hdim s hcont).ideal i =
      SchemesCurvesNs590.idealAbsDef_22
        (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
          (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s)))
        (s.ideal s.length) T.mult i :=
    schemes_curves_eq_of_ideal_scheme_lem_766
      (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
        (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s)))
      (s.ideal s.length) T.mult i
  have h_step_hyp_27034 : (schemesCurvesDef_840 hG hspec hT hdim s hcont).proj i =
      (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
        (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))).schemesCurvesDef_52 i :=
    SchemesCurvesNs430.abs_eq_lem_490
      (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
        (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))).toSchemesCurvesNs174 i
  have supp_coeff_le_of_mvpoly_poly_lem_80 : (schemesCurvesDef_840 hG hspec hT hdim s hcont).schemesCurvesDef_138.boundary i =
      (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
        (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))).boundary i := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_314]
    exact schemes_curves_eq_of_ideal_scheme_lem_738
      (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
        (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))) i (le_of_lt hi)
  have hloc : (schemesCurvesDef_840 hG hspec hT hdim s hcont).schemesCurvesDef_138.IsSuppIffPred i =
      (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
        (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))).IsSuppIffPred i := by
    apply Set.ext
    intro x
    rw [SchemesCurvesNs590.supp_iff_lem_58
      (schemesCurvesDef_840 hG hspec hT hdim s hcont).schemesCurvesDef_138 i x]
    constructor
    · intro hx
      rw [supp_coeff_le_of_mvpoly_poly_lem_80] at hx
      exact (SchemesCurvesNs590.supp_iff_lem_58
        (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
          (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))) i x).2 hx
    · intro hx
      have hx' := (SchemesCurvesNs590.supp_iff_lem_58
        (idealDef_20 T (IsSchemesCurvesLePred30 T A) s (idealDef_228 T s) (schemesCurvesDef_534 T s)
          (schemes_curves_le_of_ideal_lem_108 hG hT s (idealDef_228 T s) (schemesCurvesDef_534 T s))) i x).1 hx
      rw [← supp_coeff_le_of_mvpoly_poly_lem_80] at hx'
      exact hx'
  refine schemes_curves_prop_of_ideal_supp_lem_50 (schemesCurvesDef_840 hG hspec hT hdim s hcont) T.mult i (coeff_ne_zero_of_val_lem i hi) ?_
  rw [h_step_hyp_27034, hidl, hloc]
  exact hprinc

private theorem schemes_curves_lt_lem_102 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (f : ℕ) :
    ∀ i < (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f).length,
      SuppStruct12 T.mult ((IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f).log_exp_le_of_norm_lem_12 i) := by
  induction f with
  | zero =>
      intro i hi
      rw [schemes_curves_eq_lem_1038 hinv T (IsSchemesCurvesLePred30 T A)] at hi
      rw [schemes_curves_eq_zero_of_ideal_scheme_lem_2] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
      by_cases hc : IsSchemesCurvesPropPred76 T (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f)
      · have he : IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) (f + 1) =
            (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f).schemesCurvesDef_40
              (schemesCurvesDef_840 hG hspec hT hdim (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f) hc) hinv := by
          rw [schemes_curves_eq_lem_2330 hinv T (IsSchemesCurvesLePred30 T A) f hc,
            schemes_curves_eq_lem_642 hG hinv hspec hT hdim (IsAbsLePred172 hinv T (IsSchemesCurvesLePred30 T A) f) hc]
        rw [he]
        intro i hi
        exact SchemesCurvesDataNs.schemes_curves_prop_lem_182 _ _ hinv
          (fun D => SuppStruct12 T.mult D)
          (schemes_curves_eq_lem_2616 hG.supp_mem_lem_6 T.mult) ih
          (fun j hj => schemes_curves_prop_lem_1236 hG hspec hT hdim _ hc j hj) i hi
      · rw [schemes_curves_eq_lem_346 hinv T (IsSchemesCurvesLePred30 T A) f hc]
        exact ih

theorem schemes_curves_prop_lem_1318 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).length) :
    SuppStruct12 T.mult ((schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).log_exp_le_of_norm_lem_12 i) := by
  rw [schemes_curves_eq_lem_1006 hinv T (IsSchemesCurvesLePred30 T A)] at hi ⊢
  exact schemes_curves_lt_lem_102 hG hinv hspec hT hdim _ i hi

theorem schemes_curves_lt_lem_94 (hG : SchemesCurvesNs656.{u}) (hinv : IdealSchemeStruct56.{u}) {n : ℕ}
    {A B : SchemesCurvesNs54.{u}} (hspec : SchemesCurvesNs436 (fun d => d ≤ n) A B)
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (hdim : T.dim ≤ n)
    (x : ↥((schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).obj (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).length)) :
    idealIdealDef_62 (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))) x < ((T.mult : ℕ) : ℕ∞) := by
  have hB : ∀ y : ↥((schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).obj (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).length),
      idealIdealDef_62 (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))) y ≤
        ((schemesCurvesDef_534 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) : ℕ) : ℕ∞) :=
    fun y => schemes_curves_le_lem_214 hG hT (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) y
  have : Nonempty
      ↥((schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).obj (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)).length) := ⟨x⟩
  have coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)))
      (IsIdealAbsIdealExistsPred4 (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))))).Nonempty :=
    schemes_curves_nonempty_of_ideal_lem (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))) hB
  have hnc : ¬ IsSchemesCurvesPropPred76 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) :=
    schemes_curves_not_lem_10 hG hinv hspec hT hdim
  rw [schemes_curves_iff_lem_40] at hnc
  have hmax : schemesCurvesDef_534 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A)) =
      IsIdealAbsIdealExistsPred4 (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))) := rfl
  have hlt : IsIdealAbsIdealExistsPred4 (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))) < T.mult := by
    by_contra hle
    push Not at hle
    exact hnc ⟨by rw [hmax]; exact hle, by rw [hmax]; exact coeff_ne_zero_of_val_lem⟩
  exact schemes_curves_lt_of_ideal_lem_14 (idealDef_228 T (schemesCurvesDef_298 hinv T (IsSchemesCurvesLePred30 T A))) hB hlt x

end h_step_hyp_49180

end SchemesCurvesNs936

end
