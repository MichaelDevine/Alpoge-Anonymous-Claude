import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936.SchemesCurvesNs368

abbrev idealSchemeDef_52 := ∀ X : Scheme.{u}, Closeds ↥X → X.IdealSheafData

structure IdealClosedStruct (W : Scheme.{u}) where
  S1 : Set ↥W
  CoreArithmeticNs2740 : Set ↥W
  val_fld_174 : ↥W
  IsCoreArithmeticExistsPred278 : ↥W
  pt : ↥W
  closed_fld_2 : IsClosed S1
  closed_fld_16 : IsClosed CoreArithmeticNs2740
  irred_fld_4 : IsIrreducible S1
  irred_fld_2 : IsIrreducible CoreArithmeticNs2740
  val_fld_3302 : IsGenericPoint val_fld_174 S1
  val_fld_494 : IsGenericPoint IsCoreArithmeticExistsPred278 CoreArithmeticNs2740
  val_fld_2160 : pt ∈ S1
  val_fld_1366 : pt ∈ CoreArithmeticNs2740

def IsIdealSchemeIdealIffPred2 {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) : Prop :=
  ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι

theorem schemes_curves_mem_of_ideal_scheme_lem_52 {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) :
    IsIdealSchemeIdealIffPred2 I J x ↔ ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := Iff.rfl

theorem schemes_curves_prop_of_ideal_scheme_lem_270 {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W}
    (h : IsIdealSchemeIdealIffPred2 I J x) : IsIdealSchemeIdealIffPred2 J I x := by
  obtain ⟨U, hU, h_zmod_eq_hyp_14⟩ := h
  exact ⟨U, hU, h_zmod_eq_hyp_14.symm⟩

structure IdealSchemeStruct22 (V : idealSchemeDef_52.{u}) : Prop where
  ideal_scheme_fld_10 : ∀ (W : Scheme.{u}) (U : W.Opens) (I J : W.IdealSheafData)
      (y : ↥(U.toScheme)), IsIdealSchemeIdealIffPred2 I J (U.ι.base y) →
      IsIdealSchemeIdealIffPred2 (I.comap U.ι) (J.comap U.ι) y
  ideal_scheme_fld_8 : ∀ (W : Scheme.{u}) (I J K : W.IdealSheafData) (x : ↥W),
      IsIdealSchemeIdealIffPred2 I J x → IsIdealSchemeIdealIffPred2 J K x → IsIdealSchemeIdealIffPred2 I K x
  schemes_curves_eq_of_ideal_lem_502 : ∀ (W X : Scheme.{u}) (f : X ⟶ W) (I J : W.IdealSheafData),
      (I * J).comap f = I.comap f * J.comap f
  base_comp : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X),
      (f ≫ g).base x = g.base (f.base x)
  isClosed_support : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      IsClosed (I.support : Set ↥W)
  ideal_scheme_fld : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Topology.IsClosedEmbedding ⇑I.subschemeι.base
  scheme_fld_26 : ∀ (W : Scheme.{u}) (U : W.Opens), Topology.IsEmbedding ⇑U.ι.base
  scheme_fld_12 : ∀ (W : Scheme.{u}) (U : W.Opens), IsOpen (U : Set ↥W)
  schemes_curves_eq_of_ideal_scheme_lem_772 : ∀ (W : Scheme.{u}) (U : W.Opens) (I : W.IdealSheafData)
      (y : ↥(U.toScheme)), idealIdealDef_62 (I.comap U.ι) y = idealIdealDef_62 I (U.ι.base y)
  ideal_scheme_fld_6 : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
      IsIdealSchemeIdealIffPred2 I J x → idealIdealDef_62 I x = idealIdealDef_62 J x
  scheme_fld_18 : ∀ (k : Type u) [Field k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (D : (U.toScheme).IdealSheafData),
      IsIdealSchemePropPred2 (U.ι ≫ p) D →
      ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
        IsGenericPoint y (T : Set ↥(D.subscheme)) →
        (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
        idealIdealDef_62 (V D.subscheme T) y = 1
  range_ι : ∀ (W : Scheme.{u}) (U : W.Opens), Set.range ⇑U.ι.base = (U : Set ↥W)
  range_subschemeι : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Set.range ⇑I.subschemeι.base = (I.support : Set ↥W)
  support_mul : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData),
      ((I * J).support : Set ↥W) = (I.support : Set ↥W) ∪ (J.support : Set ↥W)
  ideal_scheme_fld_2 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      SchemesCurvesNs420 I →
      ∀ T ∈ irreducibleComponents ↥W, ¬ T ⊆ (I.support : Set ↥W)
  scheme_fld_30 : ∀ (W : Scheme.{u}) (T : Closeds ↥W),
      ((V W T).support : Set ↥W) = (T : Set ↥W)
  top_mul : ∀ (W : Scheme.{u}) (I : W.IdealSheafData), (⊤ : W.IdealSheafData) * I = I
  ideal_scheme_fld_4 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (U : W.Opens)
      (D : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (T' : Closeds ↥(D.subscheme))
      (y : ↥(D.subscheme)),
      (T' : Set ↥(D.subscheme)) = (D.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
      (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (D.support : Set ↥(U.toScheme)) →
      IsIdealSchemeIdealIffPred2 I (V W T) ((D.subschemeι ≫ U.ι).base y) →
      IsIdealSchemeIdealIffPred2 ((I.comap U.ι).comap D.subschemeι) (V D.subscheme T') y
  scheme_fld_28 : ∀ (W : Scheme.{u}) (T : Closeds ↥W) (U : W.Opens)
      (T' : Closeds ↥(U.toScheme)),
      (T' : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      (V W T).comap U.ι = V U.toScheme T'

theorem supp_iff_of_ideal_scheme_lem_12 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W} (h : IsIdealSchemeIdealIffPred2 I J x) :
    x ∈ (I.support : Set ↥W) ↔ x ∈ (J.support : Set ↥W) := by
  have h1 := hV.ideal_scheme_fld_6 W I J x h
  constructor
  · intro hx
    have hx' : (1 : ℕ∞) ≤ idealIdealDef_62 I x := (supp_iff_of_ideal_lem_12 I x).2 hx
    refine (supp_iff_of_ideal_lem_12 J x).1 ?_
    rw [← h1]
    exact hx'
  · intro hx
    have hx' : (1 : ℕ∞) ≤ idealIdealDef_62 J x := (supp_iff_of_ideal_lem_12 J x).2 hx
    refine (supp_iff_of_ideal_lem_12 I x).1 ?_
    rw [h1]
    exact hx'

def AbelianHeightsNs284 (V : idealSchemeDef_52.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (_p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ C : IdealClosedStruct W, m = 1 → C.S1 ⊆ (Z.support : Set ↥W) →
    C.IsCoreArithmeticExistsPred278 ∉ (Z.support : Set ↥W) → C.val_fld_174 ∉ Mem → C.IsCoreArithmeticExistsPred278 ∉ Mem →
    IsIdealSchemeIdealIffPred2 I (V W ⟨C.S1, C.closed_fld_2⟩) C.val_fld_174 → idealIdealDef_62 I C.val_fld_174 = 1 →
    C.IsCoreArithmeticExistsPred278 ∈ (I.support : Set ↥W) → False

def IsIdealSchemePropPred (V : idealSchemeDef_52.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  AbelianHeightsNs284 V W p N μ Mem Z

theorem schemes_curves_iff_of_ideal_scheme_lem_24 (V : idealSchemeDef_52.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) :
    IsIdealSchemePropPred V W p N μ Mem Z ↔ AbelianHeightsNs284 V W p N μ Mem Z := Iff.rfl

theorem schemes_curves_prop_of_ideal_scheme_lem_286 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) :
    Topology.IsInducing ⇑(D.subschemeι ≫ U.ι).base := by
  have h1 : Topology.IsInducing ⇑D.subschemeι.base :=
    (hV.ideal_scheme_fld U.toScheme D).toIsEmbedding.toIsInducing
  have h2 : Topology.IsInducing ⇑U.ι.base := (hV.scheme_fld_26 W U).toIsInducing
  have h_eq_hyp_9734 : ⇑(D.subschemeι ≫ U.ι).base = ⇑U.ι.base ∘ ⇑D.subschemeι.base := by
    funext y
    exact hV.base_comp _ _ _ D.subschemeι U.ι y
  rw [h_eq_hyp_9734]
  exact h2.comp h1

theorem schemes_curves_prop_of_ideal_scheme_lem_268 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (ξ : ↥W) (hξ : IsGenericPoint ξ T) (y : ↥(D.subscheme))
    (hy : (D.subschemeι ≫ U.ι).base y = ξ) :
    IsGenericPoint y ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  schemes_curves_prop_lem_302 (schemes_curves_prop_of_ideal_scheme_lem_286 hV W U D) hξ hy

theorem closed_prop_of_ideal_lem_4 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : IsClosed T) :
    IsClosed ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  hT.preimage (schemes_curves_prop_of_ideal_scheme_lem_286 hV W U D).continuous

theorem schemes_curves_eq_of_ideal_supp_lem_26 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : U.ι.base ⁻¹' T ⊆ (D.support : Set ↥(U.toScheme)))
    (x : ↥W) (hxU : x ∈ (U : Set ↥W)) (h_step_hyp_16180 : x ∈ T) :
    ∃ y : ↥(D.subscheme), (D.subschemeι ≫ U.ι).base y = x := by
  have hx : x ∈ Set.range ⇑U.ι.base := by
    rw [hV.range_ι W U]
    exact hxU
  obtain ⟨y₀, hy₀⟩ := hx
  have h_mem_hyp_3898 : y₀ ∈ (D.support : Set ↥(U.toScheme)) := by
    refine hT ?_
    have h' : U.ι.base y₀ ∈ T := by
      rw [hy₀]
      exact h_step_hyp_16180
    exact h'
  have h_mem_hyp_1230 : y₀ ∈ Set.range ⇑D.subschemeι.base := by
    rw [hV.range_subschemeι U.toScheme D]
    exact h_mem_hyp_3898
  obtain ⟨y, hy⟩ := h_mem_hyp_1230
  refine ⟨y, ?_⟩
  rw [hV.base_comp _ _ _ D.subschemeι U.ι y, hy, hy₀]

theorem schemes_curves_prop_of_ideal_supp_lem_26 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (W : Scheme.{u}) (N Z : W.IdealSheafData) (C : IdealClosedStruct W) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (h_mem_hyp_3134 : C.pt ∈ (U : Set ↥W)) (h_mem_hyp_200 : C.pt ∈ (Z.support : Set ↥W))
    (h_step_hyp_13196 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (h_abs_hyp_8 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hopen : IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (h_step_hyp_40822 : C.IsCoreArithmeticExistsPred278 ∉ (Z.support : Set ↥W))
    (h_mem_hyp_2122 : C.IsCoreArithmeticExistsPred278 ∈ (N.support : Set ↥W)) : False := by
  have h_step_hyp_16762 : IsOpen ((U : Set ↥W)) := hV.scheme_fld_12 W U
  have h_mem_hyp_4240 : C.IsCoreArithmeticExistsPred278 ∈ (U : Set ↥W) :=
    (C.val_fld_494.mem_open_set_iff h_step_hyp_16762).mpr ⟨C.pt, C.val_fld_1366, h_mem_hyp_3134⟩
  have h_subset_hyp_34 : ⇑U.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← supp_eq_of_ideal_scheme_lem_34]
    exact h_step_hyp_13196
  have h_step_hyp_54662 : ⇑U.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← supp_eq_of_ideal_scheme_lem_34]
    exact h_abs_hyp_8
  obtain ⟨sumDef_200, hy0⟩ := schemes_curves_eq_of_ideal_supp_lem_26 hV W U H (Z.support : Set ↥W) h_subset_hyp_34 C.pt h_mem_hyp_3134 h_mem_hyp_200
  obtain ⟨y2, hy2⟩ := schemes_curves_eq_of_ideal_supp_lem_26 hV W U H (N.support : Set ↥W) h_step_hyp_54662 C.IsCoreArithmeticExistsPred278 h_mem_hyp_4240 h_mem_hyp_2122
  have h_step_hyp_16422 : IsGenericPoint y2 ((H.subschemeι ≫ U.ι).base ⁻¹' C.CoreArithmeticNs2740) :=
    schemes_curves_prop_of_ideal_scheme_lem_268 hV W U H C.CoreArithmeticNs2740 C.IsCoreArithmeticExistsPred278 C.val_fld_494 y2 hy2
  have h_mem_hyp_788 : IsClosed (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) :=
    (hV.isClosed_support U.toScheme (Z.comap U.ι)).preimage
      (hV.ideal_scheme_fld U.toScheme H).continuous
  have hA : IsClopen (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) := ⟨h_mem_hyp_788, hopen⟩
  have hirr : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.CoreArithmeticNs2740) := by
    rw [← h_step_hyp_16422.def]
    exact isIrreducible_singleton.closure
  have h_mem_hyp_150 : sumDef_200 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
    rw [supp_eq_of_ideal_scheme_lem_34]
    show U.ι.base (H.subschemeι.base sumDef_200) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H.subschemeι U.ι sumDef_200, hy0]
    exact h_mem_hyp_200
  have h_mem_hyp_2780 : sumDef_200 ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.CoreArithmeticNs2740 := by
    show (H.subschemeι ≫ U.ι).base sumDef_200 ∈ C.CoreArithmeticNs2740
    rw [hy0]
    exact C.val_fld_1366
  have hsub := hirr.isPreirreducible.isPreconnected.subset_isClopen hA ⟨sumDef_200, h_mem_hyp_2780, h_mem_hyp_150⟩
  have h_mem_hyp_3878 : y2 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) :=
    hsub h_step_hyp_16422.mem
  apply h_step_hyp_40822
  rw [supp_eq_of_ideal_scheme_lem_34] at h_mem_hyp_3878
  have h' : U.ι.base (H.subschemeι.base y2) ∈ (Z.support : Set ↥W) := h_mem_hyp_3878
  rw [← hV.base_comp _ _ _ H.subschemeι U.ι y2, hy2] at h'
  exact h'

private theorem schemes_curves_prop_of_ideal_supp_lem {V : idealSchemeDef_52.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : (Z.support : Set ↥W) ⊆ Mem) :
    AbelianHeightsNs284 V W p I m Mem Z := by
  intro C _ hS1 _ h_step_hyp_25204 _ _ _ _
  exact h_step_hyp_25204 (h (hS1 C.val_fld_3302.mem))

private theorem schemes_curves_prop_of_ideal_scheme_lem_138 {V : idealSchemeDef_52.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (hm : 2 ≤ m) :
    AbelianHeightsNs284 V W p I m Mem Z := by
  intro _ hm1 _ _ _ _ _ _ _
  omega

private theorem schemes_curves_prop_of_ideal_supp_lem_76 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (h_eq_hyp_9392 : m ≤ μ)
    (IsConvexMeasureExistsPred82 : (Z.support : Set ↥W) ⊆ IsIdealAbsIdealIffPred2 N μ)
    (ih : AbelianHeightsNs284 V W p N μ Mem Z) : AbelianHeightsNs284 V W p I m Mem Z := by
  intro C hm1 hS1 h_step_hyp_40822 h_step_hyp_25204 h_step_hyp_33290 h_step_hyp_48690 h_step_hyp_30152 h_mem_hyp_3208
  have h_mem_hyp_3956 : C.val_fld_174 ∈ C.S1 := C.val_fld_3302.mem
  have hM1 : C.val_fld_174 ∉ (M.support : Set ↥W) := fun hh => h_step_hyp_25204 (hM hh)
  have hM2 : C.IsCoreArithmeticExistsPred278 ∉ (M.support : Set ↥W) := fun hh => h_step_hyp_33290 (hM hh)
  obtain ⟨Uc, h_step_hyp_41024, h_step_hyp_7442⟩ : ∃ Uc : W.Opens, C.val_fld_174 ∈ Uc ∧ M.comap Uc.ι = ⊤ :=
    ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, hM1,
      schemes_curves_eq_of_ideal_disjoint_lem_2 M _ disjoint_compl_left⟩
  have h_step_hyp_18946 : IsIdealSchemeIdealIffPred2 I N C.val_fld_174 :=
    ⟨Uc, h_step_hyp_41024, by rw [hI, hV.schemes_curves_eq_of_ideal_lem_502, h_step_hyp_7442, hV.top_mul]⟩
  have hAN : IsIdealSchemeIdealIffPred2 N (V W ⟨C.S1, C.closed_fld_2⟩) C.val_fld_174 :=
    hV.ideal_scheme_fld_8 W N I (V W ⟨C.S1, C.closed_fld_2⟩) C.val_fld_174 (schemes_curves_prop_of_ideal_scheme_lem_270 h_step_hyp_18946) h_step_hyp_48690
  have prop_fld_1538 : idealIdealDef_62 M C.val_fld_174 = 0 := (supp_iff_of_ideal_lem_4 M C.val_fld_174).2 hM1
  have hle : idealIdealDef_62 N C.val_fld_174 ≤ 1 := by
    have h2 := schemes_curves_le_of_ideal_lem_152 M N C.val_fld_174
    rw [prop_fld_1538, zero_add, ← hI, h_step_hyp_30152] at h2
    exact h2
  have h_le_hyp_8766 : (μ : ℕ∞) ≤ idealIdealDef_62 N C.val_fld_174 := (schemes_curves_iff_of_ideal_lem_38 N μ C.val_fld_174).1 (IsConvexMeasureExistsPred82 (hS1 h_mem_hyp_3956))
  have h_le_hyp_198 : μ ≤ 1 := by exact_mod_cast le_trans h_le_hyp_8766 hle
  have hμ1 : μ = 1 := by omega
  have h_step_hyp_42514 : idealIdealDef_62 N C.val_fld_174 = 1 := by
    refine le_antisymm hle ?_
    rw [hμ1] at h_le_hyp_8766
    exact_mod_cast h_le_hyp_8766
  have h_mem_hyp_1614 : C.IsCoreArithmeticExistsPred278 ∈ (N.support : Set ↥W) := by
    rw [hI, hV.support_mul] at h_mem_hyp_3208
    rcases (Set.mem_union _ _ _).1 h_mem_hyp_3208 with h' | h'
    · exact absurd h' hM2
    · exact h'
  exact ih C hμ1 hS1 h_step_hyp_40822 h_step_hyp_25204 h_step_hyp_33290 hAN h_step_hyp_42514 h_mem_hyp_1614

private theorem schemes_curves_prop_of_ideal_supp_lem_104 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U₀ : W.Opens) (C : IdealClosedStruct W) (h_mem_hyp_3134 : C.pt ∈ (U₀ : Set ↥W))
    (key : AbelianHeightsNs284 V U₀.toScheme (U₀.ι ≫ p) (I.comap U₀.ι) m (⇑U₀.ι.base ⁻¹' Mem)
      (Z.comap U₀.ι))
    (hm1 : m = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (h_step_hyp_40822 : C.IsCoreArithmeticExistsPred278 ∉ (Z.support : Set ↥W))
    (h_step_hyp_25204 : C.val_fld_174 ∉ Mem) (h_step_hyp_33290 : C.IsCoreArithmeticExistsPred278 ∉ Mem)
    (h_step_hyp_48690 : IsIdealSchemeIdealIffPred2 I (V W ⟨C.S1, C.closed_fld_2⟩) C.val_fld_174) (h_step_hyp_30152 : idealIdealDef_62 I C.val_fld_174 = 1)
    (h_mem_hyp_3208 : C.IsCoreArithmeticExistsPred278 ∈ (I.support : Set ↥W)) : False := by
  have h_step_hyp_16762 : IsOpen ((U₀ : Set ↥W)) := hV.scheme_fld_12 W U₀
  have h_mem_hyp_460 : C.val_fld_174 ∈ (U₀ : Set ↥W) :=
    (C.val_fld_3302.mem_open_set_iff h_step_hyp_16762).mpr ⟨C.pt, C.val_fld_2160, h_mem_hyp_3134⟩
  have h_mem_hyp_4240 : C.IsCoreArithmeticExistsPred278 ∈ (U₀ : Set ↥W) :=
    (C.val_fld_494.mem_open_set_iff h_step_hyp_16762).mpr ⟨C.pt, C.val_fld_1366, h_mem_hyp_3134⟩
  have hrange : Set.range ⇑U₀.ι.base = (U₀ : Set ↥W) := hV.range_ι W U₀
  obtain ⟨x1, hx1⟩ : ∃ y, U₀.ι.base y = C.val_fld_174 := by
    rw [← Set.mem_range, hrange]; exact h_mem_hyp_460
  obtain ⟨core_arithmetic_le_lem_5742, hx2⟩ : ∃ y, U₀.ι.base y = C.IsCoreArithmeticExistsPred278 := by
    rw [← Set.mem_range, hrange]; exact h_mem_hyp_4240
  obtain ⟨x0, hx0⟩ : ∃ y, U₀.ι.base y = C.pt := by
    rw [← Set.mem_range, hrange]; exact h_mem_hyp_3134
  have hcont : Continuous ⇑U₀.ι.base := (hV.scheme_fld_26 W U₀).continuous
  have hg1 : IsGenericPoint x1 (⇑U₀.ι.base ⁻¹' C.S1) :=
    schemes_curves_prop_lem_302 (hV.scheme_fld_26 W U₀).toIsInducing C.val_fld_3302 hx1
  have hg2 : IsGenericPoint core_arithmetic_le_lem_5742 (⇑U₀.ι.base ⁻¹' C.CoreArithmeticNs2740) :=
    schemes_curves_prop_lem_302 (hV.scheme_fld_26 W U₀).toIsInducing C.val_fld_494 hx2
  refine key
    { S1 := ⇑U₀.ι.base ⁻¹' C.S1
      CoreArithmeticNs2740 := ⇑U₀.ι.base ⁻¹' C.CoreArithmeticNs2740
      val_fld_174 := x1
      IsCoreArithmeticExistsPred278 := core_arithmetic_le_lem_5742
      pt := x0
      closed_fld_2 := C.closed_fld_2.preimage hcont
      closed_fld_16 := C.closed_fld_16.preimage hcont
      irred_fld_4 := by
        rw [← hg1.def]
        exact isIrreducible_singleton.closure
      irred_fld_2 := by
        rw [← hg2.def]
        exact isIrreducible_singleton.closure
      val_fld_3302 := hg1
      val_fld_494 := hg2
      val_fld_2160 := by
        show U₀.ι.base x0 ∈ C.S1
        rw [hx0]; exact C.val_fld_2160
      val_fld_1366 := by
        show U₀.ι.base x0 ∈ C.CoreArithmeticNs2740
        rw [hx0]; exact C.val_fld_1366 }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [supp_eq_of_ideal_scheme_lem_34]
    exact Set.preimage_mono hS1
  · rw [supp_eq_of_ideal_scheme_lem_34]
    intro hcon
    apply h_step_hyp_40822
    have h' : U₀.ι.base core_arithmetic_le_lem_5742 ∈ (Z.support : Set ↥W) := hcon
    rwa [hx2] at h'
  · intro hcon
    apply h_step_hyp_25204
    have h' : U₀.ι.base x1 ∈ Mem := hcon
    rwa [hx1] at h'
  · intro hcon
    apply h_step_hyp_33290
    have h' : U₀.ι.base core_arithmetic_le_lem_5742 ∈ Mem := hcon
    rwa [hx2] at h'
  · have h1 : IsIdealSchemeIdealIffPred2 I (V W ⟨C.S1, C.closed_fld_2⟩) (U₀.ι.base x1) := by
      rw [hx1]; exact h_step_hyp_48690
    have h2 := hV.ideal_scheme_fld_10 W U₀ I (V W ⟨C.S1, C.closed_fld_2⟩) x1 h1
    rw [hV.scheme_fld_28 W ⟨C.S1, C.closed_fld_2⟩ U₀
      ⟨⇑U₀.ι.base ⁻¹' C.S1, C.closed_fld_2.preimage hcont⟩ rfl] at h2
    exact h2
  · show idealIdealDef_62 (I.comap U₀.ι) x1 = 1
    rw [hV.schemes_curves_eq_of_ideal_scheme_lem_772 W U₀ I x1, hx1]
    exact h_step_hyp_30152
  · show core_arithmetic_le_lem_5742 ∈ ((I.comap U₀.ι).support : Set ↥(U₀.toScheme))
    rw [supp_eq_of_ideal_scheme_lem_34]
    show U₀.ι.base core_arithmetic_le_lem_5742 ∈ (I.support : Set ↥W)
    rw [hx2]
    exact h_mem_hyp_3208

private theorem schemes_curves_prop_of_ideal_supp_lem_94 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      AbelianHeightsNs284 V (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    AbelianHeightsNs284 V W p I m Mem Z := by
  intro C hm1 hS1 h_step_hyp_40822 h_step_hyp_25204 h_step_hyp_33290 h_step_hyp_48690 h_step_hyp_30152 h_mem_hyp_3208
  have hz : C.pt ∈ Z.support := hS1 C.val_fld_2160
  exact schemes_curves_prop_of_ideal_supp_lem_104 hV (U C.pt hz) C (hU C.pt hz) (ih C.pt hz) hm1 hS1 h_step_hyp_40822
    h_step_hyp_25204 h_step_hyp_33290 h_step_hyp_48690 h_step_hyp_30152 h_mem_hyp_3208

private theorem schemes_curves_prop_of_ideal_supp_lem_40 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (C : IdealClosedStruct W) (U₀ : W.Opens) (H₀ : (U₀.toScheme).IdealSheafData)
    (CoreArithmeticNs598 : (H₀.subscheme).IdealSheafData)
    (h_mem_hyp_3134 : C.pt ∈ (U₀ : Set ↥W))
    (hH : IsIdealSchemePropPred2 (U₀.ι ≫ p) H₀)
    (h_abs_hyp_8 : ((N.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (h_step_hyp_13196 : ((Z.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (hcomp : SchemesCurvesNs420 CoreArithmeticNs598)
    (hloc : ∀ x : ↥(H₀.subscheme), (H₀.subschemeι ≫ U₀.ι).base x ∉ Mem →
      ∃ V' : (H₀.subscheme).Opens, x ∈ V' ∧
        CoreArithmeticNs598.comap V'.ι = ((N.comap U₀.ι).comap H₀.subschemeι).comap V'.ι)
    (key : AbelianHeightsNs284 V H₀.subscheme (H₀.subschemeι ≫ (U₀.ι ≫ p)) CoreArithmeticNs598 μ
      (⇑(H₀.subschemeι ≫ U₀.ι).base ⁻¹' Mem) ((Z.comap U₀.ι).comap H₀.subschemeι))
    (hm1 : μ = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (h_step_hyp_40822 : C.IsCoreArithmeticExistsPred278 ∉ (Z.support : Set ↥W))
    (h_step_hyp_25204 : C.val_fld_174 ∉ Mem) (h_step_hyp_33290 : C.IsCoreArithmeticExistsPred278 ∉ Mem)
    (h_step_hyp_48690 : IsIdealSchemeIdealIffPred2 N (V W ⟨C.S1, C.closed_fld_2⟩) C.val_fld_174) (h_step_hyp_42294 : idealIdealDef_62 N C.val_fld_174 = 1)
    (h_mem_hyp_2122 : C.IsCoreArithmeticExistsPred278 ∈ (N.support : Set ↥W)) : False := by
  have h_mem_hyp_200 : C.pt ∈ (Z.support : Set ↥W) := hS1 C.val_fld_2160
  have h_step_hyp_16762 : IsOpen ((U₀ : Set ↥W)) := hV.scheme_fld_12 W U₀
  have h_mem_hyp_460 : C.val_fld_174 ∈ (U₀ : Set ↥W) :=
    (C.val_fld_3302.mem_open_set_iff h_step_hyp_16762).mpr ⟨C.pt, C.val_fld_2160, h_mem_hyp_3134⟩
  have h_mem_hyp_4240 : C.IsCoreArithmeticExistsPred278 ∈ (U₀ : Set ↥W) :=
    (C.val_fld_494.mem_open_set_iff h_step_hyp_16762).mpr ⟨C.pt, C.val_fld_1366, h_mem_hyp_3134⟩
  have h_subset_hyp_34 : ⇑U₀.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← supp_eq_of_ideal_scheme_lem_34]
    exact h_step_hyp_13196
  have h_step_hyp_54662 : ⇑U₀.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← supp_eq_of_ideal_scheme_lem_34]
    exact h_abs_hyp_8
  obtain ⟨core_arithmetic_le_lem_1694, hy1⟩ := schemes_curves_eq_of_ideal_supp_lem_26 hV W U₀ H₀ (Z.support : Set ↥W) h_subset_hyp_34 C.val_fld_174 h_mem_hyp_460
    (hS1 C.val_fld_3302.mem)
  obtain ⟨sumDef_200, hy0⟩ := schemes_curves_eq_of_ideal_supp_lem_26 hV W U₀ H₀ (Z.support : Set ↥W) h_subset_hyp_34 C.pt h_mem_hyp_3134 h_mem_hyp_200
  obtain ⟨y2, hy2⟩ := schemes_curves_eq_of_ideal_supp_lem_26 hV W U₀ H₀ (N.support : Set ↥W) h_step_hyp_54662 C.IsCoreArithmeticExistsPred278 h_mem_hyp_4240
    h_mem_hyp_2122
  have h_step_hyp_5926 : IsGenericPoint core_arithmetic_le_lem_1694 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    schemes_curves_prop_of_ideal_scheme_lem_268 hV W U₀ H₀ C.S1 C.val_fld_174 C.val_fld_3302 core_arithmetic_le_lem_1694 hy1
  have h_step_hyp_16422 : IsGenericPoint y2 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.CoreArithmeticNs2740) :=
    schemes_curves_prop_of_ideal_scheme_lem_268 hV W U₀ H₀ C.CoreArithmeticNs2740 C.IsCoreArithmeticExistsPred278 C.val_fld_494 y2 hy2
  have h_closed_hyp_62 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    closed_prop_of_ideal_lem_4 hV W U₀ H₀ C.S1 C.closed_fld_2
  have h_closed_hyp_28 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.CoreArithmeticNs2740) :=
    closed_prop_of_ideal_lem_4 hV W U₀ H₀ C.CoreArithmeticNs2740 C.closed_fld_16
  have hA1 : IsIdealSchemeIdealIffPred2 CoreArithmeticNs598 ((N.comap U₀.ι).comap H₀.subschemeι) core_arithmetic_le_lem_1694 := by
    refine hloc core_arithmetic_le_lem_1694 ?_
    rw [hy1]
    exact h_step_hyp_25204
  have hA2 : IsIdealSchemeIdealIffPred2 ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_closed_hyp_62⟩) core_arithmetic_le_lem_1694 := by
    refine hV.ideal_scheme_fld_4 W N U₀ H₀ ⟨C.S1, C.closed_fld_2⟩
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_closed_hyp_62⟩ core_arithmetic_le_lem_1694 rfl ?_ ?_
    · exact fun a ha => h_subset_hyp_34 (Set.preimage_mono hS1 ha)
    · rw [hy1]
      exact h_step_hyp_48690
  have val_fld_2980 : IsIdealSchemeIdealIffPred2 CoreArithmeticNs598 (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_closed_hyp_62⟩) core_arithmetic_le_lem_1694 :=
    hV.ideal_scheme_fld_8 H₀.subscheme CoreArithmeticNs598 ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_closed_hyp_62⟩) core_arithmetic_le_lem_1694 hA1 hA2
  have h_mem_hyp_1660 : core_arithmetic_le_lem_1694 ∈ (CoreArithmeticNs598.support : Set ↥(H₀.subscheme)) := by
    refine (supp_iff_of_ideal_scheme_lem_12 hV val_fld_2980).2 ?_
    rw [hV.scheme_fld_30]
    exact h_step_hyp_5926.mem
  have h_step_hyp_54212 : ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) ∉
      irreducibleComponents ↥(H₀.subscheme) := by
    intro hmem
    refine hV.ideal_scheme_fld_2 H₀.subscheme CoreArithmeticNs598 hcomp _ hmem ?_
    rw [← h_step_hyp_5926.def]
    exact (hV.isClosed_support H₀.subscheme CoreArithmeticNs598).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr h_mem_hyp_1660)
  have h_step_hyp_21014 : idealIdealDef_62 (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_closed_hyp_62⟩) core_arithmetic_le_lem_1694 = 1 :=
    hV.scheme_fld_18 k W p U₀ H₀ hH
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_closed_hyp_62⟩ core_arithmetic_le_lem_1694 h_step_hyp_5926 h_step_hyp_54212
  have h_step_hyp_39626 : idealIdealDef_62 CoreArithmeticNs598 core_arithmetic_le_lem_1694 = 1 := by
    rw [hV.ideal_scheme_fld_6 H₀.subscheme CoreArithmeticNs598
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_closed_hyp_62⟩) core_arithmetic_le_lem_1694 val_fld_2980]
    exact h_step_hyp_21014
  have h_step_hyp_28804 : IsIdealSchemeIdealIffPred2 CoreArithmeticNs598 ((N.comap U₀.ι).comap H₀.subschemeι) y2 := by
    refine hloc y2 ?_
    rw [hy2]
    exact h_step_hyp_33290
  have h_mem_hyp_2448 : y2 ∈ (CoreArithmeticNs598.support : Set ↥(H₀.subscheme)) := by
    refine (supp_iff_of_ideal_scheme_lem_12 hV h_step_hyp_28804).2 ?_
    rw [supp_eq_of_ideal_scheme_lem_34, supp_eq_of_ideal_scheme_lem_34]
    show U₀.ι.base (H₀.subschemeι.base y2) ∈ (N.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2]
    exact h_mem_hyp_2122
  refine key
    { S1 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1
      CoreArithmeticNs2740 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.CoreArithmeticNs2740
      val_fld_174 := core_arithmetic_le_lem_1694
      IsCoreArithmeticExistsPred278 := y2
      pt := sumDef_200
      closed_fld_2 := h_closed_hyp_62
      closed_fld_16 := h_closed_hyp_28
      irred_fld_4 := by
        rw [← h_step_hyp_5926.def]
        exact isIrreducible_singleton.closure
      irred_fld_2 := by
        rw [← h_step_hyp_16422.def]
        exact isIrreducible_singleton.closure
      val_fld_3302 := h_step_hyp_5926
      val_fld_494 := h_step_hyp_16422
      val_fld_2160 := by
        show (H₀.subschemeι ≫ U₀.ι).base sumDef_200 ∈ C.S1
        rw [hy0]; exact C.val_fld_2160
      val_fld_1366 := by
        show (H₀.subschemeι ≫ U₀.ι).base sumDef_200 ∈ C.CoreArithmeticNs2740
        rw [hy0]; exact C.val_fld_1366 }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [supp_eq_of_ideal_scheme_lem_34, supp_eq_of_ideal_scheme_lem_34]
    intro a ha
    show U₀.ι.base (H₀.subschemeι.base a) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι a]
    exact hS1 ha
  · rw [supp_eq_of_ideal_scheme_lem_34, supp_eq_of_ideal_scheme_lem_34]
    intro hcon
    apply h_step_hyp_40822
    have h' : U₀.ι.base (H₀.subschemeι.base y2) ∈ (Z.support : Set ↥W) := hcon
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2] at h'
    exact h'
  · intro hcon
    apply h_step_hyp_25204
    have h' : (H₀.subschemeι ≫ U₀.ι).base core_arithmetic_le_lem_1694 ∈ Mem := hcon
    rwa [hy1] at h'
  · intro hcon
    apply h_step_hyp_33290
    have h' : (H₀.subschemeι ≫ U₀.ι).base y2 ∈ Mem := hcon
    rwa [hy2] at h'
  · exact val_fld_2980
  · exact h_step_hyp_39626
  · exact h_mem_hyp_2448

private theorem schemes_curves_prop_of_ideal_supp_lem_36 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), ((U z hz).toScheme).IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), IsIdealSchemePropPred2 ((U z hz).ι ≫ p) (H z hz))
    (h_abs_hyp_8 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (h_step_hyp_13196 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (((H z hz)).subscheme).IdealSheafData)
    (h_step_hyp_62206 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme))))
    (h_step_hyp_60320 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some CoreArithmeticNs598 → SchemesCurvesNs420 CoreArithmeticNs598)
    (h_step_hyp_13894 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some CoreArithmeticNs598 → ∀ x : ↥((H z hz).subscheme),
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V' : ((H z hz).subscheme).Opens, x ∈ V' ∧
          CoreArithmeticNs598.comap V'.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V'.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some CoreArithmeticNs598 →
      AbelianHeightsNs284 V ((H z hz).subscheme) ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) CoreArithmeticNs598 μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    AbelianHeightsNs284 V W p N μ Mem Z := by
  intro C hm1 hS1 h_step_hyp_40822 h_step_hyp_25204 h_step_hyp_33290 h_step_hyp_48690 h_step_hyp_30152 h_mem_hyp_2122
  have hz : C.pt ∈ Z.support := hS1 C.val_fld_2160
  have h_mem_hyp_200 : C.pt ∈ (Z.support : Set ↥W) := hS1 C.val_fld_2160
  rcases h_le_hyp_4674 : J C.pt hz with _ | CoreArithmeticNs598
  · exact schemes_curves_prop_of_ideal_supp_lem_26 hV W N Z C (U C.pt hz) (H C.pt hz) (hU C.pt hz) h_mem_hyp_200
      (h_step_hyp_13196 C.pt hz) (h_abs_hyp_8 C.pt hz) (h_step_hyp_62206 C.pt hz h_le_hyp_4674) h_step_hyp_40822 h_mem_hyp_2122
  · exact schemes_curves_prop_of_ideal_supp_lem_40 hV C (U C.pt hz) (H C.pt hz) CoreArithmeticNs598 (hU C.pt hz) (hH C.pt hz)
      (h_abs_hyp_8 C.pt hz) (h_step_hyp_13196 C.pt hz) (h_step_hyp_60320 C.pt hz CoreArithmeticNs598 h_le_hyp_4674) (h_step_hyp_13894 C.pt hz CoreArithmeticNs598 h_le_hyp_4674)
      (ih C.pt hz CoreArithmeticNs598 h_le_hyp_4674) hm1 hS1 h_step_hyp_40822 h_step_hyp_25204 h_step_hyp_33290 h_step_hyp_48690 h_step_hyp_30152 h_mem_hyp_2122

theorem schemes_curves_prop_of_ideal_scheme_lem_492 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : SchemesCurvesNs542 W p I m Mem Z) : AbelianHeightsNs284 V W p I m Mem Z := by
  refine SchemesCurvesNs542.rec
    (motive_1 := fun W' p' I' m' h_subset_hyp_44 Z' _ => AbelianHeightsNs284 V W' p' I' m' h_subset_hyp_44 Z')
    (motive_2 := fun W' p' N' μ' h_subset_hyp_44 Z' _ => AbelianHeightsNs284 V W' p' N' μ' h_subset_hyp_44 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' h_subset_hyp_44 Z' hmem
    exact schemes_curves_prop_of_ideal_supp_lem I' m' hmem
  · intro W' p' I' m' h_subset_hyp_44 Z' hm
    exact schemes_curves_prop_of_ideal_scheme_lem_138 I' m' hm
  · intro W' p' I' m' h_subset_hyp_44 Z' M' N' μ' hI' hM' h_step_hyp_29378 hZ' h_step_hyp_62356 h_eq_hyp_5826
    exact schemes_curves_prop_of_ideal_supp_lem_76 hV M' N' μ' hI' hM' h_step_hyp_29378 hZ' h_eq_hyp_5826
  · intro W' p' I' m' h_subset_hyp_44 Z' U' hU' h_step_hyp_62356 h_eq_hyp_5826
    exact schemes_curves_prop_of_ideal_supp_lem_94 hV U' hU' h_eq_hyp_5826
  · intro W' p' N' μ' h_subset_hyp_44 Z' hmem
    exact schemes_curves_prop_of_ideal_supp_lem N' μ' hmem
  · intro W' p' N' μ' h_subset_hyp_44 Z' h_eq_hyp_9392
    exact schemes_curves_prop_of_ideal_scheme_lem_138 N' μ' h_eq_hyp_9392
  · intro W' p' N' μ' h_subset_hyp_44 Z' U' hU' h_step_hyp_62356 h_eq_hyp_5826
    exact schemes_curves_prop_of_ideal_supp_lem_94 hV U' hU' h_eq_hyp_5826
  · intro W' p' N' μ' h_subset_hyp_44 Z' U' hU' H' h_lt_hyp_1960 h_mem_hyp_3926 h_mem_hyp_2772 J' h_step_hyp_55782 h_step_hyp_19842 h_step_hyp_61050 h_step_hyp_60014 h_eq_hyp_5826
    exact schemes_curves_prop_of_ideal_supp_lem_36 hV U' hU' H' h_lt_hyp_1960 h_mem_hyp_3926 h_mem_hyp_2772 J' h_step_hyp_55782 h_step_hyp_19842 h_step_hyp_61050 h_eq_hyp_5826

theorem schemes_curves_prop_of_ideal_scheme_lem_546 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : SchemesCurvesNs130 W p N μ Mem Z) : IsIdealSchemePropPred V W p N μ Mem Z := by
  show AbelianHeightsNs284 V W p N μ Mem Z
  refine SchemesCurvesNs130.rec
    (motive_1 := fun W' p' I' m' h_subset_hyp_44 Z' _ => AbelianHeightsNs284 V W' p' I' m' h_subset_hyp_44 Z')
    (motive_2 := fun W' p' N' μ' h_subset_hyp_44 Z' _ => AbelianHeightsNs284 V W' p' N' μ' h_subset_hyp_44 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' h_subset_hyp_44 Z' hmem
    exact schemes_curves_prop_of_ideal_supp_lem I' m' hmem
  · intro W' p' I' m' h_subset_hyp_44 Z' hm
    exact schemes_curves_prop_of_ideal_scheme_lem_138 I' m' hm
  · intro W' p' I' m' h_subset_hyp_44 Z' M' N' μ' hI' hM' h_step_hyp_29378 hZ' h_step_hyp_62356 h_eq_hyp_5826
    exact schemes_curves_prop_of_ideal_supp_lem_76 hV M' N' μ' hI' hM' h_step_hyp_29378 hZ' h_eq_hyp_5826
  · intro W' p' I' m' h_subset_hyp_44 Z' U' hU' h_step_hyp_62356 h_eq_hyp_5826
    exact schemes_curves_prop_of_ideal_supp_lem_94 hV U' hU' h_eq_hyp_5826
  · intro W' p' N' μ' h_subset_hyp_44 Z' hmem
    exact schemes_curves_prop_of_ideal_supp_lem N' μ' hmem
  · intro W' p' N' μ' h_subset_hyp_44 Z' h_eq_hyp_9392
    exact schemes_curves_prop_of_ideal_scheme_lem_138 N' μ' h_eq_hyp_9392
  · intro W' p' N' μ' h_subset_hyp_44 Z' U' hU' h_step_hyp_62356 h_eq_hyp_5826
    exact schemes_curves_prop_of_ideal_supp_lem_94 hV U' hU' h_eq_hyp_5826
  · intro W' p' N' μ' h_subset_hyp_44 Z' U' hU' H' h_lt_hyp_1960 h_mem_hyp_3926 h_mem_hyp_2772 J' h_step_hyp_55782 h_step_hyp_19842 h_step_hyp_61050 h_step_hyp_60014 h_eq_hyp_5826
    exact schemes_curves_prop_of_ideal_supp_lem_36 hV U' hU' H' h_lt_hyp_1960 h_mem_hyp_3926 h_mem_hyp_2772 J' h_step_hyp_55782 h_step_hyp_19842 h_step_hyp_61050 h_eq_hyp_5826

end SchemesCurvesNs936.SchemesCurvesNs368
