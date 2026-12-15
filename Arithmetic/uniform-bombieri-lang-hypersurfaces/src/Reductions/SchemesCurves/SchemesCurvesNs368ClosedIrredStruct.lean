import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936.SchemesCurvesNs368

structure ClosedIrredStruct (W : Scheme.{u}) where
  S : Set ↥W
  IsMvpolyPolyMvpolyLePred2 : ↥W
  pt : ↥W
  closed_fld_12 : IsClosed S
  irred_fld : IsIrreducible S
  val_fld_1354 : IsGenericPoint IsMvpolyPolyMvpolyLePred2 S
  val_fld_1888 : pt ∈ S

structure SchemeIrredSchemeStruct (V : idealSchemeDef_52.{u}) : Prop where
  scheme_fld_18 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), idealIdealDef_62 (V W T) x = 1
  scheme_fld_4 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p)
  scheme_fld_6 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      IsIdealSchemePropPred2 (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((V W T).subschemeι ≫ p) →
        Smooth ((V H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p)))
  scheme_fld_34 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      Smooth ((V U.toScheme S).subschemeι ≫ (U.ι ≫ p))

def IsIdealSchemePropPred8 (V : idealSchemeDef_52.{u}) {k : Type u} [Field k] [CharZero k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∀ C : ClosedIrredStruct W, Smooth p → m = 1 →
    Smooth ((V W ⟨C.S, C.closed_fld_12⟩).subschemeι ≫ p) →
    (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S) →
    C.IsMvpolyPolyMvpolyLePred2 ∉ (Z.support : Set ↥W) →
    Disjoint C.S Mem →
    (∀ x ∈ C.S, IsIdealSchemeIdealIffPred2 I (V W ⟨C.S, C.closed_fld_12⟩) x) →
    C.pt ∈ (Z.support : Set ↥W) → False

theorem supp_subset_of_ideal_closed_lem {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (W : Scheme.{u}) (N : W.IdealSheafData) (T : Set ↥W) (hT : IsClosed T)
    (h_step_hyp_48690 : ∀ x ∈ T, IsIdealSchemeIdealIffPred2 N (V W ⟨T, hT⟩) x) :
    T ⊆ (N.support : Set ↥W) := by
  intro x hx
  rw [supp_iff_of_ideal_scheme_lem_12 hV (h_step_hyp_48690 x hx), hV.scheme_fld_30 W ⟨T, hT⟩]
  exact hx

private theorem scheme_mem_of_closed_lem {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (W : Scheme.{u}) (U : W.Opens) (T : Set ↥W) (hT : IsClosed T)
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T) :
    ∀ E ∈ irreducibleComponents ↥(U.toScheme), ¬ E ⊆ U.ι.base ⁻¹' T := by
  intro E hE hsub
  have h_irred_hyp_30 : IsIrreducible E := hE.1
  have hrange := hV.range_ι W U
  have hcont : Continuous ⇑U.ι.base := (hV.scheme_fld_26 W U).continuous
  have h_mem_hyp_3358 : ∀ y : ↥(U.toScheme), U.ι.base y ∈ (U : Set ↥W) := by
    intro y
    rw [← hrange]
    exact Set.mem_range_self y
  obtain ⟨sumDef_200, hy0⟩ := h_irred_hyp_30.nonempty
  have h_step_hyp_6472 : IsIrreducible (U.ι.base '' E) := h_irred_hyp_30.image _ hcont.continuousOn
  obtain ⟨MatrixLinearNs332, h_step_hyp_40268, h_card_le_hyp_46, h_step_hyp_35892⟩ :=
    exists_preirreducible (closure (U.ι.base '' E)) h_step_hyp_6472.closure.2
  have h_irred_hyp_6 : IsIrreducible MatrixLinearNs332 := ⟨h_step_hyp_6472.closure.1.mono h_card_le_hyp_46, h_step_hyp_40268⟩
  have h_mem_hyp_1044 : MatrixLinearNs332 ∈ irreducibleComponents ↥W :=
    ⟨h_irred_hyp_6, fun u hu h_step_hyp_21332 => (h_step_hyp_35892 u hu.2 h_step_hyp_21332).le⟩
  have h_step_hyp_30520 : E ⊆ U.ι.base ⁻¹' MatrixLinearNs332 := by
    intro y hy
    exact h_card_le_hyp_46 (subset_closure ⟨y, hy, rfl⟩)
  have hZU : (MatrixLinearNs332 ∩ (U : Set ↥W)).Nonempty := ⟨U.ι.base sumDef_200, h_step_hyp_30520 hy0, h_mem_hyp_3358 sumDef_200⟩
  have h_irred_hyp_12 : IsIrreducible (MatrixLinearNs332 ∩ (U : Set ↥W)) :=
    SchemesCurvesNs936.irred_prop_lem_48 h_irred_hyp_6 (hV.scheme_fld_12 W U) hZU
  have h_step_hyp_19000 : (MatrixLinearNs332 ∩ (U : Set ↥W)) ⊆ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact Set.inter_subset_right
  have hPirr : IsIrreducible (U.ι.base ⁻¹' (MatrixLinearNs332 ∩ (U : Set ↥W))) :=
    SchemesCurvesNs936.irred_prop_lem_18 (hV.scheme_fld_26 W U) h_irred_hyp_12 h_step_hyp_19000
  have h_eq_hyp_7744 : U.ι.base ⁻¹' (MatrixLinearNs332 ∩ (U : Set ↥W)) = U.ι.base ⁻¹' MatrixLinearNs332 := by
    ext y
    constructor
    · intro hy
      exact hy.1
    · intro hy
      exact ⟨hy, h_mem_hyp_3358 y⟩
  rw [h_eq_hyp_7744] at hPirr
  have h_ne_zero_hyp_1314 : U.ι.base ⁻¹' MatrixLinearNs332 ⊆ E := hE.2 hPirr h_step_hyp_30520
  have hZT : MatrixLinearNs332 ∩ (U : Set ↥W) ⊆ T := by
    rintro x ⟨h_step_hyp_54742, hxU⟩
    rw [← hrange] at hxU
    obtain ⟨y, rfl⟩ := hxU
    exact hsub (h_ne_zero_hyp_1314 h_step_hyp_54742)
  have h_step_hyp_25990 : IsClosed MatrixLinearNs332 := isClosed_of_mem_irreducibleComponents MatrixLinearNs332 h_mem_hyp_1044
  refine hcomp MatrixLinearNs332 h_mem_hyp_1044 ?_
  rw [← SchemesCurvesNs936.schemes_curves_eq_of_closed_irred_lem_4 h_step_hyp_25990 h_irred_hyp_6 (hV.scheme_fld_12 W U) hZU]
  exact closure_minimal hZT hT

private theorem schemes_curves_eq_of_ideal_scheme_lem_76 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (hG : SchemeIrredSchemeStruct V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} (C : ClosedIrredStruct W)
    (hp : Smooth p)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth ((V W ⟨C.S, C.closed_fld_12⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (h_step_hyp_48690 : ∀ x ∈ C.S, IsIdealSchemeIdealIffPred2 I (V W ⟨C.S, C.closed_fld_12⟩) x)
    {x : ↥W} (hx : x ∈ C.S) : idealIdealDef_62 I x = 1 := by
  rw [hV.ideal_scheme_fld_6 W I (V W ⟨C.S, C.closed_fld_12⟩) x (h_step_hyp_48690 x hx)]
  exact hG.scheme_fld_18 k W p hp ⟨C.S, C.closed_fld_12⟩ C.irred_fld polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp x hx

theorem schemes_curves_prop_of_ideal_scheme_lem_68 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (hG : SchemeIrredSchemeStruct V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (I Z : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (C : ClosedIrredStruct W) (U : W.Opens) (h_mem_hyp_3134 : C.pt ∈ (U : Set ↥W))
    (h_step_hyp_42678 : IsIdealSchemePropPred8 V U.toScheme (U.ι ≫ p) (I.comap U.ι) m
      (U.ι.base ⁻¹' Mem) (Z.comap U.ι))
    (hp : Smooth p) (hm : m = 1)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth ((V W ⟨C.S, C.closed_fld_12⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.IsMvpolyPolyMvpolyLePred2 ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (h_step_hyp_48690 : ∀ x ∈ C.S, IsIdealSchemeIdealIffPred2 I (V W ⟨C.S, C.closed_fld_12⟩) x)
    (matrix_linear_exists_lem_288 : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hcont : Continuous ⇑U.ι.base := (hV.scheme_fld_26 W U).continuous
  have hrange := hV.range_ι W U
  have h_mem_hyp_484 : C.IsMvpolyPolyMvpolyLePred2 ∈ (U : Set ↥W) :=
    (C.val_fld_1354.mem_open_set_iff (hV.scheme_fld_12 W U)).mpr ⟨C.pt, C.val_fld_1888, h_mem_hyp_3134⟩
  have h_mem_hyp_2652 : C.IsMvpolyPolyMvpolyLePred2 ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact h_mem_hyp_484
  have h_mem_hyp_830 : C.pt ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact h_mem_hyp_3134
  obtain ⟨sumDef_200, hy0⟩ := h_mem_hyp_2652
  obtain ⟨core_arithmetic_le_lem_1694, hy1⟩ := h_mem_hyp_830
  have h_closed_hyp_104 : IsClosed (U.ι.base ⁻¹' C.S) := C.closed_fld_12.preimage hcont
  have h_step_hyp_46490 : IsGenericPoint sumDef_200 (U.ι.base ⁻¹' C.S) :=
    SchemesCurvesNs936.schemes_curves_prop_lem_302 (hV.scheme_fld_26 W U).toIsInducing
      C.val_fld_1354 hy0
  have h_irred_hyp_82 : IsIrreducible (U.ι.base ⁻¹' C.S) := by
    rw [← h_step_hyp_46490]
    exact isIrreducible_singleton.closure
  have h_mem_hyp_3932 : core_arithmetic_le_lem_1694 ∈ U.ι.base ⁻¹' C.S := by
    show U.ι.base core_arithmetic_le_lem_1694 ∈ C.S
    rw [hy1]
    exact C.val_fld_1888
  refine h_step_hyp_42678 ⟨U.ι.base ⁻¹' C.S, sumDef_200, core_arithmetic_le_lem_1694, h_closed_hyp_104, h_irred_hyp_82, h_step_hyp_46490, h_mem_hyp_3932⟩
    (hG.scheme_fld_4 k W p U hp) hm
    (hG.scheme_fld_34 k W p U ⟨C.S, C.closed_fld_12⟩ ⟨U.ι.base ⁻¹' C.S, h_closed_hyp_104⟩ rfl polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (scheme_mem_of_closed_lem hV W U C.S C.closed_fld_12 hcomp) ?_ ?_ ?_ ?_
  · intro hmem
    apply hxi
    have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 (Z.comap U.ι) sumDef_200 :=
      (supp_iff_of_ideal_lem_12 (Z.comap U.ι) sumDef_200).mpr hmem
    rw [hV.schemes_curves_eq_of_ideal_scheme_lem_772 W U Z sumDef_200, hy0] at h1
    exact (supp_iff_of_ideal_lem_12 Z C.IsMvpolyPolyMvpolyLePred2).mp h1
  · rw [Set.disjoint_left]
    intro y hy hy2
    exact (Set.disjoint_left.mp hdisj hy) hy2
  · intro y hy
    have h1 := hV.ideal_scheme_fld_10 W U I (V W ⟨C.S, C.closed_fld_12⟩) y (h_step_hyp_48690 _ hy)
    rw [hV.scheme_fld_28 W ⟨C.S, C.closed_fld_12⟩ U ⟨U.ι.base ⁻¹' C.S, h_closed_hyp_104⟩ rfl] at h1
    exact h1
  · have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 Z C.pt := (supp_iff_of_ideal_lem_12 Z C.pt).mpr matrix_linear_exists_lem_288
    rw [← hy1, ← hV.schemes_curves_eq_of_ideal_scheme_lem_772 W U Z core_arithmetic_le_lem_1694] at h1
    exact (supp_iff_of_ideal_lem_12 (Z.comap U.ι) core_arithmetic_le_lem_1694).mp h1

private theorem schemes_curves_prop_of_ideal_supp_lem_54 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (hG : SchemeIrredSchemeStruct V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (N Z : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (C : ClosedIrredStruct W) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (h_mem_hyp_3134 : C.pt ∈ (U : Set ↥W))
    (hH : IsIdealSchemePropPred2 (U.ι ≫ p) H)
    (h_abs_hyp_8 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (h_step_hyp_13196 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (J : Option ((H.subscheme).IdealSheafData))
    (h_step_hyp_62206 : J = none →
      IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (h_step_hyp_60320 : ∀ CoreArithmeticNs598, J = some CoreArithmeticNs598 → SchemesCurvesNs420 CoreArithmeticNs598)
    (h_step_hyp_13894 : ∀ CoreArithmeticNs598, J = some CoreArithmeticNs598 → ∀ x : ↥(H.subscheme),
      (H.subschemeι ≫ U.ι).base x ∉ Mem →
      ∃ V' : (H.subscheme).Opens, x ∈ V' ∧
        CoreArithmeticNs598.comap V'.ι = ((N.comap U.ι).comap H.subschemeι).comap V'.ι)
    (ih : ∀ CoreArithmeticNs598, J = some CoreArithmeticNs598 →
      IsIdealSchemePropPred8 V H.subscheme (H.subschemeι ≫ (U.ι ≫ p)) CoreArithmeticNs598 μ
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) ((Z.comap U.ι).comap H.subschemeι))
    (hp : Smooth p) (hm : μ = 1)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth ((V W ⟨C.S, C.closed_fld_12⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.IsMvpolyPolyMvpolyLePred2 ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (h_step_hyp_48690 : ∀ x ∈ C.S, IsIdealSchemeIdealIffPred2 N (V W ⟨C.S, C.closed_fld_12⟩) x)
    (matrix_linear_exists_lem_288 : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have h_mem_hyp_374 : C.IsMvpolyPolyMvpolyLePred2 ∈ C.S := C.val_fld_1354.mem
  have h_step_hyp_43850 : idealIdealDef_62 N C.IsMvpolyPolyMvpolyLePred2 = 1 :=
    schemes_curves_eq_of_ideal_scheme_lem_76 hV hG C hp polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp h_step_hyp_48690 h_mem_hyp_374
  have h_mem_hyp_1766 : C.IsMvpolyPolyMvpolyLePred2 ∈ (N.support : Set ↥W) :=
    (supp_iff_of_ideal_lem_12 N C.IsMvpolyPolyMvpolyLePred2).mp (le_of_eq h_step_hyp_43850.symm)
  cases matrix_eq_zero_lem_168 : J with
  | none =>
    exact schemes_curves_prop_of_ideal_supp_lem_26 hV W N Z
      ⟨C.S, C.S, C.IsMvpolyPolyMvpolyLePred2, C.IsMvpolyPolyMvpolyLePred2, C.pt, C.closed_fld_12, C.closed_fld_12, C.irred_fld, C.irred_fld, C.val_fld_1354,
        C.val_fld_1354, C.val_fld_1888, C.val_fld_1888⟩ U H h_mem_hyp_3134 matrix_linear_exists_lem_288 h_step_hyp_13196 h_abs_hyp_8 (h_step_hyp_62206 matrix_eq_zero_lem_168) hxi h_mem_hyp_1766
  | some CoreArithmeticNs598 =>
    have h_mem_hyp_962 := ih CoreArithmeticNs598 matrix_eq_zero_lem_168
    have h_mem_hyp_484 : C.IsMvpolyPolyMvpolyLePred2 ∈ (U : Set ↥W) :=
      (C.val_fld_1354.mem_open_set_iff (hV.scheme_fld_12 W U)).mpr ⟨C.pt, C.val_fld_1888, h_mem_hyp_3134⟩
    have h_le_hyp_9800 : C.S ⊆ (N.support : Set ↥W) :=
      supp_subset_of_ideal_closed_lem hV W N C.S C.closed_fld_12 h_step_hyp_48690
    have h_supp_scheme_subset_hyp : (U.ι.base ⁻¹' C.S) ⊆ (H.support : Set ↥(U.toScheme)) := by
      intro y hy
      apply h_abs_hyp_8
      rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_34]
      exact h_le_hyp_9800 hy
    obtain ⟨sumDef_200, hy0⟩ := schemes_curves_eq_of_ideal_supp_lem_26 hV W U H C.S h_supp_scheme_subset_hyp C.IsMvpolyPolyMvpolyLePred2 h_mem_hyp_484 h_mem_hyp_374
    obtain ⟨core_arithmetic_le_lem_1694, hy1⟩ := schemes_curves_eq_of_ideal_supp_lem_26 hV W U H C.S h_supp_scheme_subset_hyp C.pt h_mem_hyp_3134 C.val_fld_1888
    have h_closed_hyp_104 : IsClosed ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      closed_prop_of_ideal_lem_4 hV W U H C.S C.closed_fld_12
    have h_step_hyp_46490 : IsGenericPoint sumDef_200 ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      schemes_curves_prop_of_ideal_scheme_lem_268 hV W U H C.S C.IsMvpolyPolyMvpolyLePred2 C.val_fld_1354 sumDef_200 hy0
    have h_irred_hyp_82 : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) := by
      rw [← h_step_hyp_46490]
      exact isIrreducible_singleton.closure
    have h_mem_hyp_3932 : core_arithmetic_le_lem_1694 ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      show (H.subschemeι ≫ U.ι).base core_arithmetic_le_lem_1694 ∈ C.S
      rw [hy1]
      exact C.val_fld_1888
    have h_mem_hyp_2808 : ∀ x ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S,
        IsIdealSchemeIdealIffPred2 CoreArithmeticNs598 (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_closed_hyp_104⟩) x := by
      intro x hx
      have h1 : IsIdealSchemeIdealIffPred2 ((N.comap U.ι).comap H.subschemeι)
          (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_closed_hyp_104⟩) x :=
        hV.ideal_scheme_fld_4 W N U H ⟨C.S, C.closed_fld_12⟩
          ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_closed_hyp_104⟩ x rfl h_supp_scheme_subset_hyp (h_step_hyp_48690 _ hx)
      have h2 : IsIdealSchemeIdealIffPred2 CoreArithmeticNs598 ((N.comap U.ι).comap H.subschemeι) x :=
        h_step_hyp_13894 CoreArithmeticNs598 matrix_eq_zero_lem_168 x (Set.disjoint_left.mp hdisj hx)
      exact hV.ideal_scheme_fld_8 H.subscheme CoreArithmeticNs598 ((N.comap U.ι).comap H.subschemeι)
        (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_closed_hyp_104⟩) x h2 h1
    have h_supp_subset_hyp_18 : ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) ⊆ (CoreArithmeticNs598.support : Set ↥(H.subscheme)) :=
      supp_subset_of_ideal_closed_lem hV H.subscheme CoreArithmeticNs598 ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        h_closed_hyp_104 h_mem_hyp_2808
    have h_eq_hyp_3254 : ∀ E ∈ irreducibleComponents ↥(H.subscheme),
        ¬ E ⊆ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      intro E hE h_subset_hyp_258
      exact hV.ideal_scheme_fld_2 H.subscheme CoreArithmeticNs598 (h_step_hyp_60320 CoreArithmeticNs598 matrix_eq_zero_lem_168) E hE
        (h_subset_hyp_258.trans h_supp_subset_hyp_18)
    have hsupp : ∀ x : ↥(H.subscheme),
        x ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) ↔
          (H.subschemeι ≫ U.ι).base x ∈ (Z.support : Set ↥W) := by
      intro x
      constructor
      · intro hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_34] at hx
          exact hx
        have h2 : (U.ι.base (H.subschemeι.base x)) ∈ (Z.support : Set ↥W) := by
          rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_34] at h1
          exact h1
        rw [hV.base_comp]
        exact h2
      · intro hx
        rw [hV.base_comp] at hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_34]
          exact hx
        rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_34]
        exact h1
    have h_step_hyp_50174 : sumDef_200 ∉ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      intro hmem
      apply hxi
      have h1 := (hsupp sumDef_200).mp hmem
      rw [hy0] at h1
      exact h1
    have h_step_hyp_36812 : core_arithmetic_le_lem_1694 ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      refine (hsupp core_arithmetic_le_lem_1694).mpr ?_
      rw [hy1]
      exact matrix_linear_exists_lem_288
    have h_disjoint_hyp_8 : Disjoint ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) := by
      rw [Set.disjoint_left]
      intro x hx hx2
      exact (Set.disjoint_left.mp hdisj hx) hx2
    have hsmooth : Smooth (H.subschemeι ≫ (U.ι ≫ p)) :=
      ((schemes_curves_iff_of_ideal_scheme_lem_28 (U.ι ≫ p) H).mp hH).2
    have h_eq_hyp_9404 : Smooth ((V H.subscheme
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_closed_hyp_104⟩).subschemeι ≫
        (H.subschemeι ≫ (U.ι ≫ p))) :=
      hG.scheme_fld_6 k W p U H hH ⟨C.S, C.closed_fld_12⟩
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_closed_hyp_104⟩ rfl h_supp_scheme_subset_hyp polynomial_rings_eq_of_mvpoly_poly_lem_560
    exact h_mem_hyp_962 ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, sumDef_200, core_arithmetic_le_lem_1694, h_closed_hyp_104, h_irred_hyp_82, h_step_hyp_46490, h_mem_hyp_3932⟩
      hsmooth hm h_eq_hyp_9404 h_eq_hyp_3254 h_step_hyp_50174 h_disjoint_hyp_8 h_mem_hyp_2808 h_step_hyp_36812

theorem schemes_curves_prop_of_ideal_scheme_lem_214 {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (hG : SchemeIrredSchemeStruct V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : SchemesCurvesNs542 W p I m Mem Z) :
    IsIdealSchemePropPred8 V W p I m Mem Z := by
  refine SchemesCurvesNs542.rec
    (motive_1 := fun W p I m Mem Z _ => IsIdealSchemePropPred8 V W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => IsIdealSchemePropPred8 V W p N μ Mem Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z h_mem_hyp_158 C hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
    exact (Set.disjoint_left.mp hdisj C.val_fld_1888) (h_mem_hyp_158 matrix_linear_exists_lem_288)
  · intro W p I m Mem Z matrix_linear_eq_zero_lem_508 C hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
    omega
  · intro W p I m Mem Z M N μ hI hM h_eq_hyp_9392 hZc h_eq_hyp_6184 ih C hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
    have hIN : ∀ x ∈ C.S, IsIdealSchemeIdealIffPred2 I N x := by
      intro x hx
      have h_step_hyp_48178 : x ∉ (M.support : Set ↥W) := fun hmm =>
        (Set.disjoint_left.mp hdisj hx) (hM hmm)
      obtain ⟨Uc, h_step_hyp_6412, h_step_hyp_50144⟩ :
          ∃ Uc : W.Opens, x ∈ Uc ∧ Disjoint ((Uc : Set ↥W)) (M.support : Set ↥W) :=
        ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, h_step_hyp_48178,
          disjoint_compl_left⟩
      refine ⟨Uc, h_step_hyp_6412, ?_⟩
      have h_ne_hyp_8 : M.comap Uc.ι = ⊤ := SchemesCurvesNs936.schemes_curves_eq_of_ideal_disjoint_lem_2 M Uc h_step_hyp_50144
      rw [hI, hV.schemes_curves_eq_of_ideal_lem_502 W Uc.toScheme Uc.ι M N, h_ne_hyp_8, hV.top_mul]
    have h_mem_hyp_194 : ∀ x ∈ C.S, IsIdealSchemeIdealIffPred2 N (V W ⟨C.S, C.closed_fld_12⟩) x := fun x hx =>
      hV.ideal_scheme_fld_8 W N I (V W ⟨C.S, C.closed_fld_12⟩) x (schemes_curves_prop_of_ideal_scheme_lem_270 (hIN x hx)) (h_step_hyp_48690 x hx)
    rcases Nat.lt_or_ge μ 2 with h2 | h2
    · have h_le_hyp_8766 : μ = 1 := by omega
      exact ih C hp h_le_hyp_8766 polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_mem_hyp_194 matrix_linear_exists_lem_288
    · have h_step_hyp_30152 : idealIdealDef_62 N C.pt = 1 :=
        schemes_curves_eq_of_ideal_scheme_lem_76 hV hG C hp polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp h_mem_hyp_194 C.val_fld_1888
      have hmem : C.pt ∈ IsIdealAbsIdealIffPred2 N μ := hZc matrix_linear_exists_lem_288
      rw [SchemesCurvesNs936.schemes_curves_iff_of_ideal_lem_38, h_step_hyp_30152] at hmem
      have hle : μ ≤ 1 := by exact_mod_cast hmem
      omega
  · intro W p I m Mem Z U hU h_eq_hyp_6184 ih C hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
    have hz : C.pt ∈ Z.support := matrix_linear_exists_lem_288
    exact schemes_curves_prop_of_ideal_scheme_lem_68 hV hG p I Z m Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
  · intro W p N μ Mem Z h_mem_hyp_158 C hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
    exact (Set.disjoint_left.mp hdisj C.val_fld_1888) (h_mem_hyp_158 matrix_linear_exists_lem_288)
  · intro W p N μ Mem Z h_eq_hyp_8758 C hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
    omega
  · intro W p N μ Mem Z U hU h_eq_hyp_6184 ih C hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
    have hz : C.pt ∈ Z.support := matrix_linear_exists_lem_288
    exact schemes_curves_prop_of_ideal_scheme_lem_68 hV hG p N Z μ Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
  · intro W p N μ Mem Z U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 h_step_hyp_25228 ih C hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi
      hdisj h_step_hyp_48690 matrix_linear_exists_lem_288
    have hz : C.pt ∈ Z.support := matrix_linear_exists_lem_288
    exact schemes_curves_prop_of_ideal_supp_lem_54 hV hG p N Z μ Mem C (U C.pt hz) (H C.pt hz) (hU C.pt hz) (hH C.pt hz)
      (h_abs_hyp_8 C.pt hz) (h_step_hyp_13196 C.pt hz) (J C.pt hz) (h_step_hyp_62206 C.pt hz) (h_step_hyp_60320 C.pt hz)
      (h_step_hyp_13894 C.pt hz) (fun CoreArithmeticNs598 matrix_eq_zero_lem_168 => ih C.pt hz CoreArithmeticNs598 matrix_eq_zero_lem_168) hp hm polynomial_rings_eq_of_mvpoly_poly_lem_560 hcomp hxi hdisj h_step_hyp_48690 matrix_linear_exists_lem_288

end SchemesCurvesNs936.SchemesCurvesNs368
