import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart15
import Reductions.SchemesCurves.SchemesCurvesNs936SchemePred12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart13
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart47
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme32
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme82
import Reductions.SchemesCurves.SchemesCurvesNs936AbsExists108Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq254
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart19
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs538
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart37
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme102
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

def IsSchemeEqPred18 : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.schemesCurvesDef_52 = q → (T.schemeDef_36 Y q h).CoreArithmeticModelNs

theorem schemes_curves_eq_lem_400 : IsSchemeEqPred18.{u} := by
  intro T hV Y q h hs hqc hq
  have := hs
  have := hqc
  exact SchemesCurvesNs932.schemes_curves_prop_of_scheme_lem_868 T hV Y q h hq

private theorem schemes_curves_eq_of_ideal_scheme_lem_670 (MatrixLinearNs1248 : SchemesCurvesNs706.{u}) (k : Type u) [Field k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (N : ℕ) (h : schemeSchemeDef_8 X ≤ N) :
    (MatrixLinearNs1248.coreArithmeticDef_190 N).prop_fld_2174 (idealSchemeDef_102 k X p I E) = MatrixLinearNs1248.idealSchemeDef_6 k X p I E :=
  MatrixLinearNs1248.core_arithmetic_eq_lem_5512 (idealSchemeDef_102 k X p I E) h

private theorem schemes_curves_prop_of_scheme_lem_860 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) :
    (SchemesCurvesNs430.schemesCurvesDef_538 s).schemesCurvesDef_28.SchemesCurvesNs26 s := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i hi
    simp only [SchemesCurvesNs430.schemes_curves_eq_lem_3706, SchemesCurvesNs430.schemes_curves_eq_lem_2070, Iso.refl_hom]
    exact (Category.id_comp (s.schemesCurvesDef_78 i)).trans (Category.comp_id (s.schemesCurvesDef_78 i)).symm
  · intro i hi
    exact Scheme.IdealSheafData.comap_id _

private theorem schemes_curves_prop_of_closed_scheme_lem_58 {S X : Scheme.{u}} {f g : S ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : f = g) {IsAbsExistsPred92 : SchemesCurvesNs174 S} {ComplexAnalyticNs18 : SchemesCurvesNs174 X}
    (hp : SchemesCurvesNs960 f IsAbsExistsPred92 ComplexAnalyticNs18) : SchemesCurvesNs960 g IsAbsExistsPred92 ComplexAnalyticNs18 := by
  subst h
  exact hp

private theorem schemes_curves_prop_of_scheme_lem_188 {X : Scheme.{u}} (s : SchemesCurvesNs174 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsLocallyNoetherian (s.IsAbsEqPred4 i) := by
  have := schemes_curves_prop_of_scheme_lem_856 s i hi
  infer_instance

private theorem scheme_prop_of_closed_lem_2 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.IsNoetherian X'] {c : ℕ}
    (hc : 1 ≤ c) (h_step_hyp_55714 : IsSchemePropPred12 p τ c) :
    SchemesCurvesNs420 (Scheme.Hom.ker τ) := by
  refine schemes_curves_prop_of_ideal_supp_lem_70 p (Scheme.Hom.ker τ)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  have hsupp := Scheme.Hom.support_ker τ
  have hy' : y ∈ closure (Set.range (⇑τ)) := by
    rw [← hsupp]
    exact hy
  have polynomial_rings_eq_lem_148 : IsClosed (Set.range (⇑τ)) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ).isClosed_range
  rw [polynomial_rings_eq_lem_148.closure_eq] at hy'
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := h_step_hyp_55714 x
  exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩

namespace SchemesCurvesNs552

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem schemes_curves_prop_lem_814 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.val_fld_2428.matrix_linear_eq_lem_60 :=
  schemes_curves_prop_of_scheme_lem_724 (C.proj ≫ p)

instance h_step_hyp_52658 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.val_fld_2428.matrix_linear_eq_lem_60 :=
  schemes_curves_prop_lem_814 C

theorem schemes_curves_prop_lem_1536 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.val_fld_2428.idealDef_22.subscheme := by
  have := schemes_curves_prop_lem_814 C
  exact schemes_curves_prop_of_scheme_lem_724 C.val_fld_2428.idealDef_22.subschemeι

instance h_step_hyp_40474 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.val_fld_2428.idealDef_22.subscheme :=
  schemes_curves_prop_lem_1536 C

end SchemesCurvesNs552

private def ClosedSchemeStruct8 (MatrixLinearNs1248 : SchemesCurvesNs706.{u}) (c : ℕ) : Prop :=
  ∀ (k : Type u) [Field k], CharZero k → ∀ (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k)) (j : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion j],
    AlgebraicGeometry.Smooth p → AlgebraicGeometry.LocallyOfFiniteType p →
    AlgebraicGeometry.QuasiCompact p → AlgebraicGeometry.Smooth p' →
    AlgebraicGeometry.LocallyOfFiniteType p' → AlgebraicGeometry.QuasiCompact p' →
    j ≫ p' = p → 1 ≤ c → IsSchemePropPred12 p' j c →
    ∀ I : X.IdealSheafData, SchemesCurvesNs420 I → SchemesCurvesNs420 (idealSchemeIdealDef_14 j I) →
      SchemesCurvesNs960 j (MatrixLinearNs1248.idealSchemeDef_6 k X p I []).toSchemesCurvesNs174
        (MatrixLinearNs1248.idealSchemeDef_6 k X' p' (idealSchemeIdealDef_14 j I) []).toSchemesCurvesNs174

private theorem schemes_curves_prop_lem_1372 (MatrixLinearNs1248 : SchemesCurvesNs706.{u}) (hB : MatrixLinearNs1248.CoreArithmeticStruct52)
    (h_step_hyp_45388 : IsSchemeEqPred18.{u}) : ∀ c : ℕ, ClosedSchemeStruct8 MatrixLinearNs1248 c := by
  intro c
  induction c with
  | zero =>
      intro k _ _ X X' p p' j _ _ _ _ _ _ _ _ hc
      exact absurd hc (by omega)
  | succ c' ih =>
      intro k _ hcz X X' p p' j hji polynomial_rings_eq_of_mvpoly_poly_lem_560 hft hqc h_step_hyp_30618 h_finite_hyp_152 h_step_hyp_19194 h_le_hyp_1098 hc h_step_hyp_55714 I hI h_eq_hyp_3978
      have := hcz
      have := polynomial_rings_eq_of_mvpoly_poly_lem_560
      have := hft
      have := hqc
      have := h_step_hyp_30618
      have := h_finite_hyp_152
      have := h_step_hyp_19194
      have hNX : AlgebraicGeometry.IsNoetherian X := schemes_curves_prop_of_scheme_lem_724 p
      have h_step_hyp_23732 : AlgebraicGeometry.IsNoetherian X' := schemes_curves_prop_of_scheme_lem_724 p'
      have h_le_hyp_15368 : (idealSchemeDef_102 k X p I []).CoreArithmeticModelNs :=
        schemes_curves_prop_of_ideal_scheme_lem_298 k X p I hI [] (ideal_prop_of_scheme_lem_2 p)
      have h_le_hyp_10828 : (idealSchemeDef_102 k X' p' (idealSchemeIdealDef_14 j I) []).CoreArithmeticModelNs :=
        schemes_curves_prop_of_ideal_scheme_lem_298 k X' p' (idealSchemeIdealDef_14 j I) h_eq_hyp_3978 [] (ideal_prop_of_scheme_lem_2 p')
      rcases isEmpty_or_nonempty ↥X with hXe | h_mem_hyp_3608
      · have := hXe
        have h_step_hyp_22352 : IsEmpty ↥I.subscheme := Function.isEmpty (fun y => I.subschemeι y)
        have h_step_hyp_6472 : idealSchemeIdealDef_14 j I = ⊤ := by
          rw [Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10, schemes_curves_eq_of_ideal_scheme_lem_714 j I,
            Scheme.Hom.support_ker (I.subschemeι ≫ j), Set.range_eq_empty, closure_empty]
        have h_le_hyp_8200 : IsIdealAbsIdealIffPred2 I 1 = (∅ : Set ↥X) := Set.eq_empty_of_isEmpty _
        have h_lt_hyp_688 : IsIdealAbsIdealIffPred2 (idealSchemeIdealDef_14 j I) 1 = (∅ : Set ↥X') := by
          rw [h_step_hyp_6472]
          exact ideal_eq_lem_438 1 le_rfl
        have hspec := MatrixLinearNs1248.core_arithmetic_le_lem_1882 hB (schemeSchemeDef_8 X + schemeSchemeDef_8 X')
        have h1 := hspec.val_fld_4784 (idealSchemeDef_102 k X p I []) h_le_hyp_15368
          (show schemeSchemeDef_8 X ≤ schemeSchemeDef_8 X + schemeSchemeDef_8 X' by omega) h_le_hyp_8200
        have h2 := hspec.val_fld_4784
          (idealSchemeDef_102 k X' p' (idealSchemeIdealDef_14 j I) []) h_le_hyp_10828
          (show schemeSchemeDef_8 X' ≤ schemeSchemeDef_8 X + schemeSchemeDef_8 X' by omega) h_lt_hyp_688
        rw [schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k X p I [] (schemeSchemeDef_8 X + schemeSchemeDef_8 X')
          (show schemeSchemeDef_8 X ≤ schemeSchemeDef_8 X + schemeSchemeDef_8 X' by omega)] at h1
        rw [schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k X' p' (idealSchemeIdealDef_14 j I) [] (schemeSchemeDef_8 X + schemeSchemeDef_8 X')
          (show schemeSchemeDef_8 X' ≤ schemeSchemeDef_8 X + schemeSchemeDef_8 X' by omega)] at h2
        exact SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_26 j _ _ h1 h2
      · have hch : IsSchemePropPred p' := by
          intro y
          obtain ⟨U, mm, hyU, h_step_hyp_45892, coeff_ne_zero_of_val_lem⟩ := schemes_curves_exists_of_scheme_lem_12 p' y
          exact ⟨U, hyU, mm, coeff_ne_zero_of_val_lem⟩
        obtain ⟨C⟩ := schemes_curves_nonempty_of_ideal_closed_lem p' j I (c' + 1) hc h_step_hyp_55714 hch
        have h_eq_hyp_4796 : AlgebraicGeometry.IsNoetherian C.val_fld_2428.matrix_linear_eq_lem_60 :=
          SchemesCurvesNs552.schemes_curves_prop_lem_814 C
        have h_abs_hyp_8 : AlgebraicGeometry.IsNoetherian C.val_fld_2428.idealDef_22.subscheme :=
          SchemesCurvesNs552.schemes_curves_prop_lem_1536 C
        have h_step_hyp_21954 : TopologicalSpace.NoetherianSpace ↥C.val_fld_2428.matrix_linear_eq_lem_60 := inferInstance
        have h_step_hyp_2888 : TopologicalSpace.NoetherianSpace ↥C.schemeDef_230 := inferInstance
        have h_step_hyp_27996 : AlgebraicGeometry.Smooth C.schemesCurvesDef_764 := C.schemes_curves_prop_lem_902
        have h_step_hyp_58268 : AlgebraicGeometry.Smooth C.proj := by
          rw [C.schemes_curves_eq_lem_12]
          exact C.val_fld_2428.schemes_curves_eq_lem_3686
        have h_surj_hyp_6 : AlgebraicGeometry.Surjective C.proj := C.surj_prop_lem_2
        have h_step_hyp_42386 : AlgebraicGeometry.Smooth C.schemesCurvesDef_682 := C.schemes_curves_prop_lem_38
        have h_surj_hyp_12 : AlgebraicGeometry.Surjective C.schemesCurvesDef_682 := C.surj_prop_lem_36
        have h_step_hyp_38730 : AlgebraicGeometry.QuasiCompact C.schemesCurvesDef_764 := inferInstance
        have h_step_hyp_23698 : AlgebraicGeometry.QuasiCompact (C.proj ≫ p') := C.schemes_curves_prop_lem_1684
        have h_step_hyp_22550 : AlgebraicGeometry.IsClosedImmersion C.val_fld_2428.idealDef_22.subschemeι :=
          inferInstance
        have h_step_hyp_34526 : C.schemesCurvesDef_682 ≫ j = C.schemesCurvesDef_66 ≫ C.proj := C.schemes_curves_prop_lem_718.w
        have h_step_hyp_39220 : C.schemesCurvesDef_682 ≫ p = C.schemesCurvesDef_66 ≫ (C.proj ≫ p') := by
          rw [← h_le_hyp_1098, ← Category.assoc, h_step_hyp_34526, Category.assoc]
        have h_step_hyp_55930 : AlgebraicGeometry.QuasiCompact (C.schemesCurvesDef_682 ≫ p) := by
          rw [h_step_hyp_39220]
          infer_instance
        obtain ⟨x0⟩ := h_mem_hyp_3608
        have h_nonempty_hyp_40 : Nonempty ↥C.schemeDef_62 := by
          obtain ⟨y, -⟩ := AlgebraicGeometry.Surjective.surj (f := C.schemesCurvesDef_682) x0
          exact ⟨y⟩
        have h_nonempty_hyp_34 : Nonempty ↥C.schemeDef_230 := by
          obtain ⟨y⟩ := h_nonempty_hyp_40
          exact ⟨C.closedDef.base y⟩
        have h_le_hyp_8184 : schemeSchemeDef_8 C.schemeDef_230 < schemeSchemeDef_8 C.val_fld_2428.matrix_linear_eq_lem_60 :=
          C.schemes_curves_lt_lem_50
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = schemeSchemeDef_8 X + schemeSchemeDef_8 X'
            + schemeSchemeDef_8 C.val_fld_2428.matrix_linear_eq_lem_60 + schemeSchemeDef_8 C.schemeDef_62
            + schemeSchemeDef_8 C.schemeDef_230 := ⟨_, rfl⟩
        have h_step_hyp_28292 : AlgebraicGeometry.Smooth (j ≫ p') := by
          rw [h_le_hyp_1098]
          infer_instance
        have h_step_hyp_39040 : SchemesCurvesNs420 (Scheme.Hom.ker j) :=
          scheme_prop_of_closed_lem_2 p' j hc h_step_hyp_55714
        have horder : ∀ x : ↥X', idealIdealDef_62 (idealSchemeIdealDef_14 j I) x ≤ 1 := by
          intro x
          exact schemes_curves_le_of_ideal_closed_lem_4 p' j h_step_hyp_39040 I x
        have h_step_hyp_60396 : C.closedDef ≫ C.schemesCurvesDef_764 = C.schemesCurvesDef_682 ≫ p := by
          show C.closedDef ≫ (C.val_fld_2428.idealDef_22.subschemeι ≫ C.proj ≫ p')
            = C.schemesCurvesDef_682 ≫ p
          rw [C.schemes_curves_eq_of_closed_scheme_lem_20 (C.proj ≫ p'), ← Category.assoc, ← h_step_hyp_34526,
            Category.assoc, h_le_hyp_1098]
        have h_step_hyp_13512 : (idealSchemeIdealDef_14 j I).comap C.proj
            = idealSchemeIdealDef_14 C.val_fld_2428.idealDef_22.subschemeι C.idealDef_156 := by
          rw [← C.schemes_curves_eq_lem_100]
          exact C.schemes_curves_eq_of_closed_lem_4
        have h_step_hyp_16036 : C.idealDef_156 = idealSchemeIdealDef_14 C.closedDef (I.comap C.schemesCurvesDef_682) :=
          C.schemes_curves_eq_of_closed_lem_6
        have h_step_hyp_192 : (idealSchemeDef_102 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
            ((idealSchemeIdealDef_14 j I).comap C.proj) []).CoreArithmeticModelNs :=
          @h_step_hyp_45388 (idealSchemeDef_102 k X' p' (idealSchemeIdealDef_14 j I) []) h_le_hyp_10828 C.val_fld_2428.matrix_linear_eq_lem_60
            (C.proj ≫ p') C.proj h_step_hyp_58268 h_step_hyp_23698 rfl
        have h_mem_hyp_2832 : (idealSchemeDef_102 k C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p)
            (I.comap C.schemesCurvesDef_682) []).CoreArithmeticModelNs :=
          @h_step_hyp_45388 (idealSchemeDef_102 k X p I []) h_le_hyp_15368 C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p)
            C.schemesCurvesDef_682 h_step_hyp_42386 h_step_hyp_55930 rfl
        have h_step_hyp_62846 : SchemesCurvesNs420 (I.comap C.schemesCurvesDef_682) := h_mem_hyp_2832.val_fld_2740
        have h_step_hyp_820 : SchemesCurvesNs420 C.idealDef_156 := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.closedDef := C.schemes_curves_prop_of_closed_lem_6 (by omega)
            have hinv : idealSchemeIdealDef_14 C.closedDef (I.comap C.schemesCurvesDef_682)
                = (I.comap C.schemesCurvesDef_682).comap (CategoryTheory.inv C.closedDef) :=
              schemes_curves_eq_of_ideal_scheme_lem_804 C.closedDef (I.comap C.schemesCurvesDef_682)
            have h2 : SchemesCurvesNs420
                ((I.comap C.schemesCurvesDef_682).comap (asIso C.closedDef).symm.hom) :=
              schemes_curves_prop_of_ideal_scheme_lem_230 (asIso C.closedDef).symm
                (I.comap C.schemesCurvesDef_682) h_step_hyp_62846
            rw [h_step_hyp_16036, hinv]
            exact h2
          · have h_step_hyp_42596 : IsSchemePropPred12 C.schemesCurvesDef_764 C.closedDef c' :=
              C.schemes_curves_prop_of_closed_lem_8
            refine C.schemes_curves_prop_of_closed_scheme_lem_6 ?_
            intro x
            obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := h_step_hyp_42596 x
            exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩
        have h_mem_hyp_70 : (idealSchemeDef_102 k C.schemeDef_230 C.schemesCurvesDef_764 C.idealDef_156 []).CoreArithmeticModelNs :=
          schemes_curves_prop_of_ideal_scheme_lem_298 k C.schemeDef_230 C.schemesCurvesDef_764 C.idealDef_156 h_step_hyp_820 []
            (ideal_prop_of_scheme_lem_2 C.schemesCurvesDef_764)
        have hspec := MatrixLinearNs1248.core_arithmetic_le_lem_1882 hB (m + 1)
        have h_eq_hyp_8210 := MatrixLinearNs1248.core_arithmetic_le_lem_1198 hB (m + 1)
        have hA : SchemesCurvesNs960 C.closedDef
            (MatrixLinearNs1248.idealSchemeDef_6 k C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p) (I.comap C.schemesCurvesDef_682) []).toSchemesCurvesNs174
            (MatrixLinearNs1248.idealSchemeDef_6 k C.schemeDef_230 C.schemesCurvesDef_764 C.idealDef_156 []).toSchemesCurvesNs174 := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.closedDef := C.schemes_curves_prop_of_closed_lem_6 (by omega)
            have h_step_hyp_7382 : AlgebraicGeometry.Smooth C.closedDef := inferInstance
            have h_surj_hyp_34 : AlgebraicGeometry.Surjective C.closedDef := inferInstance
            have hcomap : C.idealDef_156.comap C.closedDef = I.comap C.schemesCurvesDef_682 := by
              rw [h_step_hyp_16036]
              exact schemes_curves_eq_of_ideal_closed_lem_12 C.closedDef (I.comap C.schemesCurvesDef_682)
            have h_step_hyp_47676 : (idealSchemeDef_102 k C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p)
                (C.idealDef_156.comap C.closedDef) []).CoreArithmeticModelNs := by
              rw [hcomap]
              exact h_mem_hyp_2832
            have mvpoly_poly_submodule_exists_lem_6 : SchemesCurvesNs138 C.closedDef
                ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_2174 (idealSchemeDef_102 k C.schemeDef_62
                  (C.schemesCurvesDef_682 ≫ p) (C.idealDef_156.comap C.closedDef) [])).toSchemesCurvesNs174
                ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_2174 (idealSchemeDef_102 k C.schemeDef_230
                  C.schemesCurvesDef_764 C.idealDef_156 [])).toSchemesCurvesNs174 :=
              @SchemesCurvesNs734.schemes_curves_prop_of_surj_scheme_lem _ _ _ hspec
                (idealSchemeDef_102 k C.schemeDef_230 C.schemesCurvesDef_764 C.idealDef_156 []) h_mem_hyp_70
                (show schemeSchemeDef_8 C.schemeDef_230 ≤ m + 1 by omega)
                C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p) C.closedDef h_step_hyp_7382 h_surj_hyp_34 h_step_hyp_60396 h_step_hyp_47676
                (show schemeSchemeDef_8 C.schemeDef_62 ≤ m + 1 by omega)
            rw [hcomap] at mvpoly_poly_submodule_exists_lem_6
            rw [schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p)
                (I.comap C.schemesCurvesDef_682) [] (m + 1) (by omega),
              schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k C.schemeDef_230 C.schemesCurvesDef_764 C.idealDef_156 []
                (m + 1) (by omega)] at mvpoly_poly_submodule_exists_lem_6
            exact SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_80 C.closedDef mvpoly_poly_submodule_exists_lem_6
          · have h_step_hyp_42596 : IsSchemePropPred12 C.schemesCurvesDef_764 C.closedDef c' :=
              C.schemes_curves_prop_of_closed_lem_8
            rw [h_step_hyp_16036]
            exact ih k hcz C.schemeDef_62 C.schemeDef_230 (C.schemesCurvesDef_682 ≫ p) C.schemesCurvesDef_764
              C.closedDef inferInstance inferInstance h_step_hyp_55930 h_step_hyp_27996 inferInstance h_step_hyp_38730
              h_step_hyp_60396 hc1 h_step_hyp_42596 (I.comap C.schemesCurvesDef_682) h_step_hyp_62846
              (by rw [← h_step_hyp_16036]; exact h_step_hyp_820)
        have h_step_hyp_9424 : (idealSchemeDef_102 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
            ((idealSchemeIdealDef_14 j I).comap C.proj) []).IsSchemesCurvesIffPred20 := by
          rw [SchemesCurvesNs932.schemes_curves_le_lem_36]
          intro x
          have h1 : idealIdealDef_62 ((idealSchemeIdealDef_14 j I).comap C.proj) x ≤ 1 := by
            rw [schemes_curves_eq_of_ideal_scheme_lem_772 k p' C.proj (idealSchemeIdealDef_14 j I) x]
            exact horder (C.proj.base x)
          refine le_trans h1 (le_of_eq ?_)
          exact Nat.cast_one.symm
        have log_height_le_lem_26 : IsIdealSchemePropPred2 (C.proj ≫ p')
            (Scheme.Hom.ker C.val_fld_2428.idealDef_22.subschemeι) := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact C.schemes_curves_prop_lem_1682
        have h_step_hyp_16170 : SchemesCurvesNs960 C.val_fld_2428.idealDef_22.subschemeι
            ((MatrixLinearNs1248.absDef_428 (m + 1)).prop_fld_2174 (idealSchemeDef_102 k C.schemeDef_230 C.schemesCurvesDef_764
              C.idealDef_156 [])).toSchemesCurvesNs174
            ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_462 (idealSchemeDef_102 k C.val_fld_2428.matrix_linear_eq_lem_60
              (C.proj ≫ p') ((idealSchemeIdealDef_14 j I).comap C.proj) [])).toSchemesCurvesNs174 :=
          @SchemesCurvesNs436.pushforward _ _ _ h_eq_hyp_8210
            (idealSchemeDef_102 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
              ((idealSchemeIdealDef_14 j I).comap C.proj) []) h_step_hyp_192
            (show schemeSchemeDef_8 C.val_fld_2428.matrix_linear_eq_lem_60 ≤ m + 1 by omega) h_step_hyp_9424 rfl rfl
            C.schemeDef_230 C.schemesCurvesDef_764 C.val_fld_2428.idealDef_22.subschemeι h_step_hyp_22550 rfl log_height_le_lem_26
            C.idealDef_156 h_mem_hyp_70 h_le_hyp_8184 h_step_hyp_13512
        rw [MatrixLinearNs1248.core_arithmetic_eq_lem_5910 m, schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k C.schemeDef_230 C.schemesCurvesDef_764
          C.idealDef_156 [] m (by omega)] at h_step_hyp_16170
        have h_step_hyp_8274 : ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_2174 (idealSchemeDef_102 k
            C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p') ((idealSchemeIdealDef_14 j I).comap C.proj) [])).SchemesCurvesNs26
            ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_462 (idealSchemeDef_102 k C.val_fld_2428.matrix_linear_eq_lem_60
              (C.proj ≫ p') ((idealSchemeIdealDef_14 j I).comap C.proj) [])).toSchemesCurvesNs174 :=
          hspec.prop_fld_30 (idealSchemeDef_102 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
            ((idealSchemeIdealDef_14 j I).comap C.proj) []) h_step_hyp_192
            (show schemeSchemeDef_8 C.val_fld_2428.matrix_linear_eq_lem_60 ≤ m + 1 by omega) rfl h_step_hyp_9424
        rw [schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
          ((idealSchemeIdealDef_14 j I).comap C.proj) [] (m + 1) (by omega)] at h_step_hyp_8274
        have h_eq_hyp_2168 := SchemesCurvesNs960.core_arithmetic_prop_lem_14 C.val_fld_2428.idealDef_22.subschemeι
          h_step_hyp_16170 (SchemesCurvesNs174.SchemesCurvesNs26.symm h_step_hyp_8274)
        have h_step_hyp_27434 : ∀ i : ℕ, i ≤ (MatrixLinearNs1248.idealSchemeDef_6 k C.schemeDef_230 C.schemesCurvesDef_764
            C.idealDef_156 []).toSchemesCurvesNs174.length →
            AlgebraicGeometry.IsNoetherian ((MatrixLinearNs1248.idealSchemeDef_6 k C.schemeDef_230 C.schemesCurvesDef_764
              C.idealDef_156 []).toSchemesCurvesNs174.IsAbsEqPred4 i) :=
          fun i hi => schemes_curves_prop_of_scheme_lem_856 _ i hi
        have h_step_hyp_2812 : ∀ i : ℕ, i ≤ (MatrixLinearNs1248.idealSchemeDef_6 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
            ((idealSchemeIdealDef_14 j I).comap C.proj) []).toSchemesCurvesNs174.length →
            AlgebraicGeometry.IsNoetherian ((MatrixLinearNs1248.idealSchemeDef_6 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
              ((idealSchemeIdealDef_14 j I).comap C.proj) []).toSchemesCurvesNs174.IsAbsEqPred4 i) :=
          fun i hi => schemes_curves_prop_of_scheme_lem_856 _ i hi
        have hcomp := SchemesCurvesNs960.comp C.closedDef C.val_fld_2428.idealDef_22.subschemeι
          h_step_hyp_27434 h_step_hyp_2812 hA h_eq_hyp_2168
        have h_eq_hyp_3254 : SchemesCurvesNs960 C.schemesCurvesDef_66
            (MatrixLinearNs1248.idealSchemeDef_6 k C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p) (I.comap C.schemesCurvesDef_682) []).toSchemesCurvesNs174
            (MatrixLinearNs1248.idealSchemeDef_6 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
              ((idealSchemeIdealDef_14 j I).comap C.proj) []).toSchemesCurvesNs174 :=
          schemes_curves_prop_of_closed_scheme_lem_58 C.schemes_curves_eq_of_closed_lem_2 hcomp
        have hres : SchemesCurvesNs810.{u} := schemes_curves_eq_lem_3930
        have h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u} := ideal_scheme_eq_lem_54
        have h_eq_hyp_2370 := SchemesCurvesNs590.schemes_curves_prop_lem_460 h_step_hyp_53988 h_le_hyp_15368
          (MatrixLinearNs1248.idealSchemeDef_6 k X p I [])
        have h_finrank_hyp_4 := schemes_curves_prop_of_closed_supp_lem_4 j
          (SchemesCurvesNs430.schemesCurvesDef_538 (MatrixLinearNs1248.idealSchemeDef_6 k X p I []).toSchemesCurvesNs174) hres
          schemes_curves_eq_lem_3704 h_eq_hyp_2370
        obtain ⟨u0, h_ne_zero_hyp_456⟩ : ∃ u0 : SchemesCurvesNs174 X',
            SchemesCurvesNs960 j (MatrixLinearNs1248.idealSchemeDef_6 k X p I []).toSchemesCurvesNs174 u0 :=
          ⟨_, SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_16 j (schemes_curves_prop_of_scheme_lem_860 _) h_finrank_hyp_4⟩
        have ht' : SchemesCurvesNs138 C.proj (u0.schemeDef_66 C.proj) u0 :=
          schemes_curves_prop_of_scheme_lem_712 u0 C.proj
        have hsS : SchemesCurvesNs138 C.schemesCurvesDef_682
            ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_2174 (idealSchemeDef_102 k C.schemeDef_62
              (C.schemesCurvesDef_682 ≫ p) (I.comap C.schemesCurvesDef_682) [])).toSchemesCurvesNs174
            ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_2174 (idealSchemeDef_102 k X p I [])).toSchemesCurvesNs174 :=
          @SchemesCurvesNs734.schemes_curves_prop_of_surj_scheme_lem _ _ _ hspec
            (idealSchemeDef_102 k X p I []) h_le_hyp_15368 (show schemeSchemeDef_8 X ≤ m + 1 by omega)
            C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p) C.schemesCurvesDef_682 h_step_hyp_42386 h_surj_hyp_12 rfl h_mem_hyp_2832
            (show schemeSchemeDef_8 C.schemeDef_62 ≤ m + 1 by omega)
        rw [schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p) (I.comap C.schemesCurvesDef_682) []
            (m + 1) (by omega),
          schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k X p I [] (m + 1) (by omega)] at hsS
        have h_mem_hyp_1024 : SchemesCurvesNs138 C.proj
            ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_2174 (idealSchemeDef_102 k C.val_fld_2428.matrix_linear_eq_lem_60
              (C.proj ≫ p') ((idealSchemeIdealDef_14 j I).comap C.proj) [])).toSchemesCurvesNs174
            ((MatrixLinearNs1248.coreArithmeticDef_190 (m + 1)).prop_fld_2174
              (idealSchemeDef_102 k X' p' (idealSchemeIdealDef_14 j I) [])).toSchemesCurvesNs174 :=
          @SchemesCurvesNs734.schemes_curves_prop_of_surj_scheme_lem _ _ _ hspec
            (idealSchemeDef_102 k X' p' (idealSchemeIdealDef_14 j I) []) h_le_hyp_10828
            (show schemeSchemeDef_8 X' ≤ m + 1 by omega) C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
            C.proj h_step_hyp_58268 h_surj_hyp_6 rfl h_step_hyp_192
            (show schemeSchemeDef_8 C.val_fld_2428.matrix_linear_eq_lem_60 ≤ m + 1 by omega)
        rw [schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k C.val_fld_2428.matrix_linear_eq_lem_60 (C.proj ≫ p')
            ((idealSchemeIdealDef_14 j I).comap C.proj) [] (m + 1) (by omega),
          schemes_curves_eq_of_ideal_scheme_lem_670 MatrixLinearNs1248 k X' p' (idealSchemeIdealDef_14 j I) [] (m + 1) (by omega)] at h_mem_hyp_1024
        have mvpoly_poly_ideal_exists_lem_42 := SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_70 j C.schemesCurvesDef_66 C.proj C.schemesCurvesDef_682
          C.schemes_curves_prop_lem_718.flip (MatrixLinearNs1248.idealSchemeDef_6 k X p I []).toSchemesCurvesNs174 u0
          (MatrixLinearNs1248.idealSchemeDef_6 k C.schemeDef_62 (C.schemesCurvesDef_682 ≫ p) (I.comap C.schemesCurvesDef_682) []).toSchemesCurvesNs174
          (u0.schemeDef_66 C.proj)
          (fun i hi => schemes_curves_prop_of_scheme_lem_188 u0 i hi)
          (fun i hi => schemes_curves_prop_of_scheme_lem_188 (u0.schemeDef_66 C.proj) i hi)
          h_ne_zero_hyp_456 hsS ht'
        have huniq := SchemesCurvesNs960.schemes_curves_prop_of_closed_scheme_lem_32 C.schemesCurvesDef_66 mvpoly_poly_ideal_exists_lem_42 h_eq_hyp_3254
        have hdesc := SchemesCurvesNs138.core_arithmetic_prop_lem_28 ht' h_mem_hyp_1024 huniq
        exact SchemesCurvesNs960.core_arithmetic_prop_lem_14 j h_ne_zero_hyp_456 hdesc

theorem schemes_curves_prop_lem_788 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52)
    (h_step_hyp_45388 : IsSchemeEqPred18.{u}) : ClosedSchemeStruct10.{u} B := by
  intro k integrable_deriv_eq_of_cont_lem h_step_hyp_31608 X X' p ism tendsto_iff_of_inj_lem h_step_hyp_26476 p' h_step_hyp_32444 h_step_hyp_34654 h_step_hyp_6408 j mvpolyPolyAbsDef_78 h_le_hyp_1098 c hc h_step_hyp_55714 I hI h_eq_hyp_3978 _ _
  exact schemes_curves_prop_lem_1372 B hB h_step_hyp_45388 c k h_step_hyp_31608 X X' p p' j ism tendsto_iff_of_inj_lem h_step_hyp_26476 h_step_hyp_32444 h_step_hyp_34654 h_step_hyp_6408 h_le_hyp_1098 hc h_step_hyp_55714 I hI h_eq_hyp_3978

theorem schemes_curves_prop_lem_1288 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52) :
    ClosedSchemeStruct10.{u} B :=
  schemes_curves_prop_lem_788 B hB schemes_curves_eq_lem_400

end SchemesCurvesNs936
