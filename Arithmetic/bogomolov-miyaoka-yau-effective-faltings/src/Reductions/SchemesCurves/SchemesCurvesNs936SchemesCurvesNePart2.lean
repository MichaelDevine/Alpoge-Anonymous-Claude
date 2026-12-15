import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936PrimeIffScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Irred16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLtPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves760
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_ne_of_scheme_lem_4 (X : Scheme.{u}) [Nonempty ↥X] :
    topologicalKrullDim ↥X ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (IrreducibleCloseds ↥X) = ⊥ := hb
  have hE : IsEmpty (IrreducibleCloseds ↥X) := Order.krullDim_eq_bot_iff.mp hb'
  obtain ⟨x⟩ := ‹Nonempty ↥X›
  exact hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem schemes_curves_le_of_scheme_lem_114 (X : Scheme.{u}) [Nonempty ↥X] : 1 ≤ schemeSchemeDef_8 X := by
  rw [scheme_le_lem_16]
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (schemes_curves_ne_of_scheme_lem_4 X)
  rw [← hn, scheme_eq_lem_170]
  exact Nat.le_add_left 1 _

theorem irred_eq_zero_of_scheme_lem (X : Scheme.{u}) [IsEmpty ↥X] : schemeSchemeDef_8 X = 0 := by
  have hE : IsEmpty (IrreducibleCloseds ↥X) := by
    constructor
    intro C
    obtain ⟨x, -⟩ := C.2.1
    exact isEmptyElim x
  have h : topologicalKrullDim ↥X = ⊥ := Order.krullDim_eq_bot_iff.mpr hE
  rw [scheme_le_lem_16, h, schemes_curves_eq_zero_lem_94]

private theorem schemes_curves_nonempty_of_ideal_scheme_lem_6 {X : Scheme.{u}} (D : X.IdealSheafData) :
    Nonempty (↥D.subscheme ≃ₜ ↥(Set.range ⇑D.subschemeι)) :=
  ⟨(Scheme.Hom.isClosedEmbedding D.subschemeι).toIsEmbedding.toHomeomorph⟩

private theorem closed_prop_of_ideal_scheme_lem_6 {X : Scheme.{u}} (D : X.IdealSheafData) :
    IsClosed (Set.range ⇑D.subschemeι) :=
  (Scheme.Hom.isClosedEmbedding D.subschemeι).isClosed_range

theorem schemes_curves_lt_of_ideal_scheme_lem_2 (X : Scheme.{u}) [Nonempty ↥X]
    (hfin : topologicalKrullDim ↥X < ⊤) (D : X.IdealSheafData) (hD : SchemesCurvesNs714 D) :
    schemeSchemeDef_8 D.subscheme < schemeSchemeDef_8 X := by
  rcases isEmpty_or_nonempty ↥D.subscheme with hem | coeff_ne_zero_of_val_lem
  · have := hem
    rw [irred_eq_zero_of_scheme_lem D.subscheme]
    exact lt_of_lt_of_le Nat.zero_lt_one (schemes_curves_le_of_scheme_lem_114 X)
  · have := coeff_ne_zero_of_val_lem
    obtain ⟨e⟩ := schemes_curves_nonempty_of_ideal_scheme_lem_6 D
    have hrange : Set.range ⇑D.subschemeι = (D.support : Set ↥X) :=
      Scheme.IdealSheafData.range_subschemeι D
    refine schemes_curves_lt_of_closed_scheme_lem_2 X D.subscheme (Set.range ⇑D.subschemeι)
      (closed_prop_of_ideal_scheme_lem_6 D) ?_ ?_ hfin e
    · exact Set.range_nonempty _
    · intro C hC hsub
      rw [hrange] at hsub
      exact hD.supp_subset_of_ideal_scheme_lem_26 hC hsub

theorem abs_subset_lem_40 {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (P : Set X) : IsOpen {x : X | connectedComponent x ⊆ P} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, schemes_curves_prop_lem_1180 X x,
    mem_connectedComponent⟩
  intro y hy
  show connectedComponent y ⊆ P
  rw [← connectedComponent_eq hy]
  exact hx

theorem abs_subset_of_ideal_scheme_lem (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] (D : X.IdealSheafData) (P : Set ↥X) :
    IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' P} := by
  have := SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_70 D
  exact abs_subset_lem_40 _

theorem schemes_curves_prop_lem_160 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (_hm : 1 ≤ T.mult)
    (s : T.ArtinGaloisNs56) : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred :=
  SchemesCurvesNs590.schemes_curves_prop_lem_460 ideal_scheme_eq_lem_54 hV s

theorem abs_subset_lem_16 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult} := by
  have := hV.schemes_curves_eq_lem_40
  have hN : NoetherianSpace ↥T.scheme := inferInstance
  obtain ⟨e⟩ := schemes_curves_nonempty_of_ideal_scheme_lem_6 (T.boundary.get ⟨j, hj⟩)
  have : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherianSpace_of_surjective _ e.symm.continuous e.symm.surjective
  exact abs_subset_lem_40 _

theorem abs_subset_lem_8 (T : SchemesCurvesNs932.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' IsIdealAbsIdealIffPred2 T.ideal T.mult} :=
  abs_subset_of_ideal_scheme_lem T.scheme
    (T.boundary.get ⟨j, hj⟩) (IsIdealAbsIdealIffPred2 T.ideal T.mult)

private theorem schemes_curves_mem_lem_90 (T : SchemesCurvesNs932.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
  simp

theorem schemes_curves_lt_of_ideal_lem_2 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 T.ideal T.mult).Nonempty) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) :
    (SchemesCurvesNs70.idealDef_18 T j hj I₀ E₀).dim < T.dim := by
  obtain ⟨x, -⟩ := coeff_ne_zero_of_val_lem
  have : Nonempty ↥T.scheme := ⟨x⟩
  have artin_galois_eq_lem_3870 : IsIdealSchemePropPred2 T.schemesCurvesDef_52 (T.boundary.get ⟨j, hj⟩) :=
    hV.val_fld_1686.1 _ (schemes_curves_mem_lem_90 T j hj)
  have h_step_hyp_53988 : SchemesCurvesNs714 (T.boundary.get ⟨j, hj⟩) := artin_galois_eq_lem_3870.1
  have hlt := schemes_curves_lt_of_ideal_scheme_lem_2 T.scheme
    hV.schemes_curves_lt_lem_116 (T.boundary.get ⟨j, hj⟩) h_step_hyp_53988
  exact hlt

structure SchemesCurvesNs972 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) : Prop where
  prop_fld_332 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → T.IsSchemesCurvesIffPred20 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        SchemesCurvesNs70.idealDef_124 T j hj ^ T.mult * J = T.ideal
  prop_fld_764 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred),
        (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) s hpr).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  prop_fld_2188 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
      ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
      (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred),
        (SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
            (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).SchemesCurvesNs808
          T.schemesCurvesDef_52 T.ideal T.mult T.boundary
  schemes_curves_prop_lem_1190 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)
  prop_fld_1954 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs
  prop_fld_1320 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ → (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs
  prop_fld_822 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) s hpr).obj i),
          idealIdealDef_62 ((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
            (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  prop_fld_1598 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
      ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
      (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
            (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).obj i),
          idealIdealDef_62 ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
            (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  schemes_curves_prop_of_ideal_lem_310 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred),
        IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = (∅ : Set ↥(s.IsAbsEqPred4 s.length)) →
        (IsIdealAbsIdealIffPred2 ((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8 T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (SchemesCurvesNs70.idealDef_80 hres hno T j hj
                (SchemesCurvesNs70.idealDef_126 T) (SchemesCurvesNs70.idealDef_74 T) s hpr
                s.length)).support :
              Set ↥((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
                (SchemesCurvesNs70.idealDef_74 T) s hpr).obj s.length))) = ∅
  schemes_curves_prop_lem_1484 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
      ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
      (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred),
        IsIdealAbsIdealIffPred2 (s.ideal s.length) T.mult = (∅ : Set ↥(s.IsAbsEqPred4 s.length)) →
        (IsIdealAbsIdealIffPred2 ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
                (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
                  (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8 T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (SchemesCurvesNs70.idealDef_80 hres hno T j hj
                (SchemesCurvesNs70.idealDef_6 T j hj) (SchemesCurvesNs70.idealDef_294 T j hj) s hpr
                s.length)).support :
              Set ↥((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr).obj s.length))) = ∅
  prop_fld_1376 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : SchemesCurvesNs430 S) (d' : SchemesCurvesNs430 S') (hc : d.IsSuppSchemeLtPred)
        (hc' : d'.IsSuppSchemeLtPred),
        SchemesCurvesNs566 ψ d'.schemesCurvesDef_28 d.schemesCurvesDef_28 →
        SchemesCurvesNs566 φ (closedSuppDef σ' d' hres hno hc').schemesCurvesDef_28
          (closedSuppDef σ d hres hno hc).schemesCurvesDef_28
  prop_fld_482 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : SchemesCurvesNs430 S) (d' : SchemesCurvesNs430 S') (hc : d.IsSuppSchemeLtPred)
        (hc' : d'.IsSuppSchemeLtPred),
        SchemesCurvesNs138 ψ d'.schemesCurvesDef_28 d.schemesCurvesDef_28 →
        SchemesCurvesNs138 φ (closedSuppDef σ' d' hres hno hc').schemesCurvesDef_28
          (closedSuppDef σ d hres hno hc).schemesCurvesDef_28
  prop_fld_1474 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤ → (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_760 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (i : ℕ),
        i ≤ s.length →
        ((SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr).idealAbsDef_8 T.ideal T.mult i).comap
            (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_126 T)
              (SchemesCurvesNs70.idealDef_74 T) s hpr i) = s.ideal i
  prop_fld_884 : ∀ (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs), T.IsSchemesCurvesIffPred20 →
    T.IsSchemesCurvesPropPred64 hV.val_fld_6262 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesNs70.idealDef_124 T j hj ≠ ⊤ →
      ∀ (hb : SchemesCurvesNs742 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)),
      (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).CoreArithmeticModelNs →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (SchemesCurvesNs70.schemesCurvesDef_400 T j hj).ArtinGaloisNs56)
        (hpr : (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred) (i : ℕ),
        i ≤ s.length →
        ((SchemesCurvesNs430.idealSchemeDef_78 (SchemesCurvesNs70.idealDef_124 T j hj) hb
              (SchemesCurvesNs70.idealDef_220 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
                (SchemesCurvesNs70.idealDef_294 T j hj) s hpr)).idealAbsDef_8 T.ideal T.mult
              (i + 1)).comap
            (SchemesCurvesNs70.idealDef_80 hres hno T j hj (SchemesCurvesNs70.idealDef_6 T j hj)
              (SchemesCurvesNs70.idealDef_294 T j hj) s hpr i) = s.ideal i
  prop_fld_2008 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.injDef L f).CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.injDef L f).boundary.length),
      SchemesCurvesNs70.idealDef_124 (T.injDef L f) j hj' =
        (SchemesCurvesNs70.idealDef_124 T j hj).comap
          (pullback.fst T.schemesCurvesDef_52 (schemesCurvesDef_646 T.base L f))
  prop_fld_798 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
      (T.schemeDef_36 Y q h).CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.schemeDef_36 Y q h).boundary.length),
      SchemesCurvesNs70.idealDef_124 (T.schemeDef_36 Y q h) j hj' =
        (SchemesCurvesNs70.idealDef_124 T j hj).comap h
  schemes_curves_prop_of_ideal_lem_230 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).CoreArithmeticModelNs →
      T.ideal = idealSchemeIdealDef_14 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      SchemesCurvesNs70.idealDef_124 T j hj = ⊤
  prop_fld_1466 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((SchemesCurvesNs70.idealDef_124 T j hj).subschemeι ≫ T.schemesCurvesDef_52)
  schemes_curves_prop_lem_1012 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      SchemesCurvesBaseNs2 T.schemesCurvesDef_52 (SchemesCurvesNs70.idealDef_124 T j hj) T.boundary
  prop_fld_2036 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((SchemesCurvesNs70.idealDef_124 T j hj).support : Set ↥T.scheme)) ⊆
        IsIdealAbsIdealIffPred2 T.ideal T.mult

theorem SchemesCurvesNs972.toConvexMeasureNs1966 {hres : SchemesCurvesNs810.{u}}
    {hno : IsIdealSchemeEqPred10.{u}} (h : SchemesCurvesNs972 hres hno) :
    SchemesCurvesStruct208 hres hno where
  prop_fld_332 := h.prop_fld_332
  prop_fld_764 := h.prop_fld_764
  prop_fld_2188 := h.prop_fld_2188
  schemes_curves_prop_lem_1190 := h.schemes_curves_prop_lem_1190
  schemes_curves_lt_of_ideal_lem_2 := fun T hV coeff_ne_zero_of_val_lem j hj I₀ E₀ => schemes_curves_lt_of_ideal_lem_2 T hV coeff_ne_zero_of_val_lem j hj I₀ E₀
  prop_fld_1954 := h.prop_fld_1954
  prop_fld_1320 := h.prop_fld_1320
  prop_fld_822 := h.prop_fld_822
  prop_fld_1598 := h.prop_fld_1598
  schemes_curves_prop_of_ideal_lem_310 := h.schemes_curves_prop_of_ideal_lem_310
  schemes_curves_prop_lem_1484 := h.schemes_curves_prop_lem_1484
  prop_fld_1254 := fun T hV hm s => schemes_curves_prop_lem_160 T hV hm s
  prop_fld_1376 := h.prop_fld_1376
  prop_fld_482 := h.prop_fld_482
  prop_fld_1474 := h.prop_fld_1474
  prop_fld_884 := h.prop_fld_884
  prop_fld_2008 := h.prop_fld_2008
  prop_fld_798 := h.prop_fld_798
  schemes_curves_prop_of_ideal_lem_230 := h.schemes_curves_prop_of_ideal_lem_230
  abs_subset_lem_16 := fun T hV j hj => abs_subset_lem_16 T hV j hj
  prop_fld_1466 := h.prop_fld_1466
  schemes_curves_prop_lem_1012 := h.schemes_curves_prop_lem_1012
  prop_fld_2036 := h.prop_fld_2036

end SchemesCurvesNs936

end
