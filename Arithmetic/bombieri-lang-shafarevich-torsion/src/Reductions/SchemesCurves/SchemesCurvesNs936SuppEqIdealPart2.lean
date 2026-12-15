import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs246

private theorem supp_eq_of_ideal_scheme_lem_2 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    IsIdealAbsIdealIffPred2 A m = ((idealIdealDef_2 k p A m).support : Set ↥P) := by
  have hlt : m - 1 < m := by omega
  have hd := schemes_curves_eq_of_ideal_scheme_lem_612 k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega] at hd
  ext x
  rw [← hd]
  exact supp_iff_of_ideal_lem_2 _ x

private theorem schemes_curves_eq_of_ideal_scheme_lem_768 {X : Scheme.{u}} (D : X.IdealSheafData) (V : X.Opens) :
    idealSchemeIdealDef_4 D V = D.comap V.ι := rfl

private theorem supp_mem_of_ideal_lem_26 {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : SchemesCurvesDataNs p I m E) (H : X.IdealSheafData) (i : ℕ)
    (x : ↥(s.obj i))
    (hx : x ∈ ((SchemesCurvesNs346.idealAbsDef_30 s H i).support : Set ↥(s.obj i))) :
    x ∈ ((s.toSchemesCurvesNs430.convex_measure_le_lem_14 i H).support : Set ↥(s.obj i)) := by
  have he := schemes_curves_eq_of_ideal_scheme_lem_936 s H i
  rw [← he]
  exact hx

private theorem supp_subset_of_ideal_scheme_lem_12 (k : Type u) [Field k]
    [CharZero k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hH : SchemesCurvesNs646 k p A μ H) :
    IsIdealAbsIdealIffPred2 A μ ⊆ (H.support : Set ↥P) := by
  intro x hx
  obtain ⟨U, _, hxU, h_mem_hyp_3830⟩ := hH x
  rcases h_mem_hyp_3830 with ⟨hdisj, _⟩ | ⟨_, _, _, h_step_hyp_46074, h_step_hyp_44102⟩
  · exact absurd hxU (Set.disjoint_left.1 hdisj hx)
  · have matrix_eq_lem_588 : x ∈ ((idealIdealDef_2 k p A μ).support : Set ↥P) := by
      rw [← supp_eq_of_ideal_scheme_lem_2 k p A μ hμ]
      exact hx
    have hbase : (U.ι).base (⟨x, hxU⟩ : ↥U) = x := rfl
    have h1 : (⟨x, hxU⟩ : ↥U) ∈ ((idealIdealDef_2 k p A μ).comap U.ι).support := by
      refine AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.2 ?_
      rw [hbase]
      exact matrix_eq_lem_588
    have hle : (H.comap U.ι) ≤ ((idealIdealDef_2 k p A μ).comap U.ι) := by
      rw [← schemes_curves_eq_of_ideal_scheme_lem_768, ← schemes_curves_eq_of_ideal_scheme_lem_768, h_step_hyp_46074]
      exact h_step_hyp_44102
    have h2 : (⟨x, hxU⟩ : ↥U) ∈ (H.comap U.ι).support :=
      Scheme.IdealSheafData.support_antitone hle h1
    have h3 := AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 h2
    rw [hbase] at h3
    exact h3

private theorem schemes_curves_eq_of_scheme_lem_558 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (matrix_eq_zero_lem_168 : IsIdealAbsIdealIffPred2 J n = ∅) :
    IsIdealAbsIdealIffPred2 (J.comap e.hom) n = ∅ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_528 e J n, matrix_eq_zero_lem_168, Set.preimage_empty]

private theorem schemes_curves_eq_of_ideal_scheme_lem_414 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (matrix_eq_zero_lem_168 : IsIdealAbsIdealIffPred2 (J.comap e.hom) n = ∅) :
    IsIdealAbsIdealIffPred2 J n = ∅ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_528 e J n] at matrix_eq_zero_lem_168
  have hsurj : ∀ y : ↥Y, ∃ x : ↥X, e.hom x = y := by
    intro y
    refine ⟨e.inv y, ?_⟩
    simp
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx⟩ := hsurj y
  have hmem : x ∈ (⇑e.hom ⁻¹' IsIdealAbsIdealIffPred2 J n) := by
    simp only [Set.mem_preimage, hx]
    exact hy
  rw [matrix_eq_zero_lem_168] at hmem
  exact hmem

private theorem schemes_curves_prop_of_ideal_scheme_lem_244 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSchemeStruct56.{u}) (n : ℕ)
    (ht : ∀ i : ℕ, i = t.length → IsIdealAbsIdealIffPred2 (t.ideal i) n = ∅)
    (hs : t.length = 0 → ∀ i : ℕ, i = s.length → IsIdealAbsIdealIffPred2 (s.ideal i) n = ∅) :
    IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal (s.schemesCurvesDef_40 t hinv).length) n = ∅ := by
  have key : ∀ i : ℕ, i = s.length + t.length →
      IsIdealAbsIdealIffPred2 ((s.schemesCurvesDef_40 t hinv).ideal i) n = ∅ := by
    rintro i rfl
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3920]
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hle : s.length + t.length ≤ s.length := by omega
      have hobj : (s.schemesCurvesDef_854 t).obj (s.length + t.length) = s.obj (s.length + t.length) :=
        SchemesCurvesDataNs.schemes_curves_eq_lem_2416 s t hle
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1996 s t hle]
      exact schemes_curves_eq_of_scheme_lem_558 (eqToIso hobj) _ _                 (hs hz _ (by omega))
    · have hgt : s.length < s.length + t.length := by omega
      have hobj : (s.schemesCurvesDef_854 t).obj (s.length + t.length)
          = t.obj (s.length + t.length - s.length) :=
        SchemesCurvesDataNs.schemes_curves_eq_lem_2308 s t hgt
      rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3022 s t hgt]
      exact schemes_curves_eq_of_scheme_lem_558 (eqToIso hobj) _ _                 (ht _ (by omega))
  exact key _ (SchemesCurvesDataNs.schemes_curves_le_lem_390 s t hinv)

private theorem schemes_curves_prop_lem_446 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (P : ℕ → Prop)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (S : SchemesCurvesNs932.{u}) (h_mem_hyp_4116 : S.CoreArithmeticModelNs) (h_le_hyp_5492 : 1 ≤ S.mult)
    (h_mem_hyp_3486 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52))
    (Hc : (s.obj s.length).IdealSheafData)
    (h_ne_zero_hyp_124 : @SchemesCurvesNs646 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.schemesCurvesDef_52) hft (s.ideal s.length) S.mult Hc)
    (keep : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).CoreArithmeticModelNs)
    (h_step_hyp_11392 : P (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).dim)
    (hN : ∀ i ≤ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
          (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).toSchemesCurvesNs430.length,
        AlgebraicGeometry.IsLocallyNoetherian
          ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118
            (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).toSchemesCurvesNs430.obj i)) :
    ∀ i : ℕ, i = (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)).length →
      IsIdealAbsIdealIffPred2 ((A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)).ideal i)
        (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).mult = ∅ := by
  rintro i rfl
  have := hft
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have : CharZero S.base := h_mem_hyp_4116.charZero
  have h_mem_hyp_3058 : (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).IsSchemesCurvesIffPred20 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S h_mem_hyp_4116 h_le_hyp_5492 h_mem_hyp_3486 s hft [Hc] keep hVc
  have h_step_hyp_40508 : (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).IsSchemesCurvesPropPred64 hVc.val_fld_6262 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S h_mem_hyp_4116 h_le_hyp_5492 h_mem_hyp_3486 s hft [Hc] keep hVc
  have hj : 0 < (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).boundary.length := by
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4]
    simp
  obtain ⟨CoreArithmeticNs1746, bv, _, val_fld_1540, _, val_fld_4990, val_fld_3622, h_le_hyp_4848, _⟩ :=
    (hspec 0).shape (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep) hVc h_step_hyp_11392 h_mem_hyp_3058 h_step_hyp_40508 hj
  have h_step_hyp_50722 : @SchemesCurvesNs646 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.schemesCurvesDef_52) hft (SchemesCurvesNs182.idealDef_224 S s hft) (IsSchemesCurvesLePred40 S.mult) Hc :=
    schemes_curves_prop_of_ideal_scheme_lem_130 h_eq_hyp_2502 S.base (s.proj s.length ≫ S.schemesCurvesDef_52)
      (s.ideal s.length) S.mult h_le_hyp_5492 (SchemesCurvesNs182.schemes_curves_le_lem_168 h_eq_hyp_2502 S h_mem_hyp_4116 h_mem_hyp_3486 s) Hc h_ne_zero_hyp_124
  have h_step_hyp_11334 : @SchemesCurvesNs646 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).base _
      (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).scheme
      (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).schemesCurvesDef_52 hVc.val_fld_6262
      (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).ideal
      (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).mult Hc := by
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106]
    exact @schemes_curves_prop_of_ideal_scheme_lem_226 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.schemesCurvesDef_52)
      (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).schemesCurvesDef_52 hft hVc.val_fld_6262
      (SchemesCurvesNs182.idealDef_224 S s hft) (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).ideal Hc Hc
      (IsSchemesCurvesLePred40 S.mult)
      (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 S s hft [Hc] keep).symm
      (SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396 S s hft [Hc] keep).symm rfl h_step_hyp_50722
  have h_step_hyp_39716 : ∀ x : ↥(SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).scheme,
      idealIdealDef_62 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).ideal x
        ≤ (((SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).mult : ℕ) : ℕ∞) :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 _).1 h_mem_hyp_3058
  have : CharZero (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).base := hVc.charZero
  have h_eq_hyp_2512 := schemes_curves_finite_lem_52 h_eq_hyp_2502 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)
    hVc (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)))
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).length (le_refl _)
  have h_eq_hyp_2672 := schemes_curves_prop_lem_1256 h_eq_hyp_2502 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)
    hVc (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)))
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).length (le_refl _)
  have h_eq_hyp_5368 := schemes_curves_prop_of_ideal_lem_138 h_eq_hyp_2502
    (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep) hVc h_step_hyp_39716 Hc h_step_hyp_11334
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)))
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).length (le_refl _)
  have h_subset_hyp_82 := @supp_subset_of_ideal_scheme_lem_12
    (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).base _ _ _
    ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).proj
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
          (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).length ≫
      (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).schemesCurvesDef_52) h_eq_hyp_2672 h_eq_hyp_2512
    ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).ideal
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).length)
    (SchemesCurvesNs346.idealAbsDef_30
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))) Hc
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).length)
    (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).mult hVc.one_le_mult h_eq_hyp_5368
  have h0 : CoreArithmeticNs1746 0 = Hc.comap (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).toSchemesCurvesNs430.isoZero.hom := by
    rw [val_fld_1540]
    rfl
  have core_arithmetic_exists_lem_630 : ∀ tt : ℕ, tt < (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).toSchemesCurvesNs430.length →
      CoreArithmeticNs1746 (tt + 1) = idealIdealSchemeDef_4
               ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118
                 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).toSchemesCurvesNs430.map tt)
               ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118
                 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).toSchemesCurvesNs430.center tt) (CoreArithmeticNs1746 tt) ∨
        CoreArithmeticNs1746 (tt + 1) = (CoreArithmeticNs1746 tt).comap
          ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118
            (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).toSchemesCurvesNs430.map tt) := by
    intro tt h_ne_hyp_304
    by_cases hb : bv = true ∧ tt = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (val_fld_4990 hb1).2.2
    · exact Or.inl (val_fld_3622 tt h_ne_hyp_304 hb)
  have h_eq_hyp_8828 := SchemesCurvesNs430.supp_subset_of_ideal_scheme_lem_22
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).toSchemesCurvesNs430 hN Hc CoreArithmeticNs1746 h0 core_arithmetic_exists_lem_630
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep))).length (le_refl _)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx2 := supp_mem_of_ideal_lem_26 _ _ _ _ (h_subset_hyp_82 hx)
  have hmem : x ∈ IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealDef_48
        (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)))
        (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep).mult ∩
      (((CoreArithmeticNs1746 (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)).length).support) :
        Set ↥((A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)).IsAbsEqPred4
          (A 0 (SchemesCurvesNs504.idealDef_54 S s hft [Hc] keep)).length)) :=
    ⟨hx, h_eq_hyp_8828 hx2⟩
  rw [h_le_hyp_4848] at hmem
  exact hmem

theorem schemes_curves_eq_lem_448 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T) :
    IsIdealAbsIdealIffPred2
        ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).ideal
          (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).length)
        (SchemesCurvesNs504.schemesCurvesDef_746 T) = ∅ := by
  obtain ⟨hft, hVc, h_step_hyp_11392, artin_galois_eq_lem_782, heq, hcs⟩ := schemes_curves_prop_lem_784 h_eq_hyp_2502 hinv P hmono A B hspec T h
  have h_eq_hyp_3222 : (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).CoreArithmeticModelNs := schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h
  have h_eq_hyp_9778 := schemes_curves_le_lem_210 h_eq_hyp_2502 P T h
  have h_step_hyp_1700 : AlgebraicGeometry.Smooth
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52) :=
    schemes_curves_prop_lem_1256 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_eq_hyp_3222
      (schemesCurvesDef_316 T h.valid hinv A) (schemesCurvesDef_316 T h.valid hinv A).length (le_refl _)
  have h_step_hyp_52470 : @SchemesCurvesNs646 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base _
      ((schemesCurvesDef_316 T h.valid hinv A).obj (schemesCurvesDef_316 T h.valid hinv A).length)
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52) hft
      ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult
      (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)) :=
    schemes_curves_prop_of_ideal_lem_138 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_eq_hyp_3222 h_eq_hyp_9778
      (SchemesCurvesNs504.idealDef_108 T h.valid) (schemes_curves_prop_lem_1280 h_eq_hyp_2502 P T h)
      (schemesCurvesDef_316 T h.valid hinv A) (schemesCurvesDef_316 T h.valid hinv A).length (le_refl _)
  have h_step_hyp_12358 : ∀ i ≤ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft))).toSchemesCurvesNs430.length,
      AlgebraicGeometry.IsLocallyNoetherian
        ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118
          (A 0 (schemesCurvesDef_804 T h.valid hinv A hft))).toSchemesCurvesNs430.obj i) := by
    intro i hi
    exact schemes_curves_prop_of_ideal_lem_208 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_eq_hyp_3222
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length hVc
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) i hi
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := schemes_curves_prop_lem_446 h_eq_hyp_2502 P A B hspec
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_eq_hyp_3222 h_eq_hyp_3222.one_le_mult h_eq_hyp_9778
    (schemesCurvesDef_316 T h.valid hinv A) hft h_step_hyp_1700
    (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
      (SchemesCurvesNs504.idealDef_108 T h.valid)) h_step_hyp_52470
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length hVc h_step_hyp_11392 h_step_hyp_12358
  rw [heq, ← SchemesCurvesNs504.schemes_curves_eq_lem_1834 T h.valid]
  refine schemes_curves_prop_of_ideal_scheme_lem_244 (schemesCurvesDef_316 T h.valid hinv A)
    (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782) hinv
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult ?_ ?_
  · rintro i rfl
    refine Eq.trans (hcs (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174.length
      (le_refl _)) ?_
    rw [← SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length]
    exact polynomial_rings_le_of_mvpoly_poly_lem_152 _ rfl
  · intro hz i hi
    subst hi
    refine schemes_curves_eq_of_ideal_scheme_lem_414
      (SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).isoZero
      _ _ ?_
    refine Eq.trans (hcs 0 (Nat.zero_le _)) ?_
    rw [← SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length]
    exact polynomial_rings_le_of_mvpoly_poly_lem_152 0 hz.symm

private theorem schemes_curves_ne_of_ideal_scheme_lem_18 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : ∀ x : ↥X, ∃ y : ↥Y, f.base y = x) (J : X.IdealSheafData) (matrix_eq_zero_lem_168 : J ≠ ⊤) :
    J.comap f ≠ ⊤ := by
  intro htop
  refine matrix_eq_zero_lem_168 ((Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 J).2 ?_)
  have h0 : ((J.comap f).support : Set ↥Y) = ∅ :=
    (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 (J.comap f)).1 htop
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hy⟩ := hf x
  have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 J (f.base y) := by
    rw [hy]
    exact (supp_iff_of_ideal_lem_12 J x).2 hx
  have h2 : y ∈ ((J.comap f).support : Set ↥Y) :=
    (supp_iff_of_ideal_lem_12 (J.comap f) y).1
      (le_trans h1 (schemes_curves_le_of_ideal_scheme_lem_180 f J y))
  rw [h0] at h2
  exact (Set.mem_empty_iff_false y).1 h2

private theorem schemes_curves_eq_of_scheme_lem_794 {X Y : Scheme.{u}} (h : X = Y) (x : ↥Y) :
    ∃ y : ↥X, (CategoryTheory.eqToHom h).base y = x := by
  subst h
  refine ⟨x, ?_⟩
  simp

private theorem schemes_curves_eq_of_scheme_lem_1174 {X Y : Scheme.{u}} (e : X ≅ Y) (x : ↥X) :
    ∃ y : ↥Y, e.inv.base y = x := by
  refine ⟨e.hom.base x, ?_⟩
  exact congrArg (fun f : X ⟶ X => f.base x) e.hom_inv_id

private theorem schemes_curves_lt_lem_108 {α : Type*} {L : List α} {a : α} {M : List α}
    (h : L = a :: M) : 0 < L.length := by
  subst h
  exact Nat.succ_pos _

private theorem schemes_curves_ne_of_ideal_scheme_lem_24 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E)
    (t : SchemesCurvesDataNs (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IdealSchemeStruct56.{u})
    (hs : ∀ i < s.length, s.center i ≠ ⊤)
    (ht : ∀ i < t.length, t.center i ≠ ⊤) :
    ∀ i < (s.schemesCurvesDef_40 t hinv).length, (s.schemesCurvesDef_40 t hinv).center i ≠ ⊤ := by
  intro i hi
  rw [SchemesCurvesDataNs.schemes_curves_le_lem_390] at hi
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_806]
  rcases lt_trichotomy i s.length with hlt | hmid | hgt
  · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1248 s t hlt]
    exact schemes_curves_ne_of_ideal_scheme_lem_18 _ (schemes_curves_eq_of_scheme_lem_794 _) _ (hs i hlt)
  · subst hmid
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_3292 s t]
    refine schemes_curves_ne_of_ideal_scheme_lem_18 _ (schemes_curves_eq_of_scheme_lem_794 _) _ ?_
    refine schemes_curves_ne_of_ideal_scheme_lem_18 _ (schemes_curves_eq_of_scheme_lem_1174 _) _ ?_
    exact ht 0 (by omega)
  · rw [SchemesCurvesDataNs.schemes_curves_eq_lem_1592 s t hgt]
    exact schemes_curves_ne_of_ideal_scheme_lem_18 _ (schemes_curves_eq_of_scheme_lem_794 _) _ (ht _ (by omega))

theorem schemes_curves_ne_lem_28 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T) :
    ∀ i < (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).length,
      (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).center i
        ≠ ⊤ := by
  obtain ⟨hft, hVc, hP, artin_galois_eq_lem_782, heq, _⟩ :=
    schemes_curves_prop_lem_784 h_eq_hyp_2502 hinv P hmono A B hspec T h
  have hV : (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).CoreArithmeticModelNs := schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h
  have hO := schemes_curves_le_lem_210 h_eq_hyp_2502 P T h
  have h_mem_hyp_3058 : (schemesCurvesDef_804 T h.valid hinv A hft).IsSchemesCurvesIffPred20 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) hV
      hV.one_le_mult hO (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length hVc
  have h_step_hyp_40508 : (schemesCurvesDef_804 T h.valid hinv A hft).IsSchemesCurvesPropPred64 hVc.val_fld_6262 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) hV
      hV.one_le_mult hO (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length hVc
  have hb : (schemesCurvesDef_804 T h.valid hinv A hft).boundary =
      SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid) ::
        ((schemesCurvesDef_316 T h.valid hinv A).boundary
          (schemesCurvesDef_316 T h.valid hinv A).length).drop
            (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length :=
    SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
  have supp_coeff_le_of_mvpoly_poly_lem_80 : 0 < (schemesCurvesDef_804 T h.valid hinv A hft).boundary.length :=
    schemes_curves_lt_lem_108 hb
  have core_arithmetic_mem_lem_832 := (hspec 0).center_nonempty (schemesCurvesDef_804 T h.valid hinv A hft) hVc hP h_mem_hyp_3058 h_step_hyp_40508 supp_coeff_le_of_mvpoly_poly_lem_80
  have h_step_hyp_52744 := schemes_curves_prop_lem_518 h_eq_hyp_2502 hinv P hmono A B hspec T h
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length (le_refl _)
  rw [heq]
  refine schemes_curves_ne_of_ideal_scheme_lem_24 _ _ _ (And.left (And.right h_step_hyp_52744)) ?_
  intro i hi htop
  have hi' : i < (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).length := hi
  exact (core_arithmetic_mem_lem_832 i hi').ne_empty
    ((Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 _).1 htop)

end SchemesCurvesNs246

end SchemesCurvesNs936

end
