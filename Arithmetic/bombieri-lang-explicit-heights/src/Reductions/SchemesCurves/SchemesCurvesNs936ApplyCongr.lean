import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936TailSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme32
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936ListsIdealEq482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs556

private theorem apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (x : ↥A) : f x = g x := by
  subst h; rfl

private theorem supp_mem_of_ideal_lem_18 {A : Scheme.{u}} {M : A.IdealSheafData} {x y : ↥A} (h : x = y)
    (hx : y ∈ M.support) : x ∈ M.support := by
  subst h; exact hx

private theorem schemes_curves_eq_of_scheme_lem_454 {W : Scheme.{u}} (n : SchemesCurvesNs936.SchemesCurvesNs430 W) (w : ↥W) :
    (n.proj 0) (n.isoZero.inv w) = w := by
  have h1 := apply_congr (SchemesCurvesNs936.SchemesCurvesNs430.schemes_curves_eq_lem_10 n) (n.isoZero.inv w)
  exact h1.trans (Scheme.inv_hom_apply n.isoZero w)

private theorem supp_prop_of_ideal_scheme_lem_4 {A : Scheme.{u}} {M : A.IdealSheafData} (h : M = ⊤)
    (x : ↥A) : x ∉ M.support := by
  have h2 : (↑M.support : Set ↥A) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 M).mp h
  intro hx
  have hx' : x ∈ (↑M.support : Set ↥A) := hx
  rw [h2] at hx'
  exact hx'

private theorem schemes_curves_not_of_ideal_supp_lem_6 {X' Y W Z : Scheme.{u}} (q : X' ⟶ Y) (pr : W ⟶ Y)
    (M : W.IdealSheafData)
    (PolynomialRingsNs954 : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ pr) z)
    (hz : g z ∈ M.support) : False :=
  PolynomialRingsNs954 (g z) hz x hx

private theorem schemes_curves_not_of_ideal_supp_lem_12 {X' Y W Z Z' : Scheme.{u}} (q : X' ⟶ Y)
    (pr : W ⟶ Y) (M : W.IdealSheafData)
    (PolynomialRingsNs954 : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ Z') (h : Z' ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ (h ≫ pr)) z)
    (hz : h (g z) ∈ M.support) : False :=
  PolynomialRingsNs954 (h (g z)) hz x hx

theorem schemes_curves_prop_of_scheme_lem_332
    (P : ℕ → Prop) (h_step_hyp_1106 : ℕ → SchemesCurvesNs54.{u}) (h_step_hyp_42468 : SchemesCurvesNs54.{u}) (j₁ : ℕ)
    (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (s' : SchemesCurvesDataNs (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52
      (SchemesCurvesListsNs2.schemeDef_16 S q).ideal (SchemesCurvesListsNs2.schemeDef_16 S q).mult
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary)
    (D : SchemesCurvesNs654 q s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hspec : SchemesCurvesNs880 P j₁ (h_step_hyp_1106 j₁) h_step_hyp_42468)
    (hV : S.CoreArithmeticModelNs) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).CoreArithmeticModelNs)
    (hj : j₁ < (s.boundary s.length).length)
    (h_eq_hyp_9708 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.schemesCurvesDef_12 = ⊤)
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hdim : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim ≤ T.dim) :
    Nonempty (SchemesCurvesNs654 q s'.schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => h_step_hyp_1106 i S') S s [] 0
        j₁).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  classical
  set h_eq_hyp_7166 := (s.boundary s.length).get ⟨j₁, hj⟩ with h_step_hyp_3690
  have h_step_hyp_57948 : s.schemesCurvesDef_138.schemesCurvesDef_52 s.schemesCurvesDef_138.length = s.toSchemesCurvesNs430.proj s.length :=
    SchemesCurvesNs936.SchemesCurvesNs430.abs_eq_lem_860 s.toSchemesCurvesNs430 s.length
  have PolynomialRingsNs954 : ∀ y : ↥(s.obj s.length), y ∈ h_eq_hyp_7166.support →
      ∀ x'' : ↥X', q x'' ≠ (s.toSchemesCurvesNs430.proj s.length) y := by
    intro y hy x'' hxy
    have hpb := D.schemes_curves_prop_lem_648
    have hcomm : (s.schemesCurvesDef_138.schemesCurvesDef_52 s.schemesCurvesDef_138.length) y = q x'' :=
      (apply_congr h_step_hyp_57948 y).trans hxy.symm
    obtain ⟨w, hw1, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y x'' hcomm
    have h3 := apply_congr hpb.isoPullback_inv_fst w
    have h1 : D.schemesCurvesDef_12 (hpb.isoPullback.inv w) = y := h3.trans hw1
    have h4 : (hpb.isoPullback.inv w) ∈ (h_eq_hyp_7166.comap D.schemesCurvesDef_12).support :=
      Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr (supp_mem_of_ideal_lem_18 h1 hy)
    exact supp_prop_of_ideal_scheme_lem_4 h_eq_hyp_9708 _ h4
  have hb : (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary = s.boundary s.length := by
    rw [SchemesCurvesNs936.SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4]
    simp
  have hj' : j₁ < (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary.length := by
    rw [hb]; exact hj
  have h_eq_hyp_5016 : (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0).boundary.get ⟨j₁, hj'⟩ = h_eq_hyp_7166 := by
    rw [h_step_hyp_3690]
    have hgen : ∀ (L L' : List (s.obj s.length).IdealSheafData), L = L' →
        ∀ (h1 : j₁ < L.length) (h2 : j₁ < L'.length), L.get ⟨j₁, h1⟩ = L'.get ⟨j₁, h2⟩ := by
      rintro L L' rfl h1 h2
      rfl
    exact hgen _ _ hb hj' hj
  have h_mem_hyp_3058 := SchemesCurvesNs936.SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 S hV hm hO s hft [] 0 hVc
  have h_step_hyp_40508 := SchemesCurvesNs936.SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S hV hm hO s hft [] 0 hVc
  obtain ⟨CoreArithmeticNs1746, matrix_det_ne_zero_of_lin_indep_lem_4, -, hD0, prop_fld_860, h_step_hyp_51748, h_step_hyp_4390, -, -⟩ :=
    hspec.shape (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0) hVc hP h_mem_hyp_3058 h_step_hyp_40508 hj'
  have val_fld_1348 : ∀ r : ℕ,
      r ≤ (h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).length →
      ∀ z : ↥((h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).IsAbsEqPred4 r),
        z ∈ (CoreArithmeticNs1746 r).support →
        ((h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).schemesCurvesDef_52 r) z
          ∈ h_eq_hyp_7166.support := by
    intro r
    induction r with
    | zero =>
      intro _ z hz
      rw [hD0, h_eq_hyp_5016] at hz
      exact supp_mem_of_ideal_lem_18 (apply_congr (SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_120 _) z)
        (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hz)
    | succ r ih =>
      intro hr z hz
      have h_step_hyp_37146 : r < (h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).length := hr
      have hmem : ((h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).schemesCurvesDef_78 r) z
          ∈ (CoreArithmeticNs1746 r).support := by
        by_cases hc : matrix_det_ne_zero_of_lin_indep_lem_4 = true ∧ r = 0
        · obtain ⟨hb1, hb2⟩ := hc
          subst hb2
          obtain ⟨-, -, hD1⟩ := h_step_hyp_51748 hb1
          have hz' : z ∈ (CoreArithmeticNs1746 1).support := hz
          rw [hD1] at hz'
          exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hz'
        · rw [h_step_hyp_4390 r h_step_hyp_37146 hc] at hz
          exact SchemesCurvesNs936.supp_subset_of_ideal_scheme_lem_30 _ _ _ hz
      have hnext := ih (le_of_lt h_step_hyp_37146) _ hmem
      exact supp_mem_of_ideal_lem_18 (apply_congr (SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_3602 _ r) z) hnext
  have h_step_hyp_60468 : ∀ nn : SchemesCurvesNs936.SchemesCurvesNs430 (s.obj s.length),
      nn = SchemesCurvesNs936.SchemesCurvesNs430.schemesCurvesDef_538
        (h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).toSchemesCurvesNs174 →
      ∀ (r : ℕ) (z : ↥(nn.obj r)), z ∈ (nn.center r).support → r < nn.length →
        (nn.proj r) z ∈ h_eq_hyp_7166.support := by
    rintro nn rfl r z hz hr
    have hr' : r < (h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).length := hr
    have hz2 : z ∈ ((h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).center r).support :=
      hz
    have hmem := val_fld_1348 r (le_of_lt hr') z (prop_fld_860 r hr' hz2)
    exact supp_mem_of_ideal_lem_18 (apply_congr (SchemesCurvesNs936.SchemesCurvesNs430.abs_eq_lem_490
      (h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).toSchemesCurvesNs174 r) z) hmem
  have c : SchemesCurvesNs936.SchemesCurvesNs654 q s'.schemesCurvesDef_28 s.schemesCurvesDef_28 := by
    rw [← SchemesCurvesNs936.SchemesCurvesDataNs.schemes_curves_eq_lem_406 s,
        ← SchemesCurvesNs936.SchemesCurvesDataNs.schemes_curves_eq_lem_406 s']
    exact D
  have hcd : ∀ (tt : SchemesCurvesNs936.SchemesCurvesDataNs (s.proj s.length ≫ S.schemesCurvesDef_52)
      (s.ideal s.length) S.mult (s.boundary s.length)),
      (s.schemesCurvesDef_40 tt hinv).schemesCurvesDef_28 = (s.toSchemesCurvesNs430.schemesCurvesDef_40 tt.toSchemesCurvesNs430).schemesCurvesDef_28 := fun tt =>
    congrArg SchemesCurvesNs936.SchemesCurvesNs430.schemesCurvesDef_28
      ((SchemesCurvesNs936.SchemesCurvesDataNs.schemes_curves_eq_lem_806 s tt hinv).trans rfl)
  have main : ∀ (tt : SchemesCurvesNs936.SchemesCurvesDataNs (s.proj s.length ≫ S.schemesCurvesDef_52)
        (s.ideal s.length) S.mult (s.boundary s.length)),
      tt.toSchemesCurvesNs430 = SchemesCurvesNs936.SchemesCurvesNs430.schemesCurvesDef_538
        (h_step_hyp_1106 j₁ (SchemesCurvesNs936.SchemesCurvesNs504.idealDef_54 S s hft [] 0)).toSchemesCurvesNs174 →
      Nonempty (SchemesCurvesNs936.SchemesCurvesNs654 q s'.schemesCurvesDef_138.toSchemesCurvesNs174
        (s.schemesCurvesDef_40 tt hinv).schemesCurvesDef_138.toSchemesCurvesNs174) := by
    intro tt h_ne_hyp_304
    have core_arithmetic_mem_lem_832 := h_step_hyp_60468 tt.toSchemesCurvesNs430 h_ne_hyp_304
    rw [SchemesCurvesNs936.SchemesCurvesDataNs.schemes_curves_eq_lem_406 s',
        SchemesCurvesNs936.SchemesCurvesDataNs.schemes_curves_eq_lem_406 (s.schemesCurvesDef_40 tt hinv), hcd tt]
    refine SchemesCurvesNs936.SchemesCurvesNs654.schemes_curves_nonempty_of_supp_scheme_lem q s'.toSchemesCurvesNs430 s.toSchemesCurvesNs430
      tt.toSchemesCurvesNs430 c ?_
    intro i hi1 norm_le_lem_352 z hz x'' hx
    rcases eq_or_lt_of_le hi1 with he | hlt
    · subst he
      rw [SchemesCurvesNs936.SchemesCurvesNs430.schemes_curves_eq_lem_2336] at hz
      rw [SchemesCurvesNs936.SchemesCurvesNs430.schemes_curves_eq_lem_236 _ _ (le_refl _)] at hx
      have matrix_linear_eq_lem_13028 := Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hz
      have hz2 := Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp matrix_linear_eq_lem_13028
      have hy := core_arithmetic_mem_lem_832 0 _ hz2 (by omega)
      exact schemes_curves_not_of_ideal_supp_lem_6 q (s.toSchemesCurvesNs430.proj s.length) h_eq_hyp_7166 PolynomialRingsNs954 _ z x'' hx
        (supp_mem_of_ideal_lem_18 (schemes_curves_eq_of_scheme_lem_454 _ _).symm hy)
    · rw [SchemesCurvesNs936.SchemesCurvesNs430.schemes_curves_eq_lem_2042 _ _ hlt] at hz
      rw [SchemesCurvesNs936.SchemesCurvesNs430.schemes_curves_eq_lem_824 _ _ hlt] at hx
      have matrix_linear_eq_lem_13028 := Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hz
      have hy := core_arithmetic_mem_lem_832 (i - s.toSchemesCurvesNs430.length) _ matrix_linear_eq_lem_13028 (by omega)
      exact schemes_curves_not_of_ideal_supp_lem_12 q (s.toSchemesCurvesNs430.proj s.length) h_eq_hyp_7166 PolynomialRingsNs954 _
        (tt.toSchemesCurvesNs430.proj (i - s.toSchemesCurvesNs430.length)) z x'' hx hy
  obtain ⟨artin_galois_eq_lem_782, heq, -⟩ := SchemesCurvesNs936.SchemesCurvesNs182.schemes_curves_prop_lem_126 h_eq_hyp_2502 hinv T P h_step_hyp_1106 h_step_hyp_42468 j₁ hspec
      (fun S' _ i => h_step_hyp_1106 i S') (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdim hP hVc
      (by simpa using hj) (fun derivCoeffNatDegDef h_coeff_ne_zero_hyp_14 => SchemesCurvesNs936.SchemesCurvesNs384.supp_mem_lem_14 S s derivCoeffNatDegDef h_coeff_ne_zero_hyp_14)
  rw [heq]
  exact main _ (SchemesCurvesNs936.SchemesCurvesNs430.schemes_curves_eq_lem_3180 _ _ _ _ _ _)

def schemeDef_278
    (P : ℕ → Prop) (h_step_hyp_1106 : ℕ → SchemesCurvesNs54.{u}) (h_step_hyp_42468 : SchemesCurvesNs54.{u}) (j₁ : ℕ)
    (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (s' : SchemesCurvesDataNs (SchemesCurvesListsNs2.schemeDef_16 S q).schemesCurvesDef_52
      (SchemesCurvesListsNs2.schemeDef_16 S q).ideal (SchemesCurvesListsNs2.schemeDef_16 S q).mult
      (SchemesCurvesListsNs2.schemeDef_16 S q).boundary)
    (D : SchemesCurvesNs654 q s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (hspec : SchemesCurvesNs880 P j₁ (h_step_hyp_1106 j₁) h_step_hyp_42468)
    (hV : S.CoreArithmeticModelNs) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, idealIdealDef_62 S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).CoreArithmeticModelNs)
    (hj : j₁ < (s.boundary s.length).length)
    (h_eq_hyp_9708 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.schemesCurvesDef_12 = ⊤)
    (hinv : IdealSchemeStruct56.{u}) (T : SchemesCurvesNs932.{u})
    (hdim : (SchemesCurvesNs504.idealDef_54 S s hft [] 0).dim ≤ T.dim) :
    SchemesCurvesNs654 q s'.schemesCurvesDef_138.toSchemesCurvesNs174
      (SchemesCurvesNs346.idealDef_188 hinv T (fun S' _ i => h_step_hyp_1106 i S') S s [] 0
        j₁).schemesCurvesDef_138.toSchemesCurvesNs174 :=
  (schemes_curves_prop_of_scheme_lem_332 P h_step_hyp_1106 h_step_hyp_42468 j₁ S q s s' D hft h_eq_hyp_2502 hspec hV hm hO hP hVc hj h_eq_hyp_9708
    hinv T hdim).some

end SchemesCurvesNs556

end SchemesCurvesNs936

end
