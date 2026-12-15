import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936CombinationAbsExistsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqAbs
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealAbs20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransport
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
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

section IsMatrixLinearExistsPred78

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def SchemesCurvesNs590.idealAbsDef_4 (t : SchemesCurvesNs590 p J μ E) (N : X.IdealSheafData) (c : ℕ) :
    ∀ i : ℕ, (t.IsAbsEqPred4 i).IdealSheafData
  | 0 => N.comap t.isoZero.hom
  | i + 1 =>
      mvpolyPolyDef_18 ((SchemesCurvesNs590.idealAbsDef_4 t N c i).comap (t.schemesCurvesDef_78 i)) (t.mvpoly_poly_tot_deg_ne_zero_lem_28 i) c

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_238 (t : SchemesCurvesNs590 p J μ E) (N : X.IdealSheafData)
    (c : ℕ) : SchemesCurvesNs590.idealAbsDef_4 t N c 0 = N.comap t.isoZero.hom :=
  rfl

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_184 (t : SchemesCurvesNs590 p J μ E) (N : X.IdealSheafData)
    (c i : ℕ) :
    SchemesCurvesNs590.idealAbsDef_4 t N c (i + 1) =
      mvpolyPolyDef_18 ((SchemesCurvesNs590.idealAbsDef_4 t N c i).comap (t.schemesCurvesDef_78 i)) (t.mvpoly_poly_tot_deg_ne_zero_lem_28 i) c :=
  rfl

def SchemesCurvesNs590.idealAbsDef_26 (t : SchemesCurvesNs590 p J μ E) (M : X.IdealSheafData) (a c : ℕ) :
    ∀ i : ℕ, (t.IsAbsEqPred4 i).IdealSheafData
  | 0 => M.comap t.isoZero.hom
  | i + 1 =>
      mvpolyPolyDef_18 ((SchemesCurvesNs590.idealAbsDef_26 t M a c i).comap (t.schemesCurvesDef_78 i) * t.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ c)
        (t.mvpoly_poly_tot_deg_ne_zero_lem_28 i) a

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_268 (t : SchemesCurvesNs590 p J μ E) (M : X.IdealSheafData)
    (a c : ℕ) : SchemesCurvesNs590.idealAbsDef_26 t M a c 0 = M.comap t.isoZero.hom :=
  rfl

@[simp]
theorem SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_412 (t : SchemesCurvesNs590 p J μ E) (M : X.IdealSheafData)
    (a c i : ℕ) :
    SchemesCurvesNs590.idealAbsDef_26 t M a c (i + 1) =
      mvpolyPolyDef_18 ((SchemesCurvesNs590.idealAbsDef_26 t M a c i).comap (t.schemesCurvesDef_78 i) * t.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ c)
        (t.mvpoly_poly_tot_deg_ne_zero_lem_28 i) a :=
  rfl

end IsMatrixLinearExistsPred78

section h_step_hyp_6352

theorem schemes_curves_le_of_ideal_lem_134 {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {N : T.scheme.IdealSheafData} {s : ℕ} (hs : 1 ≤ s)
    (h_step_hyp_30152 : ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, idealIdealDef_62 N x ≤ (s : ℕ∞)) :
    (T.idealDef_284 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).CoreArithmeticModelNs ∧
      ∀ x : ↥T.scheme, idealIdealDef_62 (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := by
  have hcz : CharZero T.base := hT.charZero
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := hT.smooth
  have hle : ∀ x : ↥T.scheme,
      idealIdealDef_62 (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := fun x =>
    schemes_curves_le_of_ideal_lem_138 T.base T.schemesCurvesDef_52 N T.ideal T.mult s h_step_hyp_30152 x
  have hsub : (↑(N ^ T.mult ⊔ T.ideal ^ s).support : Set ↥T.scheme) ⊆
      (↑T.ideal.support : Set ↥T.scheme) := by
    intro x hx
    by_contra hc
    have h0 : idealIdealDef_62 T.ideal x = 0 := (supp_iff_of_ideal_lem_4 T.ideal x).2 hc
    have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 (N ^ T.mult ⊔ T.ideal ^ s) x :=
      (supp_iff_of_ideal_lem_12 (N ^ T.mult ⊔ T.ideal ^ s) x).2 hx
    rw [schemes_curves_eq_of_ideal_lem_340 T.base T.schemesCurvesDef_52 N T.ideal T.mult s x] at h1
    have h2 : (1 : ℕ∞) ≤ (s : ℕ∞) * idealIdealDef_62 T.ideal x := le_trans h1 (min_le_right _ _)
    rw [h0, mul_zero] at h2
    simp at h2
  have hnz : SchemesCurvesNs420 (N ^ T.mult ⊔ T.ideal ^ s) := by
    rw [supp_iff_of_ideal_scheme_lem]
    intro Z IsConvexMeasureExistsPred82 h_subset_hyp_34
    exact (supp_iff_of_ideal_scheme_lem T.ideal).1 hT.val_fld_2740 Z IsConvexMeasureExistsPred82 (h_subset_hyp_34.trans hsub)
  have h_step_hyp_6248 : 1 ≤ T.mult * s := by
    have h := Nat.mul_le_mul hT.one_le_mult hs
    simpa using h
  exact ⟨{ charZero := hT.charZero
           val_fld_6262 := hT.val_fld_6262
           val_fld_2740 := hnz
           one_le_mult := h_step_hyp_6248
           quasiCompact := hT.quasiCompact
           smooth := hT.smooth
           val_fld_1686 := hT.val_fld_1686 }, hle⟩

theorem schemes_curves_eq_of_ideal_lem_270 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {M N : T.scheme.IdealSheafData} (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_hyp_30152 : ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, idealIdealDef_62 N x ≤ (s : ℕ∞))
    (t : SchemesCurvesNs590 T.schemesCurvesDef_52 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i =
        SchemesCurvesNs590.idealAbsDef_4 t N s i ^ T.mult ⊔
          SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i ^ s ∧
      SchemesCurvesNs874 (t.boundary i) (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i)
        (SchemesCurvesNs590.idealAbsDef_26 t M T.mult s i) (SchemesCurvesNs590.idealAbsDef_4 t N s i) ∧
      ∀ x ∈ IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) T.mult,
        idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s i) x ≤ (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have h_step_hyp_27988 : IsIdealSuppSchemeMemPred.{u} := ideal_scheme_eq_lem_54
  have h_eq_hyp_9550 : IsIdealSuppSchemeEqPred.{u} :=
    schemes_curves_prop_lem_592 hG.val_fld_4510
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hT' := (schemes_curves_le_of_ideal_lem_134 hT hs h_step_hyp_30152).1
  have key : ∀ j : ℕ, j ≤ t.length →
      (t.ideal j = SchemesCurvesNs590.idealAbsDef_4 t N s j ^ T.mult ⊔
          SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult j ^ s ∧
        SchemesCurvesNs874 (t.boundary j) (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult j)
          (SchemesCurvesNs590.idealAbsDef_26 t M T.mult s j) (SchemesCurvesNs590.idealAbsDef_4 t N s j) ∧
        ∀ x ∈ IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult j) T.mult,
          idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s j) x ≤ (s : ℕ∞)) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [t.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_238, SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_310,
            Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
            Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
        · rw [t.boundary_zero, SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_310, SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_268,
            SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_238]
          exact hsplit.ideal_eq_lem_4 t.isoZero
        · intro x hx
          have h1 : (T.mult : ℕ∞) ≤ idealIdealDef_62 (T.ideal.comap t.isoZero.hom) x :=
            (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 hx
          rw [schemes_curves_eq_of_ideal_scheme_lem_1114] at h1
          have h2 := h_step_hyp_30152 _ ((schemes_curves_iff_of_ideal_lem_38 _ _ _).2 h1)
          show idealIdealDef_62 (N.comap t.isoZero.hom) x ≤ (s : ℕ∞)
          rw [schemes_curves_eq_of_ideal_scheme_lem_1114]
          exact h2
    | succ n ih =>
        intro hn
        have hn' : n < t.length := hn
        obtain ⟨ih1, ih2, ih3⟩ := ih (le_of_lt hn')
        have hbl : SchemesCurvesNs742 (t.schemesCurvesDef_78 n) (t.center n) := t.schemes_curves_prop_lem_1402 n hn'
        have h_step_hyp_41356 : idealIdealSchemeDef_24 (t.schemesCurvesDef_78 n) (t.center n) = t.mvpoly_poly_tot_deg_ne_zero_lem_28 n := by
          rw [SchemesCurvesNs590.ideal_eq_lem_180, schemes_curves_eq_of_ideal_scheme_lem_404]
        have h_step_hyp_6252 : SchemesCurvesNs714 (t.mvpoly_poly_tot_deg_ne_zero_lem_28 n) := by
          rw [← h_step_hyp_41356]
          exact schemes_curves_prop_of_ideal_scheme_lem_522 hbl
        have h_eq_hyp_5220 := SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 h_step_hyp_27988 hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (SchemesCurvesNs590.schemesCurvesDef_454 t n) :=
          SchemesCurvesNs590.schemes_curves_prop_lem_730 h_step_hyp_27988 hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (SchemesCurvesNs590.schemesCurvesDef_454 t (n + 1)) :=
          SchemesCurvesNs590.schemes_curves_prop_lem_730 h_step_hyp_27988 hT' t (n + 1) hn
        have : AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 (n + 1)) :=
          SchemesCurvesNs590.schemes_curves_prop_lem_112 h_step_hyp_27988 hT' t (n + 1) hn
        have h_step_hyp_37112 : AlgebraicGeometry.Smooth
            ((t.center n).subschemeι ≫ SchemesCurvesNs590.schemesCurvesDef_454 t n) := by
          rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
          exact t.schemes_curves_subset_lem_8 n hn'
        have h_step_hyp_54228 : SchemesCurvesBaseNs2 (SchemesCurvesNs590.schemesCurvesDef_454 t n) (t.center n) (t.boundary n) := by
          rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
          exact t.schemes_curves_subset_lem n hn'
        have hcos : IsIdealAbsIdealIffPred2 (t.ideal n) (T.mult * s)
            = IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_4 t N s n) s ∩
              IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult n) T.mult := by
          rw [ih1]
          exact schemes_curves_eq_of_ideal_lem_534 T.base (SchemesCurvesNs590.schemesCurvesDef_454 t n) _ _ hm hs
        have h_mem_hyp_714 : ∀ x ∈ (t.center n).support,
            idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s n) x = (s : ℕ∞) := by
          intro x hx
          have hx1 := t.prop_fld_1038 n hn' hx
          rw [hcos] at hx1
          exact le_antisymm (ih3 x hx1.2) ((schemes_curves_iff_of_ideal_lem_38 _ _ _).1 hx1.1)
        have h_eq_hyp_3170 : (↑(t.center n).support : Set ↥(t.IsAbsEqPred4 n))
            ⊆ IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult n) T.mult := by
          intro x hx
          have hx1 := t.prop_fld_1038 n hn' hx
          rw [hcos] at hx1
          exact hx1.2
        have h_abs_le_hyp_186 : SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult n ≤ t.center n ^ T.mult :=
          schemes_curves_le_of_ideal_supp_lem_8 (SchemesCurvesNs590.schemesCurvesDef_454 t n) (t.center n) _ (t.boundary n)
            h_step_hyp_54228 T.mult h_eq_hyp_3170
        have h_eq_hyp_76 : SchemesCurvesNs590.idealAbsDef_4 t N s n ≤ t.center n ^ s := by
          refine schemes_curves_le_of_ideal_supp_lem_8 (SchemesCurvesNs590.schemesCurvesDef_454 t n) (t.center n) _
            (t.boundary n) h_step_hyp_54228 s ?_
          intro x hx
          exact (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 (le_of_eq (h_mem_hyp_714 x hx).symm)
        have h_exists_hyp_22 : ∃ B : (t.IsAbsEqPred4 (n + 1)).IdealSheafData, t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ T.mult * B
            = (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult n).comap (t.schemesCurvesDef_78 n) := by
          refine (h_step_hyp_6252.pow T.mult).abelian_heights_exists_lem_114 ?_
          rw [← h_step_hyp_41356]
          exact schemes_curves_le_of_ideal_lem_94 (t.schemesCurvesDef_78 n) h_abs_le_hyp_186
        have h_exists_hyp_142 : ∃ B : (t.IsAbsEqPred4 (n + 1)).IdealSheafData, t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ s * B
            = (SchemesCurvesNs590.idealAbsDef_4 t N s n).comap (t.schemesCurvesDef_78 n) := by
          refine (h_step_hyp_6252.pow s).abelian_heights_exists_lem_114 ?_
          rw [← h_step_hyp_41356]
          exact schemes_curves_le_of_ideal_lem_94 (t.schemesCurvesDef_78 n) h_eq_hyp_76
        have h_step_hyp_28300 : t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ T.mult *
            SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult (n + 1)
            = (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult n).comap (t.schemesCurvesDef_78 n) := by
          rw [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_324]
          exact schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ h_exists_hyp_22
        have h_step_hyp_35996 : t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ s * SchemesCurvesNs590.idealAbsDef_4 t N s (n + 1)
            = (SchemesCurvesNs590.idealAbsDef_4 t N s n).comap (t.schemesCurvesDef_78 n) := by
          rw [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_184]
          exact schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ h_exists_hyp_142
        have h_step_hyp_22518 : idealIdealSchemeDef_24 (t.schemesCurvesDef_78 n) (t.center n) ^ T.mult *
            SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult (n + 1)
            = (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult n).comap (t.schemesCurvesDef_78 n) := by
          rw [h_step_hyp_41356]
          exact h_step_hyp_28300
        have h_step_hyp_25080 : idealIdealSchemeDef_24 (t.schemesCurvesDef_78 n) (t.center n) ^ s *
            SchemesCurvesNs590.idealAbsDef_4 t N s (n + 1)
            = (SchemesCurvesNs590.idealAbsDef_4 t N s n).comap (t.schemesCurvesDef_78 n) := by
          rw [h_step_hyp_41356]
          exact h_step_hyp_35996
        have h_exists_hyp_418 : ∃ CoreArithmeticNs966 : (t.IsAbsEqPred4 (n + 1)).IdealSheafData,
            idealIdealSchemeDef_24 (t.schemesCurvesDef_78 n) (t.center n) ^ T.mult * CoreArithmeticNs966
              = (SchemesCurvesNs590.idealAbsDef_26 t M T.mult s n).comap (t.schemesCurvesDef_78 n) *
                idealIdealSchemeDef_24 (t.schemesCurvesDef_78 n) (t.center n) ^ s :=
          schemes_curves_prop_of_ideal_supp_lem_6 hG _ h_eq_hyp_5220 (t.center n) h_step_hyp_37112 h_step_hyp_54228 _
            (t.schemesCurvesDef_78 n) hbl _ _ _ T.mult s ih2 h_eq_hyp_3170 h_mem_hyp_714 _ h_step_hyp_22518 _ h_step_hyp_25080
        have h_step_hyp_32220 : t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ T.mult * SchemesCurvesNs590.idealAbsDef_26 t M T.mult s (n + 1)
            = (SchemesCurvesNs590.idealAbsDef_26 t M T.mult s n).comap (t.schemesCurvesDef_78 n) *
              t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ s := by
          rw [SchemesCurvesNs590.schemes_curves_eq_of_ideal_lem_412]
          refine schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ ?_
          obtain ⟨CoreArithmeticNs966, h_compact_hyp_6⟩ := h_exists_hyp_418
          refine ⟨CoreArithmeticNs966, ?_⟩
          rw [← h_step_hyp_41356]
          exact h_compact_hyp_6
        have h_step_hyp_45368 : idealIdealSchemeDef_24 (t.schemesCurvesDef_78 n) (t.center n) ^ T.mult *
            SchemesCurvesNs590.idealAbsDef_26 t M T.mult s (n + 1)
            = (SchemesCurvesNs590.idealAbsDef_26 t M T.mult s n).comap (t.schemesCurvesDef_78 n) *
              idealIdealSchemeDef_24 (t.schemesCurvesDef_78 n) (t.center n) ^ s := by
          rw [h_step_hyp_41356]
          exact h_step_hyp_32220
        refine ⟨?_, ?_, ?_⟩
        · have h_step_hyp_49064 : t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ (T.mult * s) * t.ideal (n + 1)
              = (t.ideal n).comap (t.schemesCurvesDef_78 n) := by
            rw [← h_step_hyp_41356]
            exact t.prop_fld_1732 n hn'
          have h_step_hyp_41612 : t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ (T.mult * s) * t.ideal (n + 1)
              = t.mvpoly_poly_tot_deg_ne_zero_lem_28 n ^ (T.mult * s) *
                (SchemesCurvesNs590.idealAbsDef_4 t N s (n + 1) ^ T.mult ⊔
                  SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult (n + 1) ^ s) := by
            rw [h_step_hyp_49064, ih1, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
              Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← h_step_hyp_35996, ← h_step_hyp_28300, mul_pow, mul_pow, ← pow_mul,
              ← pow_mul, Scheme.IdealSheafData.mul_inf, Nat.mul_comm s T.mult]
          exact (h_step_hyp_6252.pow (T.mult * s)).schemes_curves_eq_of_ideal_lem_188 h_step_hyp_41612
        · rw [t.prop_fld_34 n hn']
          exact schemes_curves_prop_of_ideal_supp_lem_78 hG _ h_eq_hyp_5220 (t.center n) h_step_hyp_37112 h_step_hyp_54228 _
            (t.schemesCurvesDef_78 n) hbl _ _ _ T.mult s ih2 h_eq_hyp_3170 h_mem_hyp_714 _ h_step_hyp_22518 _ h_step_hyp_25080 _ h_step_hyp_45368
        · intro x hx
          by_cases hxE : x ∈ (idealIdealSchemeDef_24 (t.schemesCurvesDef_78 n) (t.center n)).support
          · exact hG.prop_fld_1864 _ h_eq_hyp_5220 (t.center n) h_step_hyp_37112 h_step_hyp_54228 _
              (t.schemesCurvesDef_78 n) hbl _ s h_mem_hyp_714 _ h_step_hyp_25080 x hxE
          · have hcs : IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult (n + 1)) T.mult
                ⊆ ⇑(t.schemesCurvesDef_78 n) ⁻¹'
                  IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult n) T.mult :=
              schemes_curves_subset_of_ideal_supp_lem h_eq_hyp_9550 _ h_eq_hyp_5220 (t.center n) _ (t.schemesCurvesDef_78 n)
                hbl _ T.mult h_eq_hyp_3170 _ h_step_hyp_22518 T.mult le_rfl
            have hxP : (t.schemesCurvesDef_78 n) x ∈
                IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult n) T.mult := hcs hx
            have h_eq_hyp_3662 := ih3 _ hxP
            have hoff := hG.val_fld_4510.prop_fld_1662 _ h_eq_hyp_5220 _
              (t.schemesCurvesDef_78 n) (t.center n) hbl x hxE (SchemesCurvesNs590.idealAbsDef_4 t N s n)
            have h_step_hyp_20590 : idealIdealDef_62 ((SchemesCurvesNs590.idealAbsDef_4 t N s n).comap (t.schemesCurvesDef_78 n)) x
                = idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s n) ((t.schemesCurvesDef_78 n) x) := hoff
            have hx0 : idealIdealDef_62 (t.mvpoly_poly_tot_deg_ne_zero_lem_28 n) x = 0 := by
              rw [← h_step_hyp_41356]
              exact (supp_iff_of_ideal_lem_4 _ _).2 hxE
            have h_step_hyp_3796 :
                idealIdealDef_62 ((SchemesCurvesNs590.idealAbsDef_4 t N s n).comap (t.schemesCurvesDef_78 n)) x
                  = idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s (n + 1)) x := by
              rw [← h_step_hyp_35996, schemes_curves_eq_of_ideal_scheme_lem_602 T.base (SchemesCurvesNs590.schemesCurvesDef_454 t (n + 1)),
                schemes_curves_eq_of_ideal_scheme_lem_968 T.base (SchemesCurvesNs590.schemesCurvesDef_454 t (n + 1)), hx0, mul_zero, zero_add]
            rw [← h_step_hyp_3796, h_step_hyp_20590]
            exact h_eq_hyp_3662
  exact key i hi

theorem supp_mem_of_ideal_lem_20 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {M N : T.scheme.IdealSheafData} (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_hyp_30152 : ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, idealIdealDef_62 N x ≤ (s : ℕ∞))
    (t : SchemesCurvesNs590 T.schemesCurvesDef_52 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i < t.length) :
    (∀ x ∈ (t.center i).support,
        idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s i) x = (s : ℕ∞)) ∧
      (↑(t.center i).support : Set ↥(t.IsAbsEqPred4 i)) ⊆
        IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) T.mult ∧
      (∃ A : (t.IsAbsEqPred4 (i + 1)).IdealSheafData,
        t.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ T.mult * A =
          (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i).comap (t.schemesCurvesDef_78 i)) ∧
      (∃ B : (t.IsAbsEqPred4 (i + 1)).IdealSheafData,
        t.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ s * B =
          (SchemesCurvesNs590.idealAbsDef_4 t N s i).comap (t.schemesCurvesDef_78 i)) ∧
      (∃ C : (t.IsAbsEqPred4 (i + 1)).IdealSheafData,
        t.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ T.mult * C =
          (SchemesCurvesNs590.idealAbsDef_26 t M T.mult s i).comap (t.schemesCurvesDef_78 i) *
            t.mvpoly_poly_tot_deg_ne_zero_lem_28 i ^ s) := by
  classical
  have h_step_hyp_27988 : IsIdealSuppSchemeMemPred.{u} := ideal_scheme_eq_lem_54
  have h_le_hyp_10528 : (T.idealDef_284 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).CoreArithmeticModelNs :=
    (schemes_curves_le_of_ideal_lem_134 hT hs h_step_hyp_30152).1
  have h_step_hyp_33556 : ((T.idealDef_284 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).artinGaloisDef_40 t i).CoreArithmeticModelNs :=
    SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 h_step_hyp_27988 h_le_hyp_10528 t i (le_of_lt hi)
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.schemesCurvesDef_454 i) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_730 h_step_hyp_27988 h_le_hyp_10528 t i (le_of_lt hi)
  have h_step_hyp_18930 : AlgebraicGeometry.IsNoetherian (t.IsAbsEqPred4 (i + 1)) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 h_step_hyp_27988 h_le_hyp_10528 t (i + 1) hi
  obtain ⟨h_step_hyp_6372, h_step_hyp_5886, h_step_hyp_30474⟩ :=
    schemes_curves_eq_of_ideal_lem_270 hG hT hsplit hs h_step_hyp_30152 t i (le_of_lt hi)
  have h_step_hyp_41356 : t.mvpoly_poly_tot_deg_ne_zero_lem_28 i = idealIdealSchemeDef_24 (t.schemesCurvesDef_78 i) (t.center i) := by
    rw [SchemesCurvesNs590.ideal_eq_lem_180, schemes_curves_eq_of_ideal_scheme_lem_404]
  have hbl : SchemesCurvesNs742 (t.schemesCurvesDef_78 i) (t.center i) := t.schemes_curves_prop_lem_1402 i hi
  have h_step_hyp_56890 : SchemesCurvesBaseNs2 (t.schemesCurvesDef_454 i) (t.center i) (t.boundary i) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact t.schemes_curves_subset_lem i hi
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((t.center i).subschemeι ≫ t.schemesCurvesDef_454 i) := by
    rw [SchemesCurvesNs590.schemes_curves_eq_lem_2644]
    exact t.schemes_curves_subset_lem_8 i hi
  have key : ∀ x ∈ (t.center i).support,
      idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s i) x = (s : ℕ∞) ∧
        (T.mult : ℕ∞) ≤ idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) x := by
    intro x hx
    have hx0 : ((T.mult * s : ℕ) : ℕ∞) ≤ idealIdealDef_62 (t.ideal i) x :=
      (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 (t.prop_fld_1038 i hi hx)
    rw [h_step_hyp_6372, schemes_curves_eq_of_ideal_lem_340 T.base (t.schemesCurvesDef_454 i) _ _ _ _ x, le_min_iff,
      Nat.cast_mul] at hx0
    obtain ⟨h1, h2⟩ := hx0
    have h_eq_hyp_8490 : (s : ℕ∞) ≤ idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s i) x :=
      (schemes_curves_iff_lem_162 hT.one_le_mult s _).1 h1
    have h2' : (T.mult : ℕ∞) ≤ idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) x := by
      refine (schemes_curves_iff_lem_162 hs T.mult _).1 ?_
      rwa [mul_comm ((s : ℕ∞)) ((T.mult : ℕ∞))]
    exact ⟨le_antisymm (h_step_hyp_30474 x ((schemes_curves_iff_of_ideal_lem_38 _ _ _).2 h2')) h_eq_hyp_8490, h2'⟩
  have h_eq_hyp_3170 : (↑(t.center i).support : Set ↥(t.IsAbsEqPred4 i)) ⊆
      IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) T.mult := by
    intro x hx
    exact (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 (key x hx).2
  have h_mem_hyp_714 : (↑(t.center i).support : Set ↥(t.IsAbsEqPred4 i)) ⊆
      IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_4 t N s i) s := by
    intro x hx
    exact (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 (le_of_eq (key x hx).1.symm)
  have h_abs_le_hyp_186 : SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i ≤ t.center i ^ T.mult :=
    schemes_curves_le_of_ideal_supp_lem_8 (t.schemesCurvesDef_454 i) (t.center i)
      (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) (t.boundary i) h_step_hyp_56890 T.mult h_eq_hyp_3170
  have h_eq_hyp_76 : SchemesCurvesNs590.idealAbsDef_4 t N s i ≤ t.center i ^ s :=
    schemes_curves_le_of_ideal_supp_lem_8 (t.schemesCurvesDef_454 i) (t.center i)
      (SchemesCurvesNs590.idealAbsDef_4 t N s i) (t.boundary i) h_step_hyp_56890 s h_mem_hyp_714
  obtain ⟨B', hB', -⟩ := ideal_eq_lem_192 (t.schemesCurvesDef_78 i) (t.center i)
    (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) T.mult hbl h_abs_le_hyp_186
  obtain ⟨A', hA', -⟩ := ideal_eq_lem_192 (t.schemesCurvesDef_78 i) (t.center i)
    (SchemesCurvesNs590.idealAbsDef_4 t N s i) s hbl h_eq_hyp_76
  obtain ⟨C', hC'⟩ := schemes_curves_prop_of_ideal_supp_lem_6 hG _ h_step_hyp_33556
    (t.center i) polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_56890 (t.IsAbsEqPred4 (i + 1)) (t.schemesCurvesDef_78 i) hbl
    (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i)
    (SchemesCurvesNs590.idealAbsDef_26 t M T.mult s i)
    (SchemesCurvesNs590.idealAbsDef_4 t N s i) T.mult s h_step_hyp_5886 h_eq_hyp_3170
    (fun x hx => (key x hx).1) B' hB' A' hA'
  refine ⟨fun x hx => (key x hx).1, h_eq_hyp_3170, ⟨B', ?_⟩, ⟨A', ?_⟩, ⟨C', ?_⟩⟩
  · rw [h_step_hyp_41356]
    exact hB'
  · rw [h_step_hyp_41356]
    exact hA'
  · rw [h_step_hyp_41356]
    exact hC'

private theorem schemes_curves_eq_of_ideal_scheme_lem_386 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs590 p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    SchemesCurvesNs590.idealAbsDef_22 s I m i
      = ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430).idealAbsDef_8 I m i := by
  induction i with
  | zero =>
      exact (SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1130 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430) I m).symm
  | succ n ih =>
      have h2 := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_1014 ((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun h_step_hyp_49768 : (s.IsAbsEqPred4 n).IdealSheafData =>
          mvpolyPolyDef_18 (h_step_hyp_49768.comap (s.schemesCurvesDef_78 n)) (s.mvpoly_poly_tot_deg_ne_zero_lem_28 n) m) ih

private theorem schemes_curves_eq_of_ideal_scheme_lem_1144 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs590 p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    (SchemesCurvesNs590.idealAbsDef_22 s I m i).comap (s.schemesCurvesDef_78 i)
      = (((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430).idealAbsDef_8 I m i).comap
          (((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430).map i) :=
  congrArg (fun h_step_hyp_49768 : (s.IsAbsEqPred4 i).IdealSheafData => h_step_hyp_49768.comap (s.schemesCurvesDef_78 i))
    (schemes_curves_eq_of_ideal_scheme_lem_386 s I m i)

theorem schemes_curves_prop_of_ideal_lem_366 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) {M N : T.scheme.IdealSheafData}
    (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_hyp_30152 : ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, idealIdealDef_62 N x ≤ (s : ℕ∞))
    (t : SchemesCurvesNs590 T.schemesCurvesDef_52 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 t).toSchemesCurvesNs430.SchemesCurvesNs808 T.schemesCurvesDef_52 T.ideal T.mult
      T.boundary := by
  have ideal_mem_lem_130 := (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 t).schemes_curves_prop_of_ideal_scheme_lem_512
  refine ⟨?_, ?_, ideal_mem_lem_130.schemes_curves_subset_lem_8, ideal_mem_lem_130.schemes_curves_subset_lem⟩
  · intro i hi
    have hi' : i < t.length := hi
    obtain ⟨A, hA⟩ := (supp_mem_of_ideal_lem_20 hG hT hsplit hs h_step_hyp_30152 t i hi').2.2.1
    exact ⟨A, hA.trans (schemes_curves_eq_of_ideal_scheme_lem_1144 t T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < t.length := hi
    have hsub := (supp_mem_of_ideal_lem_20 hG hT hsplit hs h_step_hyp_30152 t i hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) x :=
      (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 (hsub hx)
    have he : idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult i) x
        = idealIdealDef_62 (((SchemesCurvesDataNs.schemes_curves_prop_lem_1118 t).toSchemesCurvesNs430).idealAbsDef_8 T.ideal T.mult i) x :=
      congrArg (fun h_step_hyp_49768 : (t.IsAbsEqPred4 i).IdealSheafData => idealIdealDef_62 h_step_hyp_49768 x)
        (schemes_curves_eq_of_ideal_scheme_lem_386 t T.ideal T.mult i)
    exact (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 (he ▸ h1)

theorem schemes_curves_prop_of_ideal_lem_38 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}}
    (hT : T.CoreArithmeticModelNs) {M N : T.scheme.IdealSheafData}
    (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_hyp_30152 : ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, idealIdealDef_62 N x ≤ (s : ℕ∞))
    (t : SchemesCurvesNs590 T.schemesCurvesDef_52 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hTop : (T.subst (t.IsAbsEqPred4 t.length) (t.schemesCurvesDef_454 t.length)
      (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult t.length) (t.boundary t.length)).CoreArithmeticModelNs) :
    IsIdealIdealExistsPred6 (t.boundary t.length)
        (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult t.length) =
        SchemesCurvesNs590.idealAbsDef_4 t N s t.length ∧
      idealIdealDef_36 (t.boundary t.length)
        (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult t.length) =
        SchemesCurvesNs590.idealAbsDef_26 t M T.mult s t.length := by
  have h_step_hyp_47738 := (schemes_curves_eq_of_ideal_lem_270 hG hT hsplit hs h_step_hyp_30152 t t.length le_rfl).2.1
  exact ⟨hG.schemes_curves_eq_of_ideal_scheme_lem_978 _ hTop _ _ h_step_hyp_47738, hG.schemes_curves_eq_of_ideal_lem_428 _ hTop _ _ h_step_hyp_47738⟩

theorem schemes_curves_mem_of_ideal_lem_74 (hG : SchemesCurvesNs656.{u}) {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs)
    {M N : T.scheme.IdealSheafData} (hsplit : SchemesCurvesNs874 T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (h_step_hyp_30152 : ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult, idealIdealDef_62 N x ≤ (s : ℕ∞))
    (t : SchemesCurvesNs590 T.schemesCurvesDef_52 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hempty : IsIdealAbsIdealIffPred2 (t.ideal t.length) (T.mult * s) = ∅) :
    ∀ x ∈ IsIdealAbsIdealIffPred2 (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult t.length) T.mult,
      idealIdealDef_62 (SchemesCurvesNs590.idealAbsDef_4 t N s t.length) x < (s : ℕ∞) := by
  classical
  have h_step_hyp_27988 : IsIdealSuppSchemeMemPred.{u} := ideal_scheme_eq_lem_54
  have h_le_hyp_10528 : (T.idealDef_284 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).CoreArithmeticModelNs :=
    (schemes_curves_le_of_ideal_lem_134 hT hs h_step_hyp_30152).1
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.schemesCurvesDef_454 t.length) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_730 h_step_hyp_27988 h_le_hyp_10528 t t.length le_rfl
  obtain ⟨h_ideal_norm_ideal_le_hyp_10, -, -⟩ := schemes_curves_eq_of_ideal_lem_270 hG hT hsplit hs h_step_hyp_30152 t t.length le_rfl
  rw [h_ideal_norm_ideal_le_hyp_10] at hempty
  exact (schemes_curves_iff_of_ideal_lem_14 T.base (t.schemesCurvesDef_454 t.length)
      (SchemesCurvesNs590.idealAbsDef_4 t N s t.length)
      (SchemesCurvesNs590.idealAbsDef_22 t T.ideal T.mult t.length) hT.one_le_mult hs).1 hempty

end h_step_hyp_6352

end SchemesCurvesNs936

end
