import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedIdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.CoreArithmetic.SchemesCurvesNs936CoreArithmeticLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs122

theorem schemes_curves_eq_of_scheme_lem_308 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    (T.schemeDef_92 Y k' q g).boundary.length = T.boundary.length :=
  SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_336 T Y k' q g

def schemeDef_118 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.schemeDef_92 Y k' q g).boundary.length :=
  schemeDef_28 T Y k' q g

@[simp]
theorem schemes_curves_eq_of_scheme_lem_462 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((schemeDef_118 T Y k' q g j : Fin (T.schemeDef_92 Y k' q g).boundary.length) : ℕ) = (j : ℕ) :=
  schemes_curves_eq_of_scheme_lem_576 T Y k' q g j

def schemeDef_240 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin (T.schemeDef_92 Y k' q g).boundary.length → Fin T.boundary.length :=
  Fin.cast (SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_336 T Y k' q g)

@[simp]
theorem schemes_curves_eq_of_scheme_lem_156 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.schemeDef_92 Y k' q g).boundary.length) :
    ((schemeDef_240 T Y k' q g j : Fin T.boundary.length) : ℕ) = (j : ℕ) :=
  rfl

@[simp]
theorem schemes_curves_eq_of_scheme_lem_664 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    schemeDef_240 T Y k' q g (schemeDef_118 T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [schemes_curves_eq_of_scheme_lem_156, schemes_curves_eq_of_scheme_lem_462]

@[simp]
theorem schemes_curves_eq_of_scheme_lem_196 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.schemeDef_92 Y k' q g).boundary.length) :
    schemeDef_118 T Y k' q g (schemeDef_240 T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [schemes_curves_eq_of_scheme_lem_462, schemes_curves_eq_of_scheme_lem_156]

def schemeDef_156 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.schemeDef_36 Y q g).boundary.length :=
  schemeDef_286 T Y q g

@[simp]
theorem schemes_curves_eq_of_scheme_lem_930 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((schemeDef_156 T Y q g j : Fin (T.schemeDef_36 Y q g).boundary.length) : ℕ) = (j : ℕ) :=
  schemes_curves_eq_of_scheme_lem_1128 T Y q g j

theorem schemes_curves_eq_lem_2538 (T : SchemesCurvesNs932.{u})
    (hT : SchemesCurvesNs50 T) (x : ↥T.scheme) (hx : x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult) :
    ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i : Fin T.boundary.length =>
          (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ := by
  obtain ⟨U, hxU, a, h_step_hyp_18768⟩ := hT.prop_fld_2180 x hx
  exact ⟨U, hxU, a, h_step_hyp_18768⟩

theorem schemes_curves_prop_lem_858 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h : ∀ x ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult,
      ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
        T.ideal.comap U.ι =
          (List.ofFn fun i : Fin T.boundary.length =>
            (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    SchemesCurvesNs50 T := by
  refine ⟨hV, ?_⟩
  intro x hx
  obtain ⟨U, hxU, a, h_step_hyp_18768⟩ := h x hx
  exact ⟨U, hxU, a, h_step_hyp_18768⟩

def IsSchemePropPred6 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop :=
  ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
    ∀ complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ h_step_hyp_44972 : IsOpen (⇑(idealIdealDef_14 (T.schemeDef_92 Y k' q g).boundary
          (Finset.image (schemeDef_118 T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
              (Finset.image (schemeDef_118 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).comap g =
          idealIdealSchemeDef_28 (T.schemeDef_92 Y k' q g).boundary
            (Finset.image (schemeDef_118 T Y k' q g) J)
            {C' | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
              (Finset.image (schemeDef_118 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_step_hyp_44972

structure SchemesCurvesNs648 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop where
  prop_fld_2118 : ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ mvpoly_poly_ideal_eq_lem_2 T.boundary J →
    ∀ complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ h_step_hyp_44972 : IsOpen (⇑(idealIdealDef_14 (T.schemeDef_92 Y k' q g).boundary
          (Finset.image (schemeDef_118 T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
              (Finset.image (schemeDef_118 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (idealIdealSchemeDef_28 T.boundary J 𝒞 complex_analytic_eq_lem_858).comap g =
          idealIdealSchemeDef_28 (T.schemeDef_92 Y k' q g).boundary
            (Finset.image (schemeDef_118 T Y k' q g) J)
            {C' | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
              (Finset.image (schemeDef_118 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_step_hyp_44972
  prop_fld_1708 : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary (Finset.image (schemeDef_118 T Y k' q g) J),
      ∃ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J, Set.MapsTo (⇑g) C' C ∧
        ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → g val_fld_48 = ξ
  prop_fld_514 : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J, ∀ y : ↥Y, g y ∈ C →
      ∃ C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary (Finset.image (schemeDef_118 T Y k' q g) J),
        y ∈ C' ∧
          ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → g val_fld_48 = ξ
  prop_fld_2350 : ∀ (I : T.scheme.IdealSheafData) (y : ↥Y), idealIdealDef_62 (I.comap g) y = idealIdealDef_62 I (g y)

theorem SchemesCurvesNs648.schemes_curves_prop_of_scheme_lem_668 {T : SchemesCurvesNs932.{u}} {Y : Scheme.{u}}
    {k' : Type u} [Field k'] {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme}
    (hP : SchemesCurvesNs648 T Y k' q g) : IsSchemePropPred6 T Y k' q g :=
  hP.prop_fld_2118

theorem schemes_curves_iff_of_ideal_scheme_lem_8 {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (I' : Y'.IdealSheafData) (m' : ℕ) (L' : List Y'.IdealSheafData) :
    (sum_eq_lem_20 I m L).Le (sum_eq_lem_20 I' m' L') ↔
      ((sum_eq_lem_20 I m L).ArtinGaloisFramesNs (sum_eq_lem_20 I' m' L') ∨
        (IsIdealAbsIdealExistsPred12 I m L = IsIdealAbsIdealExistsPred12 I' m' L' ∧ wittSubspaceDef_336 I m L = wittSubspaceDef_336 I' m' L' ∧
          IsSchemesCurvesLePred36 (idealDef_152 I m L) = IsSchemesCurvesLePred36 (idealDef_152 I' m' L'))) :=
  Iff.rfl

theorem schemes_curves_ne_zero_of_scheme_lem (h_step_hyp_60094 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (_hT : SchemesCurvesNs50 T)
    (h_step_hyp_9242 : SchemesCurvesNs50 (T.schemeDef_92 Y k' q g))
    (hP : SchemesCurvesNs648 T Y k' q g)
    (h0 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary ≠ 0) :
    IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0 ∧
      IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≤
        IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
          (T.schemeDef_92 Y k' q g).boundary := by
  obtain ⟨J', C', h_card_le_hyp_198, h_mem_hyp_2002, h_le_hyp_14824⟩ :=
    schemes_curves_exists_of_ideal_scheme_lem_20 (T.schemeDef_92 Y k' q g).ideal
      (T.schemeDef_92 Y k' q g).mult (T.schemeDef_92 Y k' q g).boundary h0
  have hinj : Function.Injective (schemeDef_240 T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg (fun z : Fin T.boundary.length => (z : ℕ)) hab
    simpa using h
  have matrix_eq_zero_lem_168 : Finset.image (schemeDef_118 T Y k' q g)
      (Finset.image (schemeDef_240 T Y k' q g) J') = J' := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rwa [schemes_curves_eq_of_scheme_lem_196]
    · intro hx
      exact Finset.mem_image.2 ⟨schemeDef_240 T Y k' q g x,
        Finset.mem_image.2 ⟨x, hx, rfl⟩, schemes_curves_eq_of_scheme_lem_196 T Y k' q g x⟩
  obtain ⟨C, hC, -, hgen⟩ :=
    hP.prop_fld_1708 (Finset.image (schemeDef_240 T Y k' q g) J') C'
      (by rw [matrix_eq_zero_lem_168]; exact h_mem_hyp_2002)
  have h4 : g (irred_prop_of_ideal_scheme_lem h_mem_hyp_2002).genericPoint
      = (irred_prop_of_ideal_scheme_lem hC).genericPoint :=
    hgen _ _ (schemes_curves_prop_of_ideal_scheme_lem_190 h_mem_hyp_2002)
      (schemes_curves_prop_of_ideal_scheme_lem_190 hC)
  have heq : idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' = idealIrredIdealDef_2 T.ideal C := by
    have e1 : idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C'
        = idealIdealDef_62 (T.schemeDef_92 Y k' q g).ideal
            (irred_prop_of_ideal_scheme_lem h_mem_hyp_2002).genericPoint :=
      schemes_curves_eq_of_ideal_scheme_lem_948 _ h_mem_hyp_2002
    have e2 : idealIdealDef_62 (T.schemeDef_92 Y k' q g).ideal
          (irred_prop_of_ideal_scheme_lem h_mem_hyp_2002).genericPoint
        = idealIdealDef_62 T.ideal (g (irred_prop_of_ideal_scheme_lem h_mem_hyp_2002).genericPoint) :=
      hP.prop_fld_2350 T.ideal _
    have matrix_linear_eq_lem_9940 : idealIrredIdealDef_2 T.ideal C
        = idealIdealDef_62 T.ideal (irred_prop_of_ideal_scheme_lem hC).genericPoint :=
      schemes_curves_eq_of_ideal_scheme_lem_948 _ hC
    rw [e1, e2, h4, matrix_linear_eq_lem_9940]
  have h_eq_hyp_3662 : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 T.ideal C := by
    have hx : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' := h_le_hyp_14824
    rw [heq] at hx
    exact hx
  have h_step_hyp_21098 : (Finset.image (schemeDef_240 T Y k' q g) J').card = J'.card :=
    Finset.card_image_of_injective J' hinj
  have h_step_hyp_40 : IsIdealPropPred14 T.ideal T.mult T.boundary
      (IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary)
      (Finset.image (schemeDef_240 T Y k' q g) J') C :=
    ⟨h_step_hyp_21098.trans h_card_le_hyp_198, hC, h_eq_hyp_3662⟩
  have matrix_linear_le_lem_796 : 1 ≤ IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary := Nat.pos_of_ne_zero h0
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsIdealPropPred14 T.ideal T.mult T.boundary r J C :=
    ⟨IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary, matrix_linear_le_lem_796,
      Finset.image (schemeDef_240 T Y k' q g) J', C, h_step_hyp_40⟩
  have hspec := schemes_curves_exists_of_ideal_scheme_lem_16 T.ideal T.mult T.boundary hex
  refine ⟨?_, hspec.2.2 _ matrix_linear_le_lem_796 _ _ h_step_hyp_40⟩
  have h1 := hspec.1
  omega

theorem schemes_curves_prop_of_scheme_lem_122 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : SchemesCurvesNs50 T)
    (hT' : SchemesCurvesNs50 (T.schemeDef_92 Y k' q g))
    (hP : SchemesCurvesNs648 T Y k' q g)
    (artin_galois_exists_of_submodule_matrix_lem : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
    (h0 : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    wittSubspaceDef_336 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary ≤ wittSubspaceDef_336 T.ideal T.mult T.boundary := by
  have h_deriv_hyp_28 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary ≠ 0 := by
    rw [artin_galois_exists_of_submodule_matrix_lem]
    exact h0
  obtain ⟨J', C', h_step_hyp_15172, h_le_hyp_14824⟩ := (schemes_curves_exists_lem_88 h_step_hyp_854 hT' h_deriv_hyp_28).1
  have h_card_hyp_86 :
      J'.card = IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
          (T.schemeDef_92 Y k' q g).boundary ∧
        C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary J' ∧
        ((T.schemeDef_92 Y k' q g).mult : ℕ∞) ≤
          idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' := h_step_hyp_15172
  obtain ⟨h_card_le_hyp_198, h_mem_hyp_1446, h_eq_hyp_3004⟩ := h_card_hyp_86
  have h_inj_hyp_172 : Function.Injective (schemeDef_240 T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg Fin.val hab
    rwa [schemes_curves_eq_of_scheme_lem_156, schemes_curves_eq_of_scheme_lem_156] at h
  have h_step_hyp_6472 : Finset.image (schemeDef_118 T Y k' q g)
      (Finset.image (schemeDef_240 T Y k' q g) J') = J' := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [schemes_curves_eq_of_scheme_lem_196]
      exact hb
    · intro hj
      exact Finset.mem_image.2 ⟨schemeDef_240 T Y k' q g j,
        Finset.mem_image.2 ⟨j, hj, rfl⟩, schemes_curves_eq_of_scheme_lem_196 T Y k' q g j⟩
  have hmem : C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
      (Finset.image (schemeDef_118 T Y k' q g) (Finset.image (schemeDef_240 T Y k' q g) J')) := by
    rw [h_step_hyp_6472]
    exact h_mem_hyp_1446
  obtain ⟨C, hC, h_step_hyp_32078, hgen⟩ :=
    hP.prop_fld_1708 (Finset.image (schemeDef_240 T Y k' q g) J') C' hmem
  have hg : g (irred_prop_of_ideal_scheme_lem h_mem_hyp_1446).genericPoint =
      (irred_prop_of_ideal_scheme_lem hC).genericPoint :=
    hgen _ _ (schemes_curves_prop_of_ideal_scheme_lem_190 h_mem_hyp_1446)
      (schemes_curves_prop_of_ideal_scheme_lem_190 hC)
  have h_step_hyp_30152 : idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' = idealIrredIdealDef_2 T.ideal C := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_948 (T.schemeDef_92 Y k' q g).ideal h_mem_hyp_1446,
      schemes_curves_eq_of_ideal_scheme_lem_948 T.ideal hC, ← hg]
    exact hP.prop_fld_2350 T.ideal (irred_prop_of_ideal_scheme_lem h_mem_hyp_1446).genericPoint
  have h_step_hyp_21098 : (Finset.image (schemeDef_240 T Y k' q g) J').card
      = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ h_inj_hyp_172, h_card_le_hyp_198]
    exact artin_galois_exists_of_submodule_matrix_lem
  have h_le_hyp_8150 : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 T.ideal C := by
    have hb := h_eq_hyp_3004
    rw [h_step_hyp_30152] at hb
    exact hb
  have h_step_hyp_17580 : IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
      (Finset.image (schemeDef_240 T Y k' q g) J') C :=
    And.intro h_step_hyp_21098 (And.intro hC h_le_hyp_8150)
  have h_card_le_hyp_212 := (schemes_curves_exists_lem_88 h_step_hyp_854 hT h0).2.1 _ _ h_step_hyp_17580
  rw [← h_le_hyp_14824, h_step_hyp_30152]
  exact h_card_le_hyp_212

private theorem schemes_curves_iff_of_ideal_scheme_lem_30 {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (I' : Y'.IdealSheafData) (m' : ℕ)
    (L' : List Y'.IdealSheafData) :
    (sum_eq_lem_20 I m L).ArtinGaloisFramesNs (sum_eq_lem_20 I' m' L') ↔
      (IsIdealAbsIdealExistsPred12 I m L < IsIdealAbsIdealExistsPred12 I' m' L' ∨
        (IsIdealAbsIdealExistsPred12 I m L = IsIdealAbsIdealExistsPred12 I' m' L' ∧
          (wittSubspaceDef_336 I' m' L' < wittSubspaceDef_336 I m L ∨
            (wittSubspaceDef_336 I m L = wittSubspaceDef_336 I' m' L' ∧
              List.Lex (· < ·) (IsSchemesCurvesLePred36 (idealDef_152 I m L))
                (IsSchemesCurvesLePred36 (idealDef_152 I' m' L')))))) :=
  Iff.rfl

private theorem inj_prop_of_scheme_lem_6 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Function.Injective (schemeDef_240 T Y k' q g) := by
  intro a b h
  apply Fin.val_injective
  rw [← schemes_curves_eq_of_scheme_lem_156 T Y k' q g a, ← schemes_curves_eq_of_scheme_lem_156 T Y k' q g b, h]

private theorem schemes_curves_prop_of_scheme_lem_484 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    StrictMono (schemeDef_118 T Y k' q g) := by
  intro a b hab
  have h : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
  rw [Fin.lt_def, schemes_curves_eq_of_scheme_lem_462, schemes_curves_eq_of_scheme_lem_462]
  exact h

private theorem schemes_curves_eq_of_scheme_lem_466 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    IsSchemesCurvesLePred36 (Finset.image (schemeDef_118 T Y k' q g) J) = IsSchemesCurvesLePred36 J := by
  rw [core_arithmetic_le_lem_3006 (schemeDef_118 T Y k' q g)
    (schemes_curves_prop_of_scheme_lem_484 T Y k' q g) J]
  simp only [schemes_curves_eq_of_scheme_lem_462]
  rfl

private theorem schemes_curves_prop_of_scheme_lem_468 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (hP : SchemesCurvesNs648 T Y k' q g) (J : Finset (Fin T.boundary.length))
    (C' : Set ↥Y) (C : Set ↥T.scheme)
    (hC' : C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
      (Finset.image (schemeDef_118 T Y k' q g) J))
    (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J)
    (hgen : ∀ (val_fld_48 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint val_fld_48 C' → IsGenericPoint ξ C → g val_fld_48 = ξ) :
    idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' = idealIrredIdealDef_2 T.ideal C := by
  have h1 := schemes_curves_eq_of_ideal_scheme_lem_948 (T.schemeDef_92 Y k' q g).ideal hC'
  have h2 := schemes_curves_eq_of_ideal_scheme_lem_948 T.ideal hC
  have hg := hgen (irred_prop_of_ideal_scheme_lem hC').genericPoint
      (irred_prop_of_ideal_scheme_lem hC).genericPoint
      (schemes_curves_prop_of_ideal_scheme_lem_190 hC')
      (schemes_curves_prop_of_ideal_scheme_lem_190 hC)
  have h3 := hP.prop_fld_2350 T.ideal (irred_prop_of_ideal_scheme_lem hC').genericPoint
  exact h1.trans (h3.trans ((congrArg (idealIdealDef_62 T.ideal) hg).trans h2.symm))

theorem schemes_curves_eq_zero_of_scheme_lem_18 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : SchemesCurvesNs50 T)
    (hT' : SchemesCurvesNs50 (T.schemeDef_92 Y k' q g))
    (hP : SchemesCurvesNs648 T Y k' q g) :
    IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary = 0 ∨
      (sum_eq_lem_20 T.ideal T.mult T.boundary).Le
        (sum_eq_lem_20 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
          (T.schemeDef_92 Y k' q g).boundary) := by
  by_cases h_deriv_hyp_28 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary = 0
  · exact Or.inl h_deriv_hyp_28
  refine Or.inr ?_
  obtain ⟨h0, hle⟩ := schemes_curves_ne_zero_of_scheme_lem h_step_hyp_854 T Y k' q g hT hT' hP h_deriv_hyp_28
  rw [schemes_curves_iff_of_ideal_scheme_lem_8, schemes_curves_iff_of_ideal_scheme_lem_30]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (Or.inl hlt)
  have h_eq_hyp_7606 := schemes_curves_prop_of_scheme_lem_122 h_step_hyp_854 T Y k' q g hT hT' hP heq.symm h0
  rcases lt_or_eq_of_le h_eq_hyp_7606 with h_lt_hyp_2150 | h_step_hyp_53228
  · exact Or.inl (Or.inr ⟨heq, Or.inl h_lt_hyp_2150⟩)
  have h_eq_hyp_8222 := schemes_curves_lt_lem_100 h_step_hyp_854 hT h0
  have h_eq_hyp_2644 := schemes_curves_lt_lem_100 h_step_hyp_854 hT' h_deriv_hyp_28
  have h_exists_hyp_334 : ∃ C : Set ↥Y,
      IsIdealPropPred14 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary
        (IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
          (T.schemeDef_92 Y k' q g).boundary)
        (idealDef_152 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
          (T.schemeDef_92 Y k' q g).boundary) C ∧
        idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C =
          wittSubspaceDef_336 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
            (T.schemeDef_92 Y k' q g).boundary := And.left h_eq_hyp_2644
  obtain ⟨C', h_step_hyp_15172, h_step_hyp_60354⟩ := h_exists_hyp_334
  have h_mem_hyp_1446 : C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
      (idealDef_152 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary) := And.left (And.right h_step_hyp_15172)
  have h_le_hyp_880 : ((T.schemeDef_92 Y k' q g).mult : ℕ∞) ≤
      idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' := And.right (And.right h_step_hyp_15172)
  have hex : ∃ B : Finset (Fin T.boundary.length),
      Finset.image (schemeDef_118 T Y k' q g) B =
          idealDef_152 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
            (T.schemeDef_92 Y k' q g).boundary ∧
        B.card = (idealDef_152 (T.schemeDef_92 Y k' q g).ideal
          (T.schemeDef_92 Y k' q g).mult (T.schemeDef_92 Y k' q g).boundary).card := by
    refine ⟨Finset.image (schemeDef_240 T Y k' q g)
      (idealDef_152 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary), ?_, ?_⟩
    · rw [Finset.image_image]
      have hcomp : (schemeDef_118 T Y k' q g) ∘ (schemeDef_240 T Y k' q g) = id :=
        funext (schemes_curves_eq_of_scheme_lem_196 T Y k' q g)
      rw [hcomp, Finset.image_id]
    · exact Finset.card_image_of_injective _ (inj_prop_of_scheme_lem_6 T Y k' q g)
  obtain ⟨B, h_exists_hyp_372, h_card_le_hyp_118⟩ := hex
  have h_step_hyp_38104 : C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
      (Finset.image (schemeDef_118 T Y k' q g) B) := by
    rw [h_exists_hyp_372]
    exact h_mem_hyp_1446
  obtain ⟨C, hC, -, h_step_hyp_6694⟩ := hP.prop_fld_1708 B C' h_step_hyp_38104
  have h_step_hyp_8826 : idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' = idealIrredIdealDef_2 T.ideal C :=
    schemes_curves_prop_of_scheme_lem_468 T Y k' q g hP B C' C h_step_hyp_38104 hC h_step_hyp_6694
  have h_step_hyp_24332 : B.card = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := by
    rw [h_card_le_hyp_118, card_eq_lem_330 h_step_hyp_854 hT' h_deriv_hyp_28]
    exact heq.symm
  have h_le_hyp_8150 : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 T.ideal C := by
    rw [← h_step_hyp_8826]
    exact h_le_hyp_880
  have h_step_hyp_54524 : idealIrredIdealDef_2 T.ideal C = wittSubspaceDef_336 T.ideal T.mult T.boundary := by
    rw [← h_step_hyp_8826, h_step_hyp_60354]
    exact h_step_hyp_53228
  have h_step_hyp_48212 : IsCoprimeLePred18 T.ideal T.mult T.boundary B :=
    Exists.intro C (And.intro (And.intro h_step_hyp_24332 (And.intro hC h_le_hyp_8150)) h_step_hyp_54524)
  have h_eq_hyp_290 := And.right h_eq_hyp_8222 B h_step_hyp_48212
  have mvpoly_poly_submodule_exists_lem_6 : IsSchemesCurvesLePred36 (idealDef_152 (T.schemeDef_92 Y k' q g).ideal
      (T.schemeDef_92 Y k' q g).mult (T.schemeDef_92 Y k' q g).boundary) =
      IsSchemesCurvesLePred36 B := by
    rw [← h_exists_hyp_372]
    exact schemes_curves_eq_of_scheme_lem_466 T Y k' q g B
  rcases trichotomous_of (List.Lex (· < ·))
      (IsSchemesCurvesLePred36 (idealDef_152 T.ideal T.mult T.boundary))
      (IsSchemesCurvesLePred36 (idealDef_152 (T.schemeDef_92 Y k' q g).ideal
        (T.schemeDef_92 Y k' q g).mult (T.schemeDef_92 Y k' q g).boundary)) with
    h_eq_hyp_3692 | h_step_hyp_50988 | h_eq_hyp_3692
  · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨h_step_hyp_53228.symm, h_eq_hyp_3692⟩⟩)
  · exact Or.inr ⟨heq, h_step_hyp_53228.symm, h_step_hyp_50988⟩
  · rw [mvpoly_poly_submodule_exists_lem_6] at h_eq_hyp_3692
    exact absurd h_eq_hyp_3692 h_eq_hyp_290

theorem schemes_curves_eq_of_scheme_lem_744 (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (h : IsSchemesCurvesLePred36 (idealDef_152 T.ideal T.mult T.boundary) =
      IsSchemesCurvesLePred36 (idealDef_152 (T.schemeDef_92 Y k' q g).ideal
        (T.schemeDef_92 Y k' q g).mult (T.schemeDef_92 Y k' q g).boundary)) :
    idealDef_152 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary =
      Finset.image (schemeDef_118 T Y k' q g) (idealDef_152 T.ideal T.mult T.boundary) := by
  apply Finset.ext
  intro j'
  constructor
  · intro hj'
    have hmem : ((j' : ℕ)) ∈ IsSchemesCurvesLePred36 (idealDef_152 (T.schemeDef_92 Y k' q g).ideal
        (T.schemeDef_92 Y k' q g).mult (T.schemeDef_92 Y k' q g).boundary) :=
      (schemes_curves_iff_lem_236 _ _).2 ⟨j', hj', rfl⟩
    rw [← h] at hmem
    obtain ⟨j, hj, zmodDef_48⟩ := (schemes_curves_iff_lem_236 _ _).1 hmem
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    apply Fin.val_injective
    rw [schemes_curves_eq_of_scheme_lem_462]
    exact zmodDef_48
  · intro hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    have hmem : ((j : ℕ)) ∈ IsSchemesCurvesLePred36 (idealDef_152 T.ideal T.mult T.boundary) :=
      (schemes_curves_iff_lem_236 _ _).2 ⟨j, hj, rfl⟩
    rw [h] at hmem
    obtain ⟨core_arithmetic_eq_lem_9840, hj2, zmodDef_48⟩ := (schemes_curves_iff_lem_236 _ _).1 hmem
    have h_step_hyp_59548 : core_arithmetic_eq_lem_9840 = schemeDef_118 T Y k' q g j := by
      apply Fin.val_injective
      rw [schemes_curves_eq_of_scheme_lem_462]
      exact zmodDef_48
    rwa [h_step_hyp_59548] at hj2

private theorem schemes_curves_eq_of_ideal_scheme_lem_922 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J J' : Finset (Fin L.length)) (𝒞 𝒞' : Set (Set ↥Y)) (matrix_eq_zero_lem_168 : J = J') (h𝒞 : 𝒞 = 𝒞')
    (complex_analytic_eq_lem_858 : IsOpen (⇑(idealIdealDef_14 L J).subschemeι ⁻¹' ⋃₀ 𝒞))
    (h_step_hyp_44972 : IsOpen (⇑(idealIdealDef_14 L J').subschemeι ⁻¹' ⋃₀ 𝒞')) :
    idealIdealSchemeDef_28 L J 𝒞 complex_analytic_eq_lem_858 = idealIdealSchemeDef_28 L J' 𝒞' h_step_hyp_44972 := by
  subst matrix_eq_zero_lem_168
  subst h𝒞
  rfl

theorem schemes_curves_prop_of_scheme_lem_402 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : SchemesCurvesNs50 T)
    (hT' : SchemesCurvesNs50 (T.schemeDef_92 Y k' q g))
    (hP : SchemesCurvesNs648 T Y k' q g)
    (artin_galois_exists_of_submodule_matrix_lem : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
    (hmax : wittSubspaceDef_336 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary = wittSubspaceDef_336 T.ideal T.mult T.boundary)
    (hch : idealDef_152 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary =
      Finset.image (schemeDef_118 T Y k' q g) (idealDef_152 T.ideal T.mult T.boundary)) :
    idealSchemeIdealDef_12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary =
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap g := by
  by_cases h0 : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary = 0
  · have h_deriv_hyp_28 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary = 0 := by rw [artin_galois_exists_of_submodule_matrix_lem]; exact h0
    rw [schemes_curves_eq_of_ideal_scheme_lem_74 _ _ _ h_deriv_hyp_28]
    rw [schemes_curves_eq_of_ideal_scheme_lem_74 _ _ _ h0]
    exact (Scheme.IdealSheafData.comap_top g).symm
  · have h_deriv_hyp_28 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary ≠ 0 := by rw [artin_galois_exists_of_submodule_matrix_lem]; exact h0
    obtain ⟨h_step_hyp_44972, heq⟩ := hP.prop_fld_2118 (idealDef_152 T.ideal T.mult T.boundary)
      (idealSchemeDef_96 T.ideal T.mult T.boundary)
      (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary)
      (schemes_curves_prop_lem_418 h_step_hyp_854 hT)
    have h_step_hyp_62178 : idealSchemeDef_96 (T.schemeDef_92 Y k' q g).ideal
          (T.schemeDef_92 Y k' q g).mult (T.schemeDef_92 Y k' q g).boundary =
        {C' | C' ∈ mvpoly_poly_ideal_eq_lem_2 (T.schemeDef_92 Y k' q g).boundary
            (Finset.image (schemeDef_118 T Y k' q g) (idealDef_152 T.ideal T.mult T.boundary)) ∧
          ∃ C ∈ idealSchemeDef_96 T.ideal T.mult T.boundary, Set.MapsTo (⇑g) C' C} := by
      ext C'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hmem
        obtain ⟨h_step_hyp_40, h_step_hyp_60354⟩ := (schemes_curves_iff_of_ideal_scheme_lem_10 _ _ _ C').1 hmem
        obtain ⟨h_card_hyp_96, h_mem_hyp_1446, h_le_hyp_880⟩ := h_step_hyp_40
        rw [hch] at h_mem_hyp_1446
        refine ⟨h_mem_hyp_1446, ?_⟩
        obtain ⟨C, hC, hmaps, hgen⟩ :=
          hP.prop_fld_1708 (idealDef_152 T.ideal T.mult T.boundary) C' h_mem_hyp_1446
        have h_step_hyp_30152 : idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' = idealIrredIdealDef_2 T.ideal C :=
          schemes_curves_prop_of_scheme_lem_468 T Y k' q g hP
            (idealDef_152 T.ideal T.mult T.boundary) C' C h_mem_hyp_1446 hC hgen
        refine ⟨C, (schemes_curves_iff_of_ideal_scheme_lem_10 _ _ _ C).2
          ⟨⟨card_eq_lem_330 h_step_hyp_854 hT h0, hC, ?_⟩, ?_⟩, hmaps⟩
        · rw [← h_step_hyp_30152]
          exact h_le_hyp_880
        · rw [← h_step_hyp_30152, h_step_hyp_60354]
          exact hmax
      · rintro ⟨h_mem_hyp_1446, C, h_step_hyp_31046, hmaps⟩
        obtain ⟨h_step_hyp_60484, h_step_hyp_31030⟩ := (schemes_curves_iff_of_ideal_scheme_lem_10 _ _ _ C).1 h_step_hyp_31046
        obtain ⟨h_step_hyp_21098, h_poly_hyp_52, h_le_hyp_8150⟩ := h_step_hyp_60484
        obtain ⟨C₀, hC₀, h_step_hyp_62984, hgen⟩ :=
          hP.prop_fld_1708 (idealDef_152 T.ideal T.mult T.boundary) C' h_mem_hyp_1446
        obtain ⟨x, hx⟩ := (irred_prop_of_ideal_scheme_lem h_mem_hyp_1446).nonempty
        have h_step_hyp_19334 : C₀ = C := by
          by_contra coeff_ne_zero_of_val_lem
          exact Set.disjoint_left.1
            (h_step_hyp_854.disjoint_ne_lem T hT.valid _ C₀ hC₀ C h_poly_hyp_52 coeff_ne_zero_of_val_lem) (h_step_hyp_62984 hx) (hmaps hx)
        have h_step_hyp_30152 : idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' = idealIrredIdealDef_2 T.ideal C₀ :=
          schemes_curves_prop_of_scheme_lem_468 T Y k' q g hP
            (idealDef_152 T.ideal T.mult T.boundary) C' C₀ h_mem_hyp_1446 hC₀ hgen
        refine (schemes_curves_iff_of_ideal_scheme_lem_10 _ _ _ C').2
          ⟨⟨card_eq_lem_330 h_step_hyp_854 hT' h_deriv_hyp_28, ?_, ?_⟩, ?_⟩
        · rw [hch]
          exact h_mem_hyp_1446
        · rw [h_step_hyp_30152, h_step_hyp_19334]
          exact h_le_hyp_8150
        · rw [h_step_hyp_30152, h_step_hyp_19334, h_step_hyp_31030]
          exact hmax.symm
    rw [schemes_curves_eq_lem_2232 h_step_hyp_854 hT' h_deriv_hyp_28,
      schemes_curves_eq_lem_2232 h_step_hyp_854 hT h0, heq]
    exact schemes_curves_eq_of_ideal_scheme_lem_922 _ _ _ _ _ hch h_step_hyp_62178 _ _

theorem schemes_curves_prop_of_scheme_lem_810 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    (hT : SchemesCurvesNs50 T)
    (hT' : SchemesCurvesNs50 (T.schemeDef_36 Y q g))
    (hP : SchemesCurvesNs648 T Y T.base q g)
    (artin_galois_exists_of_submodule_matrix_lem : IsIdealAbsIdealExistsPred12 (T.schemeDef_36 Y q g).ideal (T.schemeDef_36 Y q g).mult
        (T.schemeDef_36 Y q g).boundary = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
    (hmax : wittSubspaceDef_336 (T.schemeDef_36 Y q g).ideal (T.schemeDef_36 Y q g).mult
        (T.schemeDef_36 Y q g).boundary = wittSubspaceDef_336 T.ideal T.mult T.boundary)
    (hch : idealDef_152 (T.schemeDef_36 Y q g).ideal (T.schemeDef_36 Y q g).mult
        (T.schemeDef_36 Y q g).boundary =
      Finset.image (schemeDef_156 T Y q g) (idealDef_152 T.ideal T.mult T.boundary)) :
    idealSchemeIdealDef_12 (T.schemeDef_36 Y q g).ideal (T.schemeDef_36 Y q g).mult
        (T.schemeDef_36 Y q g).boundary =
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap g := by
  have val_fld_6406 : SchemesCurvesNs50 (T.schemeDef_92 Y T.base q g) := by
    rw [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1014 T Y q g]
    exact hT'
  exact schemes_curves_prop_of_scheme_lem_402 h_step_hyp_854 T Y T.base q g hT val_fld_6406 hP artin_galois_exists_of_submodule_matrix_lem hmax hch

theorem schemes_curves_prop_of_scheme_lem_34 (h_step_hyp_854 : SchemesCurvesNs584.{u}) (T : SchemesCurvesNs932.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : SchemesCurvesNs50 T)
    (hT' : SchemesCurvesNs50 (T.schemeDef_92 Y k' q g))
    (hP : SchemesCurvesNs648 T Y k' q g)
    (h0 : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    (h_eq_hyp_322 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
             (T.schemeDef_92 Y k' q g).boundary = 0 ∨
        (sum_eq_lem_20 T.ideal T.mult T.boundary).ArtinGaloisFramesNs
          (sum_eq_lem_20 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
            (T.schemeDef_92 Y k' q g).boundary)) :
    (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap g = ⊤ := by
  refine schemes_curves_eq_of_ideal_supp_lem_40 g (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) ?_
  intro y hy
  have hmem : g y ∈ idealAbsSchemeDef_6 T.ideal T.mult T.boundary := by
    rw [← supp_eq_lem_66 h_step_hyp_854 hT h0]
    exact hy
  rw [schemes_curves_eq_of_ideal_scheme_lem_26, Set.mem_sUnion] at hmem
  obtain ⟨C, h_step_hyp_31046, h_step_hyp_40796⟩ := hmem
  obtain ⟨h_step_hyp_60484, h_step_hyp_31030⟩ :=
    (schemes_curves_iff_of_ideal_scheme_lem_10 T.ideal T.mult T.boundary C).1 h_step_hyp_31046
  obtain ⟨-, h_step_hyp_25626, h_le_hyp_8150⟩ := h_step_hyp_60484
  obtain ⟨C', h_step_hyp_10680, -, hgen⟩ :=
    hP.prop_fld_514 (idealDef_152 T.ideal T.mult T.boundary) C h_step_hyp_25626 y h_step_hyp_40796
  have h_step_hyp_8826 : idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' = idealIrredIdealDef_2 T.ideal C :=
    schemes_curves_prop_of_scheme_lem_468 T Y k' q g hP
      (idealDef_152 T.ideal T.mult T.boundary) C' C h_step_hyp_10680 h_step_hyp_25626 hgen
  have hinj : Function.Injective (schemeDef_118 T Y k' q g) :=
    (schemes_curves_prop_of_scheme_lem_484 T Y k' q g).injective
  have h_card_le_hyp_198 : (Finset.image (schemeDef_118 T Y k' q g)
      (idealDef_152 T.ideal T.mult T.boundary)).card
      = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hinj]
    exact card_eq_lem_330 h_step_hyp_854 hT h0
  have h_le_hyp_880 : ((T.schemeDef_92 Y k' q g).mult : ℕ∞)
      ≤ idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C' := by
    rw [h_step_hyp_8826]
    exact h_le_hyp_8150
  have h_step_hyp_15172 : IsIdealPropPred14 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
      (Finset.image (schemeDef_118 T Y k' q g) (idealDef_152 T.ideal T.mult T.boundary)) C' :=
    ⟨h_card_le_hyp_198, h_step_hyp_10680, h_le_hyp_880⟩
  have matrix_linear_le_lem_796 : 1 ≤ IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := Nat.pos_of_ne_zero h0
  have hspec := schemes_curves_exists_of_ideal_scheme_lem_16 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary
      ⟨IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary, matrix_linear_le_lem_796,
        Finset.image (schemeDef_118 T Y k' q g) (idealDef_152 T.ideal T.mult T.boundary), C',
        h_step_hyp_15172⟩
  have hle : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary ≤ IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary :=
    hspec.2.2 _ matrix_linear_le_lem_796 _ _ h_step_hyp_15172
  have h_eq_hyp_1150 := hspec.1
  rcases h_eq_hyp_322 with witt_subspace_eq_zero_lem_174 | hlt
  · omega
  rw [schemes_curves_iff_of_ideal_scheme_lem_30] at hlt
  have h_deriv_hyp_28 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary ≠ 0 := by omega
  rcases hlt with hml | ⟨h_step_hyp_53228, h_prod_mem_hyp_4⟩
  · omega
  have h_step_hyp_7234 : IsIdealPropPred14 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary
      (IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary)
      (Finset.image (schemeDef_118 T Y k' q g) (idealDef_152 T.ideal T.mult T.boundary)) C' := by
    rw [← h_step_hyp_53228]
    exact h_step_hyp_15172
  have h_step_hyp_60354 : idealIrredIdealDef_2 (T.schemeDef_92 Y k' q g).ideal C'
      = wittSubspaceDef_336 T.ideal T.mult T.boundary := by
    rw [h_step_hyp_8826]
    exact h_step_hyp_31030
  rcases h_prod_mem_hyp_4 with hmax | ⟨h_step_hyp_54292, h_eq_hyp_3692⟩
  · have hb := (schemes_curves_exists_lem_88 h_step_hyp_854 hT' h_deriv_hyp_28).2.1 _ _ h_step_hyp_7234
    rw [h_step_hyp_60354] at hb
    exact absurd hmax (not_lt.mpr hb)
  have h_step_hyp_7160 : IsCoprimeLePred18 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary
      (Finset.image (schemeDef_118 T Y k' q g) (idealDef_152 T.ideal T.mult T.boundary)) :=
    ⟨C', h_step_hyp_7234, h_step_hyp_60354.trans h_step_hyp_54292⟩
  have hnot := (schemes_curves_lt_lem_100 h_step_hyp_854 hT' h_deriv_hyp_28).2 _ h_step_hyp_7160
  rw [schemes_curves_eq_of_scheme_lem_466 T Y k' q g (idealDef_152 T.ideal T.mult T.boundary)] at hnot
  exact hnot h_eq_hyp_3692

theorem schemes_curves_prop_of_scheme_lem_706 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (T : SchemesCurvesNs932.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (hT : SchemesCurvesNs50 T)
    (hT' : SchemesCurvesNs50 (T.schemeDef_92 Y k' q g))
    (hP : SchemesCurvesNs648 T Y k' q g)
    (htop : (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap g = ⊤) :
    (sum_eq_lem_20 T.ideal T.mult T.boundary).ArtinGaloisFramesNs
        (sum_eq_lem_20 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
          (T.schemeDef_92 Y k' q g).boundary) ∨
      IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary = 0 := by
  by_cases h_deriv_hyp_28 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary = 0
  · exact Or.inr h_deriv_hyp_28
  refine Or.inl ?_
  rcases schemes_curves_eq_zero_of_scheme_lem_18 h_step_hyp_854 T Y k' q g hT hT' hP with h | hle
  · exact absurd h h_deriv_hyp_28
  rcases (schemes_curves_iff_of_ideal_scheme_lem_8 T.ideal T.mult T.boundary (T.schemeDef_92 Y k' q g).ideal
      (T.schemeDef_92 Y k' q g).mult (T.schemeDef_92 Y k' q g).boundary).mp hle with
    hlt | ⟨artin_galois_exists_of_submodule_matrix_lem, hmax, mvpoly_poly_submodule_exists_lem_6⟩
  · exact hlt
  exfalso
  have hch := schemes_curves_eq_of_scheme_lem_744 T Y k' q g mvpoly_poly_submodule_exists_lem_6
  have hc := schemes_curves_prop_of_scheme_lem_402 h_step_hyp_854 T Y k' q g hT hT' hP artin_galois_exists_of_submodule_matrix_lem.symm hmax.symm hch
  rw [htop] at hc
  exact schemes_curves_ne_lem_64 h_step_hyp_854 hT' h_deriv_hyp_28 hc

theorem schemes_curves_prop_of_scheme_lem_576 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    (H : ∀ (T : SchemesCurvesNs932.{u}), SchemesCurvesNs50 T →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
        SchemesCurvesNs50 (T.schemeDef_36 Y q h) →
        SchemesCurvesNs648 T Y T.base q h) :
    IsSchemeEqZeroPred.{u} := by
  intro T hT Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq hT'
  have : AlgebraicGeometry.Smooth h := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have val_fld_6406 : SchemesCurvesNs50 (T.schemeDef_92 Y T.base q h) := by
    rw [SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1014 T Y q h]
    exact hT'
  have hP : SchemesCurvesNs648 T Y T.base q h := H T hT Y q h hq hT'
  refine ⟨schemes_curves_eq_zero_of_scheme_lem_18 h_step_hyp_854 T Y T.base q h hT val_fld_6406 hP, ?_, ?_⟩
  · rintro ⟨hrank, h_step_hyp_864, h_step_hyp_37060⟩
    have artin_galois_exists_of_submodule_matrix_lem : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y T.base q h).ideal (T.schemeDef_92 Y T.base q h).mult
        (T.schemeDef_92 Y T.base q h).boundary = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := hrank.symm
    have hmax : wittSubspaceDef_336 (T.schemeDef_92 Y T.base q h).ideal (T.schemeDef_92 Y T.base q h).mult
        (T.schemeDef_92 Y T.base q h).boundary = wittSubspaceDef_336 T.ideal T.mult T.boundary := h_step_hyp_864.symm
    have hch : idealDef_152 (T.schemeDef_92 Y T.base q h).ideal
        (T.schemeDef_92 Y T.base q h).mult (T.schemeDef_92 Y T.base q h).boundary =
        Finset.image (schemeDef_118 T Y T.base q h) (idealDef_152 T.ideal T.mult T.boundary) :=
      schemes_curves_eq_of_scheme_lem_744 T Y T.base q h h_step_hyp_37060
    exact schemes_curves_prop_of_scheme_lem_402 h_step_hyp_854 T Y T.base q h hT val_fld_6406 hP artin_galois_exists_of_submodule_matrix_lem hmax hch
  · intro htop
    exact schemes_curves_prop_of_scheme_lem_706 h_step_hyp_854 T Y T.base q h hT val_fld_6406 hP htop

end SchemesCurvesNs122

end SchemesCurvesNs936

end
