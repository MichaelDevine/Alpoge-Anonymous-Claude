import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936Surj26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart60
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_134 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (pp : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth pp]
    [AlgebraicGeometry.LocallyOfFiniteType pp] (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    idealIdealSchemeDef_16 k pp I m = I := by
  subst hm
  exact schemes_curves_eq_of_ideal_scheme_lem_630 k pp I

private theorem schemes_curves_eq_of_ideal_scheme_lem_148 {k : Type u} [Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    SchemesCurvesNs932.mk k X p I m E = SchemesCurvesNs932.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

private theorem schemes_curves_eq_lem_1752 (S : SchemesCurvesNs932.{u}) :
    (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).proj
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length ≫ S.schemesCurvesDef_52
      = S.schemesCurvesDef_52 :=
  Category.id_comp S.schemesCurvesDef_52

private theorem schemes_curves_prop_of_ideal_lem_328 (S : SchemesCurvesNs932.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).proj
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length ≫ S.schemesCurvesDef_52))
    (extra : List ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).obj
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (SchemesCurvesNs504.idealDef_54 S (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary) hft
      extra keep).schemesCurvesDef_52 = S.schemesCurvesDef_52 := by
  rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142]
  exact schemes_curves_eq_lem_1752 S

private theorem schemes_curves_prop_lem_326 (S : SchemesCurvesNs932.{u}) (hcz : CharZero S.base)
    (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).proj
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length ≫ S.schemesCurvesDef_52))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).proj
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length ≫ S.schemesCurvesDef_52))
    (extra : List ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).obj
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (SchemesCurvesNs504.idealDef_54 S (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary) hft
      extra keep).ideal = S.ideal := by
  have := hcz
  have := hft
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  rw [SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396]
  exact Eq.trans
    (schemes_curves_eq_of_ideal_scheme_lem_134 S.base
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).proj
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length ≫ S.schemesCurvesDef_52)
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).ideal
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length) S.mult h1)
    (schemes_curves_eq_of_ideal_scheme_lem_376 S.schemesCurvesDef_52 S.ideal S.mult S.boundary
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length)

private theorem schemes_curves_prop_of_ideal_lem_204 (S : SchemesCurvesNs932.{u}) (h1 : S.mult = 1)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).proj
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length ≫ S.schemesCurvesDef_52))
    (extra : List ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).obj
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) :
    (SchemesCurvesNs504.idealDef_54 S (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary) hft
      extra keep).mult = 1 := by
  rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106, h1]
  exact ideal_scheme_eq_lem_50

private theorem schemes_curves_prop_of_ideal_lem_202 (S : SchemesCurvesNs932.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).proj
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length ≫ S.schemesCurvesDef_52))
    (extra : List ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).obj
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length).IdealSheafData) :
    (SchemesCurvesNs504.idealDef_54 S (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary) hft
      extra S.boundary.length).boundary = extra := by
  have hB : (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).boundary
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length = S.boundary :=
    schemes_curves_eq_of_ideal_scheme_lem_444 S.schemesCurvesDef_52 S.ideal S.mult S.boundary
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length
  have h_step_hyp_35236 : List.drop S.boundary.length
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).boundary
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length) = [] := by
    rw [hB]
    simp
  rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4, h_step_hyp_35236]
  exact List.append_nil extra

private theorem schemes_curves_prop_of_ideal_scheme_lem_314 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : SchemesCurvesDataNs
      ((idealSchemeDef_94 p I m E).proj (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length ≫ p)
      ((idealSchemeDef_94 p I m E).ideal (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length) m
      ((idealSchemeDef_94 p I m E).boundary (idealSchemeDef_94 p I m E).toSchemesCurvesNs430.length))
    (hinv : IdealSchemeStruct56.{u}) :
    ((idealSchemeDef_94 p I m E).schemesCurvesDef_40 t hinv).schemesCurvesDef_28.SchemesCurvesNs26 t.schemesCurvesDef_28 := by
  have h_eq_hyp_1326 := SchemesCurvesDataNs.schemes_curves_prop_of_ideal_scheme_lem_344 p I m E t hinv
  have e1 := SchemesCurvesDataNs.schemes_curves_eq_lem_406 ((idealSchemeDef_94 p I m E).schemesCurvesDef_40 t hinv)
  have e2 := SchemesCurvesDataNs.schemes_curves_eq_lem_406 t
  rw [e1, e2] at h_eq_hyp_1326
  exact h_eq_hyp_1326

private theorem schemes_curves_eq_of_ideal_scheme_lem_1038 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData)
    (h_step_hyp_30152 : ∀ x : ↥P, idealIdealDef_62 A x ≤ ((1 : ℕ) : ℕ∞)) :
    idealIdealSchemeDef_22 k p A = ⊤ := by
  have hempty : IsIdealAbsIdealIffPred2 A 2 = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h2 : ((2 : ℕ) : ℕ∞) ≤ idealIdealDef_62 A x := (schemes_curves_iff_of_ideal_lem_38 A 2 x).1 hx
    have h21 : ((2 : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := le_trans h2 (h_step_hyp_30152 x)
    have h_step_hyp_37952 : (2 : ℕ) ≤ 1 := by exact_mod_cast h21
    omega
  have h := schemes_curves_eq_of_ideal_scheme_lem_612 k p A (r := 1) (m := 2) (by norm_num)
  rw [hempty] at h
  have h1 : IsIdealAbsIdealIffPred2 (idealAbsDef_28 k p 1 A) 1 = ∅ := h
  have h_step_hyp_28920 : idealIdealSchemeDef_22 k p A = idealAbsDef_28 k p 1 A := rfl
  rw [h_step_hyp_28920]
  refine (AlgebraicGeometry.Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy1 : y ∈ IsIdealAbsIdealIffPred2 (idealAbsDef_28 k p 1 A) 1 :=
    (supp_iff_of_ideal_lem_2 _ y).2 hy
  rw [h1] at hy1
  exact hy1

private theorem schemes_curves_prop_of_ideal_scheme_lem_398 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : m = 1)
    (h_step_hyp_30152 : ∀ x : ↥P, idealIdealDef_62 A x ≤ ((1 : ℕ) : ℕ∞)) :
    SchemesCurvesNs822 k p A m := by
  subst hm
  unfold SchemesCurvesNs936.SchemesCurvesNs822
  rw [schemes_curves_eq_of_ideal_scheme_lem_1038 k p A h_step_hyp_30152]
  have matrix_eq_lem_588 : idealIdealDef_2 k p A 1 = A := rfl
  rw [matrix_eq_lem_588]
  simp

private theorem schemes_curves_eq_of_scheme_lem_330 {X Y : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : Y.Opens} {n : ℕ} (c : SchemesCurvesNs632 p U n)
    (φ : (V : Scheme.{u}) ⟶ (U : Scheme.{u}))
    (hcs : (φ ≫ c.map) ≫ schemesCurvesDef_378 k n = V.ι ≫ q)
    (he : AlgebraicGeometry.Etale (φ ≫ c.map)) (S : Finset (Fin n)) :
    (⟨φ ≫ c.map, hcs, he⟩ : SchemesCurvesNs632 q V n).mvpolyPolyIdealDef_54 S = (c.mvpolyPolyIdealDef_54 S).comap φ := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  show (idealDef_246 k n S).comap (φ ≫ c.map)
      = ((idealDef_246 k n S).comap c.map).comap φ
  rw [Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_prop_of_ideal_supp_lem_62 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A D : P.IdealSheafData)
    (h_step_hyp_260 : ∀ x : ↥P, x ∈ D.support →
      ∃ (U : P.Opens) (n : ℕ) (c : SchemesCurvesNs632 p U n) (j : Fin n),
        x ∈ U ∧ idealSchemeIdealDef_4 D U = c.mvpolyPolyIdealDef_54 ({j} : Finset (Fin n)))
    (hDA : D ≤ A) :
    SchemesCurvesNs646 k p A 1 D := by
  intro x
  by_cases hx : x ∈ D.support
  · obtain ⟨U, n, c, j, hxU, h_step_hyp_46074⟩ := h_step_hyp_260 x hx
    obtain ⟨V, h_step_hyp_28078, hxV, hVU⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧ V ≤ U :=
      exists_isAffineOpen_mem_and_subset hxU
    refine ⟨V, h_step_hyp_28078, hxV, Or.inr ⟨n, c.core_arithmetic_prop_of_inj_lem hVU, j, ?_, ?_⟩⟩
    · exact schemes_curves_eq_of_ideal_lem_314 hVU c D ({j} : Finset (Fin n)) h_step_hyp_46074
    · rw [schemes_curves_iff_of_ideal_lem_34,
        ← schemes_curves_eq_of_ideal_lem_314 hVU c D ({j} : Finset (Fin n)) h_step_hyp_46074,
        schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962]
      exact Scheme.IdealSheafData.comap_mono _ hDA
  · have hclosed : IsClosed ((D.support : Set ↥P)) := D.support.isClosed
    obtain ⟨V, h_step_hyp_28078, hxV, hVW⟩ :
        ∃ V : P.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x ∈ V ∧
          V ≤ (⟨((D.support : Set ↥P))ᶜ, hclosed.isOpen_compl⟩ : P.Opens) :=
      exists_isAffineOpen_mem_and_subset hx
    have hdisj : Disjoint ((D.support : Set ↥P)) ((V : Set ↥P)) := by
      rw [Set.disjoint_right]
      intro y hyV h_mem_hyp_2138
      exact (hVW hyV) h_mem_hyp_2138
    have htop : idealSchemeIdealDef_4 D V = ⊤ :=
      (SchemesCurvesNs936.supp_mem_of_ideal_scheme_lem_16 _ _).mpr
        (fun y hyV h_mem_hyp_2138 => Set.disjoint_left.mp hdisj h_mem_hyp_2138 hyV)
    refine ⟨V, h_step_hyp_28078, hxV, Or.inl ⟨?_, htop⟩⟩
    rw [Set.disjoint_left]
    intro y hy hyV
    have h1 : y ∈ D.support :=
      (supp_iff_of_ideal_lem_12 D y).1
        (le_trans ((supp_iff_of_ideal_lem_12 A y).2 ((supp_iff_of_ideal_lem_2 A y).1 hy))
          (schemes_curves_le_of_ideal_lem_88 hDA y))
    exact (Set.disjoint_left.mp hdisj h1) hyV

theorem SchemesCurvesNs646.schemes_curves_prop_of_ideal_scheme_lem_278 {k : Type u} [Field k] [CharZero k]
    {P P' : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A H : P.IdealSheafData}
    (hH : SchemesCurvesNs646 k p A 1 H) (g : P' ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (hg : SchemesCurvesNs308.SchemesCurvesNs964 g) :
    SchemesCurvesNs646 k (g ≫ p) (A.comap g) 1 (H.comap g) := by
  have : AlgebraicGeometry.Smooth (g ≫ p) := inferInstance
  intro x'
  obtain ⟨U₀, h_step_hyp_38870, h_step_hyp_40996⟩ := hg x'
  have := h_step_hyp_40996
  obtain ⟨U, _, hxU, h_mem_hyp_3830⟩ := hH (g.base x')
  have h_mem_hyp_710 : x' ∈ (g ⁻¹ᵁ U) := hxU
  obtain ⟨V, h_step_hyp_28078, hxV, hVW⟩ :
      ∃ V : P'.Opens, AlgebraicGeometry.IsAffineOpen V ∧ x' ∈ V ∧ V ≤ U₀ ⊓ (g ⁻¹ᵁ U) :=
    exists_isAffineOpen_mem_and_subset (⟨h_step_hyp_38870, h_mem_hyp_710⟩ : x' ∈ U₀ ⊓ (g ⁻¹ᵁ U))
  have h_le_hyp_5082 : V ≤ U₀ := le_trans hVW inf_le_left
  have h_le_hyp_3084 : V ≤ (g ⁻¹ᵁ U) := le_trans hVW inf_le_right
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = P'.homOfLE h_le_hyp_3084 ≫ (g ∣_ U) := ⟨_, rfl⟩
  have hfac : V.ι ≫ g = φ ≫ U.ι := by
    rw [hφ, Category.assoc, morphismRestrict_ι, ← Category.assoc, P'.homOfLE_ι]
  have h_step_hyp_55458 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ g) := by
    have hrw : V.ι ≫ g = P'.homOfLE h_le_hyp_5082 ≫ (U₀.ι ≫ g) := by
      rw [← Category.assoc, P'.homOfLE_ι]
    rw [hrw]
    infer_instance
  have : AlgebraicGeometry.IsOpenImmersion (φ ≫ U.ι) := by
    rw [← hfac]
    exact h_step_hyp_55458
  have : AlgebraicGeometry.IsOpenImmersion φ :=
    AlgebraicGeometry.IsOpenImmersion.of_comp φ U.ι
  have : AlgebraicGeometry.Etale φ := inferInstance
  have h_step_hyp_37636 : ∀ J : P.IdealSheafData,
      idealSchemeIdealDef_4 (J.comap g) V = (idealSchemeIdealDef_4 J U).comap φ := by
    intro J
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, hfac]
  refine ⟨V, h_step_hyp_28078, hxV, ?_⟩
  rcases h_mem_hyp_3830 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_hyp_46074, matrix_eq_lem_588⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [schemes_curves_eq_of_ideal_scheme_lem_246 k p g A 1, Set.disjoint_left]
      intro y hy hyV
      exact (Set.disjoint_left.mp hdisj hy) (h_le_hyp_3084 hyV)
    · rw [h_step_hyp_37636 H, htop]
      simp
  · have := c.val_fld_5402
    have hcs : (φ ≫ c.map) ≫ schemesCurvesDef_378 k n = V.ι ≫ (g ≫ p) := by
      rw [Category.assoc, c.val_fld_5964, ← Category.assoc, ← hfac, Category.assoc]
    have he : AlgebraicGeometry.Etale (φ ≫ c.map) := inferInstance
    refine Or.inr ⟨n, ⟨φ ≫ c.map, hcs, he⟩, j, ?_, ?_⟩
    · rw [h_step_hyp_37636 H, h_step_hyp_46074, schemes_curves_eq_of_scheme_lem_330 c φ hcs he]
    · rw [schemes_curves_iff_of_ideal_lem_34, schemes_curves_eq_of_scheme_lem_330 c φ hcs he, h_step_hyp_37636 A]
      exact Scheme.IdealSheafData.comap_mono _ ((schemes_curves_iff_of_ideal_lem_34 k p A c j).1 matrix_eq_lem_588)

private theorem schemes_curves_prop_lem_140 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (S : SchemesCurvesNs932.{u}) (h_mem_hyp_4116 : S.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).proj
        (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length ≫ S.schemesCurvesDef_52))
    (L : List ((idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).obj
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary).length).IdealSheafData)
    (keep : ℕ) (D : SchemesCurvesNs932.{u})
    (h_step_hyp_25818 : SchemesCurvesNs504.idealDef_54 S
      (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary) hft L keep = D)
    (h_step_hyp_26468 : D.CoreArithmeticModelNs) :
    ∀ h_finite_hyp_128 : AlgebraicGeometry.LocallyOfFiniteType D.schemesCurvesDef_52, D.IsSchemesCurvesPropPred64 h_finite_hyp_128 := by
  subst h_step_hyp_25818
  intro h_finite_hyp_128
  exact SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 S h_mem_hyp_4116 h_mem_hyp_4116.one_le_mult h_step_hyp_30152
    (idealSchemeDef_94 S.schemesCurvesDef_52 S.ideal S.mult S.boundary) hft L keep h_step_hyp_26468

private theorem schemes_curves_prop_of_ideal_lem_24 (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (PolynomialRingsNs498 B : SchemesCurvesNs54.{u})
    (h_step_hyp_4580 : SchemesCurvesNs880 P 0 PolynomialRingsNs498 B) (S : SchemesCurvesNs932.{u})
    [CharZero S.base] [AlgebraicGeometry.Smooth S.schemesCurvesDef_52]
    [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52]
    (h_mem_hyp_4116 : S.CoreArithmeticModelNs) (hP : P S.dim)
    (h_step_hyp_30152 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hm1 : S.mult = 1) (H₁ H₂ : S.scheme.IdealSheafData) (supp_coeff_le_of_mvpoly_poly_lem_80 : S.boundary = [H₁])
    (hD : ∀ h_finite_hyp_128 : AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52, S.IsSchemesCurvesPropPred64 h_finite_hyp_128)
    (hV₂ : (S.idealDef_138 [H₂]).CoreArithmeticModelNs)
    (hH₁ : SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H₁)
    (hH₂ : SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H₂) :
    (PolynomialRingsNs498 S).toSchemesCurvesNs174.SchemesCurvesNs26 (PolynomialRingsNs498 (S.idealDef_138 [H₂])).toSchemesCurvesNs174 := by
  have h_le_hyp_88 : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.schemesCurvesDef_52],
      SchemesCurvesNs822 S.base S.schemesCurvesDef_52 S.ideal S.mult := by
    intro _i
    refine schemes_curves_prop_of_ideal_scheme_lem_398 S.base S.schemesCurvesDef_52 S.ideal S.mult hm1 ?_
    intro x
    have hx := h_step_hyp_30152 x
    rw [hm1] at hx
    exact hx
  exact SchemesCurvesNs970.schemes_curves_prop_lem_1042 core_arithmetic_prop_lem_2620 P hmono PolynomialRingsNs498 B h_step_hyp_4580 S h_mem_hyp_4116 hP h_step_hyp_30152 hD h_le_hyp_88
    [] H₁ H₂ supp_coeff_le_of_mvpoly_poly_lem_80 hV₂ (by intro _i; exact hH₁) (by intro _i; exact hH₂)

namespace SchemesCurvesNs504

private theorem schemes_curves_prop_of_closed_scheme_lem_68 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u})
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : T.boundary = []) (h_step_hyp_6248 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs646 T.base T.schemesCurvesDef_52 T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
      (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
    (hs : s = idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
      (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      (s.proj s.length ≫ (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52))
    (hVc : (idealDef_54 (schemesCurvesDef_618 T h.valid) s hft
      [SchemesCurvesNs346.idealIdealDef_58 s (idealDef_108 T h.valid)]
      (schemesCurvesDef_618 T h.valid).boundary.length).CoreArithmeticModelNs)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (idealDef_54 (schemesCurvesDef_618 T h.valid) s hft
        [SchemesCurvesNs346.idealIdealDef_58 s (idealDef_108 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length)).toSchemesCurvesNs174).SchemesCurvesNs808
      (s.proj s.length ≫ (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52) (s.ideal s.length)
      (schemesCurvesDef_618 T h.valid).mult (s.boundary s.length))
    (heq : schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
      = s.schemesCurvesDef_40 ((SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (idealDef_54 (schemesCurvesDef_618 T h.valid) s hft
          [SchemesCurvesNs346.idealIdealDef_58 s (idealDef_108 T h.valid)]
          (schemesCurvesDef_618 T h.valid).boundary.length)).toSchemesCurvesNs174).idealSchemeDef_92
        (s.proj s.length ≫ (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52) (s.ideal s.length)
        (schemesCurvesDef_618 T h.valid).mult (s.boundary s.length) artin_galois_eq_lem_782) hinv) :
    SchemesCurvesNs138 (schemesCurvesDef_756 T h.valid)
      (schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_28
      (A 0 (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e])).toSchemesCurvesNs174 := by
  have := h.valid.val_fld_6262
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  subst hs
  have := hft
  have h_eq_hyp_3350 : (schemesCurvesDef_618 T h.valid).CoreArithmeticModelNs :=
    SchemesCurvesNs246.schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h
  have h_finite_hyp_76 : AlgebraicGeometry.LocallyOfFiniteType (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 :=
    h_eq_hyp_3350.val_fld_6262
  have h_step_hyp_26332 : AlgebraicGeometry.Smooth (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 := h_eq_hyp_3350.smooth
  have h_step_hyp_31870 : CharZero (schemesCurvesDef_618 T h.valid).base := h_eq_hyp_3350.charZero
  have h_step_hyp_45214 : CharZero
      ((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
        (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
        (schemesCurvesDef_756 T h.valid)).base := h.valid.charZero
  have h_step_hyp_32962 : AlgebraicGeometry.Smooth
      ((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
        (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
        (schemesCurvesDef_756 T h.valid)).schemesCurvesDef_52 := h_eq_hyp_3350.smooth
  have h_finite_hyp_146 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
        (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
        (schemesCurvesDef_756 T h.valid)).schemesCurvesDef_52 := h_eq_hyp_3350.val_fld_6262
  have h_eq_hyp_1448 := SchemesCurvesNs246.schemes_curves_le_lem_210 h_eq_hyp_2502 P T h
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth
      ((idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).proj
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length ≫
        (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52) :=
    SchemesCurvesNs246.schemes_curves_prop_lem_1256 h_eq_hyp_2502 (schemesCurvesDef_618 T h.valid) h_eq_hyp_3350
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length le_rfl
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_step_hyp_1080 : IsIdealIdealLePred T h.valid = T.ideal :=
    schemes_curves_eq_of_ideal_scheme_lem_134 T.base T.schemesCurvesDef_52 T.ideal T.mult h_step_hyp_6248
  have h_eq_hyp_1126 : (schemesCurvesDef_618 T h.valid).mult = 1 := by
    rw [schemes_curves_eq_lem_1834]
    show SchemesCurvesNs936.IsSchemesCurvesLePred40 T.mult = 1
    rw [h_step_hyp_6248]
    exact ideal_scheme_eq_lem_50
  have h_eq_hyp_4214 : (schemesCurvesDef_618 T h.valid).ideal = T.ideal.comap (schemesCurvesDef_756 T h.valid) := by
    rw [schemes_curves_eq_lem_2140, h_step_hyp_1080]
  have hqc : AlgebraicGeometry.QuasiCompact (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 :=
    h_eq_hyp_3350.quasiCompact
  have hsurj : AlgebraicGeometry.Surjective (schemesCurvesDef_756 T h.valid) :=
    surj_prop_lem_26 T h.valid (h_eq_hyp_2502.val_fld_6400 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544)
  have h_finite_hyp_194 : AlgebraicGeometry.LocallyOfFiniteType
      ((idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).proj
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).length ≫ T.schemesCurvesDef_52) := by
    have hx : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 :=
      h.valid.val_fld_6262
    rw [schemes_curves_eq_lem_1752 T]
    exact hx
  have h_step_hyp_34724 : AlgebraicGeometry.Smooth
      ((idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).proj
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).length ≫ T.schemesCurvesDef_52) := by
    have hx : AlgebraicGeometry.Smooth T.schemesCurvesDef_52 := h.valid.smooth
    rw [schemes_curves_eq_lem_1752 T]
    exact hx
  have h_step_hyp_16718 : List.drop 0
      ((idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).boundary
        (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).length) = [] :=
    (congrArg (List.drop 0)
        (schemes_curves_eq_of_ideal_scheme_lem_444 T.schemesCurvesDef_52 T.ideal T.mult T.boundary
          (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary).length)).trans
      ((congrArg (List.drop 0) supp_coeff_le_of_mvpoly_poly_lem_80).trans rfl)
  have h_step_hyp_3156 : (idealDef_54 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) h_finite_hyp_194
      [AlgebraicGeometry.Scheme.Hom.ker e] 0).boundary
      = [AlgebraicGeometry.Scheme.Hom.ker e] := by
    rw [schemes_curves_eq_of_ideal_lem_4, h_step_hyp_16718]
    exact List.append_nil [AlgebraicGeometry.Scheme.Hom.ker e]
  have h_step_hyp_60580 : idealDef_54 T (idealSchemeDef_94 T.schemesCurvesDef_52 T.ideal T.mult T.boundary) h_finite_hyp_194
      [AlgebraicGeometry.Scheme.Hom.ker e] 0
      = T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e] :=
    schemes_curves_eq_of_ideal_scheme_lem_148
      (schemes_curves_prop_of_ideal_lem_328 T h_finite_hyp_194 [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      (schemes_curves_prop_lem_326 T h.valid.charZero h_step_hyp_6248 h_finite_hyp_194 h_step_hyp_34724
        [AlgebraicGeometry.Scheme.Hom.ker e] 0)
      ((schemes_curves_prop_of_ideal_lem_204 T h_step_hyp_6248 h_finite_hyp_194
        [AlgebraicGeometry.Scheme.Hom.ker e] 0).trans h_step_hyp_6248.symm)
      h_step_hyp_3156
  have h_step_hyp_27566 := schemes_curves_prop_lem_140 h_eq_hyp_2502 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544 h_finite_hyp_194
    [AlgebraicGeometry.Scheme.Hom.ker e] 0
    (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]) h_step_hyp_60580 hV
  have hpb := SchemesCurvesNs970.schemes_curves_prop_of_scheme_lem_458 core_arithmetic_prop_lem_2620 P hmono (A 0) B (hspec 0)
    (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]) hV h.val_fld_4430 h.schemes_curves_prop_of_ideal_scheme_lem_544 h_step_hyp_27566
    (Nat.succ_pos 0) (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
    (schemesCurvesDef_756 T h.valid) (schemes_curves_prop_lem_812 T h.valid) hqc
    (schemes_curves_eq_lem_124 T h.valid).symm (fun x _ => hsurj.1 x)
  have h_step_hyp_27490 : (idealDef_54 (schemesCurvesDef_618 T h.valid)
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)]
      (schemesCurvesDef_618 T h.valid).boundary.length).boundary
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)] :=
    schemes_curves_prop_of_ideal_lem_202 (schemesCurvesDef_618 T h.valid) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)]
  have h_step_hyp_54528 : idealDef_54 (schemesCurvesDef_618 T h.valid)
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary) hft
      [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)]
      (schemesCurvesDef_618 T h.valid).boundary.length
      = (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
          (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
          (schemesCurvesDef_756 T h.valid) :=
    schemes_curves_eq_of_ideal_scheme_lem_148
      (schemes_curves_prop_of_ideal_lem_328 (schemesCurvesDef_618 T h.valid) hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length)
      ((schemes_curves_prop_lem_326 (schemesCurvesDef_618 T h.valid) h_step_hyp_31870 h_eq_hyp_1126 hft polynomial_rings_eq_of_mvpoly_poly_lem_560
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length).trans h_eq_hyp_4214)
      ((schemes_curves_prop_of_ideal_lem_204 (schemesCurvesDef_618 T h.valid) h_eq_hyp_1126 hft
        [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length).trans h_step_hyp_6248.symm)
      h_step_hyp_27490
  have h_step_hyp_40914 := schemes_curves_prop_lem_140 h_eq_hyp_2502 (schemesCurvesDef_618 T h.valid) h_eq_hyp_3350
    h_eq_hyp_1448 hft
    [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)]
    (schemesCurvesDef_618 T h.valid).boundary.length
    ((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
      (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
      (schemesCurvesDef_756 T h.valid)) h_step_hyp_54528 hpb.1
  have h_step_hyp_63114 : (idealDef_54 (schemesCurvesDef_618 T h.valid)
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary) hft
      [SchemesCurvesNs346.idealIdealDef_58
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
        (idealDef_108 T h.valid)]
      (schemesCurvesDef_618 T h.valid).boundary.length).boundary
      = [SchemesCurvesNs346.idealIdealDef_58
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
        (idealDef_108 T h.valid)] :=
    schemes_curves_prop_of_ideal_lem_202 (schemesCurvesDef_618 T h.valid) hft
      [SchemesCurvesNs346.idealIdealDef_58
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
        (idealDef_108 T h.valid)]
  have h_eq_hyp_6180 : idealDef_54 (schemesCurvesDef_618 T h.valid)
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary) hft
      [SchemesCurvesNs346.idealIdealDef_58
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
        (idealDef_108 T h.valid)]
      (schemesCurvesDef_618 T h.valid).boundary.length
      = ((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
          (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
          (schemesCurvesDef_756 T h.valid)).idealDef_138
        [SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)] :=
    schemes_curves_eq_of_ideal_scheme_lem_148
      (schemes_curves_prop_of_ideal_lem_328 (schemesCurvesDef_618 T h.valid) hft
        [SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length)
      ((schemes_curves_prop_lem_326 (schemesCurvesDef_618 T h.valid) h_step_hyp_31870 h_eq_hyp_1126 hft polynomial_rings_eq_of_mvpoly_poly_lem_560
        [SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length).trans h_eq_hyp_4214)
      ((schemes_curves_prop_of_ideal_lem_204 (schemesCurvesDef_618 T h.valid) h_eq_hyp_1126 hft
        [SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length).trans h_step_hyp_6248.symm)
      h_step_hyp_63114
  have hV₂ : ((((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
        (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
        (schemesCurvesDef_756 T h.valid)).idealDef_138
      [SchemesCurvesNs346.idealIdealDef_58
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
        (idealDef_108 T h.valid)])).CoreArithmeticModelNs := by
    rw [← h_eq_hyp_6180]
    exact hVc
  have hcmp : AlgebraicGeometry.LocallyOfFiniteType (schemesCurvesDef_756 T h.valid ≫ T.schemesCurvesDef_52) := by
    rw [← schemes_curves_eq_lem_124 T h.valid]
    exact h_finite_hyp_76
  have h_step_hyp_54964 : SchemesCurvesNs646 T.base T.schemesCurvesDef_52 T.ideal 1
      (AlgebraicGeometry.Scheme.Hom.ker e) := by
    have hx := hadm
    rw [h_step_hyp_6248] at hx
    exact hx
  have h_eq_hyp_322 := SchemesCurvesNs646.schemes_curves_prop_of_ideal_scheme_lem_278 T.schemesCurvesDef_52 h_step_hyp_54964
    (schemesCurvesDef_756 T h.valid) (SchemesCurvesNs680.schemes_curves_prop_lem_316 T h.valid)
  have hA1 : ∀ m : ℕ, m = 1 →
      @SchemesCurvesNs646 T.base _ (schemesCurvesDef_618 T h.valid).scheme
        (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 h_finite_hyp_76
        (T.ideal.comap (schemesCurvesDef_756 T h.valid)) m
        ((AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)) := by
    rintro m rfl
    exact @schemes_curves_prop_of_ideal_scheme_lem_226 T.base _ (schemesCurvesDef_618 T h.valid).scheme
      (schemesCurvesDef_756 T h.valid ≫ T.schemesCurvesDef_52) (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 hcmp h_finite_hyp_76
      (T.ideal.comap (schemesCurvesDef_756 T h.valid)) (T.ideal.comap (schemesCurvesDef_756 T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid))
      ((AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)) 1
      (schemes_curves_eq_lem_124 T h.valid).symm rfl rfl h_eq_hyp_322
  have hbase := SchemesCurvesNs246.schemes_curves_prop_lem_1280 h_eq_hyp_2502 P T h
  have h_step_hyp_2646 : ∀ m : ℕ, (schemesCurvesDef_618 T h.valid).mult = m →
      SchemesCurvesNs646 (schemesCurvesDef_618 T h.valid).base
        ((idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).proj
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length ≫
          (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
        ((idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).ideal
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length) m
        (SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)) := by
    rintro m rfl
    exact schemes_curves_prop_of_ideal_lem_138 h_eq_hyp_2502 (schemesCurvesDef_618 T h.valid) h_eq_hyp_3350 h_eq_hyp_1448
      (idealDef_108 T h.valid) hbase
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length le_rfl
  have hA2 : ∀ m : ℕ, m = 1 →
      @SchemesCurvesNs646 T.base _ (schemesCurvesDef_618 T h.valid).scheme
        (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 h_finite_hyp_76
        (T.ideal.comap (schemesCurvesDef_756 T h.valid)) m
        (SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)) := by
    rintro m rfl
    exact @schemes_curves_prop_of_ideal_scheme_lem_226 T.base _ (schemesCurvesDef_618 T h.valid).scheme
      ((idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).proj
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length ≫
        (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 hft h_finite_hyp_76
      ((idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).ideal
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length)
      (T.ideal.comap (schemesCurvesDef_756 T h.valid))
      (SchemesCurvesNs346.idealIdealDef_58
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
        (idealDef_108 T h.valid))
      (SchemesCurvesNs346.idealIdealDef_58
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
        (idealDef_108 T h.valid)) 1
      (schemes_curves_eq_lem_1752 (schemesCurvesDef_618 T h.valid))
      ((schemes_curves_eq_of_ideal_scheme_lem_376 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length).trans
        h_eq_hyp_4214)
      rfl (h_step_hyp_2646 1 h_eq_hyp_1126)
  have h_step_hyp_15818 : P ((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
      (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
      (schemesCurvesDef_756 T h.valid)).dim :=
    hmono _ _ (h_eq_hyp_2502.schemes_curves_le_lem_278 T h.valid) h.val_fld_4430
  have h_step_hyp_24344 : ∀ x : ↥(((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
      (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
      (schemesCurvesDef_756 T h.valid)).scheme),
      idealIdealDef_62 (((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
        (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
        (schemesCurvesDef_756 T h.valid)).ideal) x ≤
      (((((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
        (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
        (schemesCurvesDef_756 T h.valid)).mult) : ℕ) : ℕ∞) := by
    intro x
    show idealIdealDef_62 (T.ideal.comap (schemesCurvesDef_756 T h.valid)) x ≤ ((T.mult : ℕ) : ℕ∞)
    rw [schemes_curves_eq_of_ideal_scheme_lem_772 T.base T.schemesCurvesDef_52 (schemesCurvesDef_756 T h.valid) T.ideal x]
    exact h.schemes_curves_prop_of_ideal_scheme_lem_544 _
  have h_scheme_hyp_46 : (((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
      (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
      (schemesCurvesDef_756 T h.valid)).mult) = 1 := h_step_hyp_6248
  have h_scheme_hyp_42 : (((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
      (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
      (schemesCurvesDef_756 T h.valid)).boundary)
      = [(AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid)] := rfl
  have h_eq_hyp_1722 := schemes_curves_prop_of_ideal_lem_24 core_arithmetic_prop_lem_2620 P hmono (A 0) B (hspec 0)
    ((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
      (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_756 T h.valid))
    hpb.1 h_step_hyp_15818 h_step_hyp_24344 h_scheme_hyp_46
    ((AlgebraicGeometry.Scheme.Hom.ker e).comap (schemesCurvesDef_756 T h.valid))
    (SchemesCurvesNs346.idealIdealDef_58
      (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
        (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
      (idealDef_108 T h.valid))
    h_scheme_hyp_42 h_step_hyp_40914 hV₂ (hA1 T.mult h_step_hyp_6248) (hA2 T.mult h_step_hyp_6248)
  have h_zmod_eq_hyp_14 : (schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_28.SchemesCurvesNs26
      (A 0 (idealDef_54 (schemesCurvesDef_618 T h.valid)
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary) hft
        [SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length)).toSchemesCurvesNs174 := by
    rw [heq]
    refine SchemesCurvesNs174.SchemesCurvesNs26.trans
      (schemes_curves_prop_of_ideal_scheme_lem_314 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
        (schemesCurvesDef_618 T h.valid).ideal (schemesCurvesDef_618 T h.valid).mult
        (schemesCurvesDef_618 T h.valid).boundary
        ((SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (idealDef_54 (schemesCurvesDef_618 T h.valid)
            (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
              (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary) hft
            [SchemesCurvesNs346.idealIdealDef_58
              (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
                (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
              (idealDef_108 T h.valid)]
            (schemesCurvesDef_618 T h.valid).boundary.length)).toSchemesCurvesNs174).idealSchemeDef_92
          ((idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
              (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).proj
            (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
              (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length ≫
            (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
          ((idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
              (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).ideal
            (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
              (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length)
          (schemesCurvesDef_618 T h.valid).mult
          ((idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
              (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).boundary
            (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
              (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary).length) artin_galois_eq_lem_782)
        hinv) ?_
    exact SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_860 _
  have h_step_hyp_43266 : HEq ((A 0 (idealDef_54 (schemesCurvesDef_618 T h.valid)
        (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary) hft
        [SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)]
        (schemesCurvesDef_618 T h.valid).boundary.length)).toSchemesCurvesNs174)
      ((A 0 (((T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).schemeDef_36
          (schemesCurvesDef_618 T h.valid).scheme (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
          (schemesCurvesDef_756 T h.valid)).idealDef_138
        [SchemesCurvesNs346.idealIdealDef_58
          (idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
            (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary)
          (idealDef_108 T h.valid)])).toSchemesCurvesNs174) := by
    rw [h_eq_hyp_6180]
  have hcast := eq_of_heq h_step_hyp_43266
  rw [hcast] at h_zmod_eq_hyp_14
  exact hpb.2.schemes_curves_prop_of_scheme_lem_502 (h_eq_hyp_1722.trans h_zmod_eq_hyp_14.symm)

theorem schemes_curves_prop_of_closed_scheme_lem_2
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : T.boundary = []) (h_step_hyp_6248 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hadm : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52],
      SchemesCurvesNs646 T.base T.schemesCurvesDef_52 T.ideal T.mult
        (AlgebraicGeometry.Scheme.Hom.ker e))
    (hV : (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).CoreArithmeticModelNs) :
    SchemesCurvesNs138 (schemesCurvesDef_756 T h.valid)
      (schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_28
      (A 0 (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e])).toSchemesCurvesNs174 := by
  have h_nat_deg_hyp_62 : (schemesCurvesDef_618 T h.valid).boundary = [] :=
    (schemes_curves_eq_lem_3782 T h.valid).trans
      ((congrArg
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (schemesCurvesDef_756 T h.valid)))
          supp_coeff_le_of_mvpoly_poly_lem_80).trans List.map_nil)
  have h_eq_zero_hyp_68 : (schemesCurvesDef_618 T h.valid).boundary.length = 0 := congrArg List.length h_nat_deg_hyp_62
  have hs : SchemesCurvesNs246.schemesCurvesDef_316 T h.valid hinv A
      = idealSchemeDef_94 (schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 (schemesCurvesDef_618 T h.valid).ideal
          (schemesCurvesDef_618 T h.valid).mult (schemesCurvesDef_618 T h.valid).boundary := by
    show SchemesCurvesNs346.idealAbsDef_2 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)
        (schemesCurvesDef_618 T h.valid) ((schemesCurvesDef_618 T h.valid).boundary.length) = _
    rw [h_eq_zero_hyp_68]
    exact schemes_curves_eq_lem_340 hinv T (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T) _
  obtain ⟨hft, hVc, _, artin_galois_eq_lem_782, heq, _⟩ :=
    SchemesCurvesNs246.schemes_curves_prop_lem_784 h_eq_hyp_2502 hinv P hmono A B hspec T h
  exact schemes_curves_prop_of_closed_scheme_lem_68 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 hinv P hmono A B hspec T h supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_6248
    e hadm hV (SchemesCurvesNs246.schemesCurvesDef_316 T h.valid hinv A) hs hft hVc artin_galois_eq_lem_782 heq

theorem schemes_curves_prop_of_closed_scheme_lem_48
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : T.boundary = []) (h_step_hyp_6248 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (h_step_hyp_260 : ∀ x : ↥T.scheme, x ∈ (AlgebraicGeometry.Scheme.Hom.ker e).support →
      ∃ (U : T.scheme.Opens) (n : ℕ) (c : SchemesCurvesNs632 T.schemesCurvesDef_52 U n) (j : Fin n),
        x ∈ U ∧ idealSchemeIdealDef_4 (AlgebraicGeometry.Scheme.Hom.ker e) U =
          c.mvpolyPolyIdealDef_54 ({j} : Finset (Fin n)))
    (hle : AlgebraicGeometry.Scheme.Hom.ker e ≤ T.ideal)
    (hV : (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).CoreArithmeticModelNs) :
    SchemesCurvesNs138 (schemesCurvesDef_756 T h.valid)
      (schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_28
      (A 0 (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e])).toSchemesCurvesNs174 := by
  have := h.valid.val_fld_6262
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine schemes_curves_prop_of_closed_scheme_lem_2 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 hinv P hmono A B hspec T h supp_coeff_le_of_mvpoly_poly_lem_80
    h_step_hyp_6248 e ?_ hV
  intro h_step_hyp_51110
  have : AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52 := h_step_hyp_51110
  rw [h_step_hyp_6248]
  exact schemes_curves_prop_of_ideal_supp_lem_62 T.schemesCurvesDef_52 T.ideal
    (AlgebraicGeometry.Scheme.Hom.ker e) h_step_hyp_260 hle

theorem schemes_curves_prop_of_closed_scheme_lem_74
    (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (core_arithmetic_prop_lem_2620 : SchemesCurvesNs934.SchemesCurvesNs278.{u}) (hinv : IdealSchemeStruct56.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → SchemesCurvesNs54.{u}) (B : SchemesCurvesNs54.{u})
    (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : T.boundary = []) (h_step_hyp_6248 : T.mult = 1)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (log_height_le_lem_26 : IsIdealSchemePropPred2 T.schemesCurvesDef_52 (AlgebraicGeometry.Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (matrix_eq_zero_lem_168 : T.ideal = idealSchemeIdealDef_14 e J)
    (hV : (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e]).CoreArithmeticModelNs) :
    SchemesCurvesNs138 (schemesCurvesDef_756 T h.valid)
      (schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_28
      (A 0 (T.idealDef_138 [AlgebraicGeometry.Scheme.Hom.ker e])).toSchemesCurvesNs174 := by
  have := h.valid.val_fld_6262
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  refine schemes_curves_prop_of_closed_scheme_lem_48 h_eq_hyp_2502 core_arithmetic_prop_lem_2620 hinv P hmono A B hspec T h supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_6248
    e ?_ ?_ hV
  · intro x hx
    exact schemes_curves_exists_of_ideal_supp_lem_2 T.schemesCurvesDef_52
      (AlgebraicGeometry.Scheme.Hom.ker e) log_height_le_lem_26 x hx
  · rw [matrix_eq_zero_lem_168, schemes_curves_eq_of_ideal_scheme_lem_714]
    intro U
    exact AlgebraicGeometry.Scheme.Hom.le_ker_comp ..

end SchemesCurvesNs504

end SchemesCurvesNs936
