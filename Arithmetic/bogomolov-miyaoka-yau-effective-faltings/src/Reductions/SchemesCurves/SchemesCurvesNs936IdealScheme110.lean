import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedIdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.CoreArithmetic.SchemesCurvesNs936CoreArithmeticLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def idealSchemeDef_110 (T : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) : SchemesCurvesNs932.{u} where
  base := T.base
  instField := inferInstance
  scheme := X'
  schemesCurvesDef_52 := q
  ideal := I'
  mult := T.mult
  boundary := idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary

theorem schemes_curves_eq_of_ideal_scheme_lem_760 (T : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (idealSchemeDef_110 T π q I').base = T.base := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_358 (T : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (idealSchemeDef_110 T π q I').scheme = X' := rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_552 (T : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (idealSchemeDef_110 T π q I').schemesCurvesDef_52 = q := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_490 (T : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (idealSchemeDef_110 T π q I').ideal = I' := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_960 (T : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (idealSchemeDef_110 T π q I').mult = T.mult := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_666 (T : SchemesCurvesNs932.{u}) {X' : Scheme.{u}}
    (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (idealSchemeDef_110 T π q I').boundary =
      idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary := rfl

theorem schemes_curves_eq_of_ideal_supp_lem_48 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : SchemesCurvesNs742 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (x' : ↥X')
    (hx' : x' ∉ (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).support) :
    idealIdealDef_62 I' x' = idealIdealDef_62 T.ideal (π x') := by
  have hE : idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      = (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_404]
  have hx2 : x' ∉ ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π).support := by
    rw [← hE]
    exact hx'
  have htop : IsIdealPrimeAbsExistsPred4 ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π) x' = ⊤ := by
    by_contra coeff_ne_zero_of_val_lem
    exact hx2 ((supp_iff_of_ideal_lem_14 _ _).2 coeff_ne_zero_of_val_lem)
  have hst : IsIdealPrimeAbsExistsPred4 (T.ideal.comap π) x' = IsIdealPrimeAbsExistsPred4 I' x' := by
    rw [← hI', schemes_curves_eq_of_ideal_lem_438, schemes_curves_eq_of_ideal_lem_284, htop, ← Ideal.one_eq_top, one_pow, one_mul]
  exact (schemes_curves_eq_of_ideal_lem_354 hst).symm.trans
    (h_step_hyp_854.prop_fld_1662 T hT.valid X' π
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) hπ x' hx' T.ideal)

theorem schemes_curves_prop_of_ideal_scheme_lem_122 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (_h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : SchemesCurvesNs742 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    {J : Finset (Fin T.boundary.length)} {C' : Set ↥X'}
    (hC' : C' ∈ mvpoly_poly_ideal_eq_lem_2
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
      (J.image (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)))
    (hoff : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∉
      (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).support) :
    idealIrredIdealDef_2 I' C' = idealIrredIdealDef_2 T.ideal (⇑π '' C') := by
  have hgen : IsGenericPoint (irred_prop_of_ideal_scheme_lem hC').genericPoint C' :=
    schemes_curves_prop_of_ideal_scheme_lem_190 hC'
  have h_irred_hyp_70 : IsIrreducible (⇑π '' C') :=
    (irred_prop_of_ideal_scheme_lem hC').image _ π.continuous.continuousOn
  have h_step_hyp_53490 : closure (⇑π '' C')
      = closure ({π (irred_prop_of_ideal_scheme_lem hC').genericPoint} : Set ↥T.scheme) :=
    schemes_curves_eq_of_cont_lem_4 (f := ⇑π) π.continuous hgen
  have h2 : idealIrredIdealDef_2 T.ideal (⇑π '' C')
      = idealIdealDef_62 T.ideal (π (irred_prop_of_ideal_scheme_lem hC').genericPoint) := by
    rw [schemes_curves_eq_of_ideal_irred_lem_2 T.ideal h_irred_hyp_70]
    have h3 : closure ({h_irred_hyp_70.genericPoint} : Set ↥T.scheme)
        = closure ({π (irred_prop_of_ideal_scheme_lem hC').genericPoint} : Set ↥T.scheme) := by
      rw [← h_step_hyp_53490]
      simp
    rw [(inseparable_iff_closure_eq.mpr h3).eq]
  rw [schemes_curves_eq_of_ideal_scheme_lem_948 I' hC', h2]
  exact schemes_curves_eq_of_ideal_supp_lem_48 h_step_hyp_854 hT π hπ I' hI' _ hoff

private theorem schemes_curves_eq_of_ideal_scheme_lem_516 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (idealIdealSchemeDef_14 π Z L).get (idealSchemeDef_20 π Z L j) = idealIdealSchemeDef_4 π Z (L.get j) := by
  have hlt : ((idealSchemeDef_20 π Z L j : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ)
      < (L.map (idealIdealSchemeDef_4 π Z)).length := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_364]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  exact List.getElem_map _

private theorem schemes_curves_eq_of_ideal_scheme_lem_110 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (idealIdealSchemeDef_14 π Z L).get (idealSchemeDef_76 π Z L) = idealIdealSchemeDef_24 π Z := by
  have IsSumExistsPred28 : (L.map (idealIdealSchemeDef_4 π Z)).length
      ≤ ((idealSchemeDef_76 π Z L : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_594]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right IsSumExistsPred28]
  simp [schemes_curves_eq_of_ideal_scheme_lem_594]

private theorem inj_prop_of_ideal_scheme_lem {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (idealSchemeDef_20 π Z L) := by
  intro i j hij
  have core_arithmetic_eq_lem_15176 : ((idealSchemeDef_20 π Z L i : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ)
      = ((idealSchemeDef_20 π Z L j : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ) := by rw [hij]
  rw [schemes_curves_eq_of_ideal_scheme_lem_364, schemes_curves_eq_of_ideal_scheme_lem_364] at core_arithmetic_eq_lem_15176
  exact Fin.val_injective core_arithmetic_eq_lem_15176

private theorem schemes_curves_eq_of_ideal_scheme_lem_50 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (i : Fin (idealIdealSchemeDef_14 π Z L).length) :
    i = idealSchemeDef_76 π Z L ∨ ∃ j : Fin L.length, idealSchemeDef_20 π Z L j = i := by
  have hlen := schemes_curves_eq_of_ideal_scheme_lem_20 π Z L
  have hi : (i : ℕ) < (idealIdealSchemeDef_14 π Z L).length := i.isLt
  have hlt : (i : ℕ) < L.length + 1 := by omega
  rcases Nat.lt_or_ge (i : ℕ) L.length with hj | hj
  · exact Or.inr ⟨⟨(i : ℕ), hj⟩, Fin.val_injective (by rw [schemes_curves_eq_of_ideal_scheme_lem_364])⟩
  · refine Or.inl (Fin.val_injective ?_)
    rw [schemes_curves_eq_of_ideal_scheme_lem_594]
    omega

private theorem schemes_curves_eq_of_ideal_scheme_lem_644 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (idealIdealSchemeDef_14 π Z L).length))
    (hnew : idealSchemeDef_76 π Z L ∉ J') :
    (idealSchemeDef_16 π Z L J').image (idealSchemeDef_20 π Z L) = J' := by
  classical
  ext i
  simp only [Finset.mem_image, schemes_curves_iff_of_ideal_scheme_lem_6]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    rcases schemes_curves_eq_of_ideal_scheme_lem_50 π Z L i with rfl | ⟨j, rfl⟩
    · exact absurd hi hnew
    · exact ⟨j, hi, rfl⟩

private theorem card_eq_of_ideal_scheme_lem_4 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (idealIdealSchemeDef_14 π Z L).length)) (hnew : idealSchemeDef_76 π Z L ∉ J') :
    (idealSchemeDef_16 π Z L J').card = J'.card := by
  classical
  have h1 := Finset.card_image_of_injective (idealSchemeDef_16 π Z L J') (inj_prop_of_ideal_scheme_lem π Z L)
  rw [schemes_curves_eq_of_ideal_scheme_lem_644 π Z L J' hnew] at h1
  exact h1.symm

private theorem card_eq_of_ideal_scheme_lem_8 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (idealIdealSchemeDef_14 π Z L).length)) (hnew : idealSchemeDef_76 π Z L ∈ J') :
    (idealSchemeDef_16 π Z L J').card + 1 = J'.card := by
  classical
  have h_step_hyp_6472 : (idealSchemeDef_16 π Z L J').image (idealSchemeDef_20 π Z L) = J'.erase (idealSchemeDef_76 π Z L) := by
    ext i
    simp only [Finset.mem_image, schemes_curves_iff_of_ideal_scheme_lem_6, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      intro hc
      have zmodDef_48 : ((idealSchemeDef_20 π Z L j : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ)
          = ((idealSchemeDef_76 π Z L : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ) := by rw [hc]
      rw [schemes_curves_eq_of_ideal_scheme_lem_364, schemes_curves_eq_of_ideal_scheme_lem_594] at zmodDef_48
      exact absurd zmodDef_48 (Nat.ne_of_lt j.isLt)
    · rintro ⟨coeff_ne_zero_of_val_lem, hi⟩
      rcases schemes_curves_eq_of_ideal_scheme_lem_50 π Z L i with rfl | ⟨j, rfl⟩
      · exact absurd rfl coeff_ne_zero_of_val_lem
      · exact ⟨j, hi, rfl⟩
  have h1 := Finset.card_image_of_injective (idealSchemeDef_16 π Z L J') (inj_prop_of_ideal_scheme_lem π Z L)
  rw [h_step_hyp_6472, Finset.card_erase_of_mem hnew] at h1
  have h2 : 1 ≤ J'.card := Finset.card_pos.2 ⟨_, hnew⟩
  omega

private theorem schemes_curves_iff_of_scheme_lem_26 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hq : AlgebraicGeometry.Smooth q)
    (hπ : SchemesCurvesNs742 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (i : Fin T.boundary.length) (x' : ↥X') :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
        ((↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ∩
            (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
      idealIdealDef_62 ((T.boundary.get i).comap π) x'
        = idealIdealDef_62 (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
          + (ε : ℕ∞) *
            idealIdealDef_62 (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) x' := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hq
  have h_mem_hyp_3774 : T.boundary.get i ∈ T.boundary := by simp
  obtain ⟨U', ε, h_step_hyp_34408, h_step_hyp_44816, h_step_hyp_24738, h_le_hyp_9768⟩ :=
    h_step_hyp_854.val_fld_3872 T hT.valid (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      (schemes_curves_prop_lem_82 h_step_hyp_854 hT h) (schemes_curves_prop_lem_888 h_step_hyp_854 hT h) X' π hπ
      (T.boundary.get i) h_mem_hyp_3774 x'
  refine ⟨ε, h_step_hyp_44816, h_step_hyp_24738, ?_⟩
  have : AlgebraicGeometry.Smooth U'.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U'.ι ≫ q) := inferInstance
  have e1 : idealIdealDef_62 (((T.boundary.get i).comap π).comap U'.ι) ⟨x', h_step_hyp_34408⟩
      = idealIdealDef_62 ((T.boundary.get i).comap π) x' :=
    schemes_curves_eq_of_ideal_scheme_lem_772 T.base q U'.ι ((T.boundary.get i).comap π) ⟨x', h_step_hyp_34408⟩
  have e2 : idealIdealDef_62 ((idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι) ⟨x', h_step_hyp_34408⟩
      = idealIdealDef_62 (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
          (T.boundary.get i)) x' :=
    schemes_curves_eq_of_ideal_scheme_lem_772 T.base q U'.ι
      (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) (T.boundary.get i))
      ⟨x', h_step_hyp_34408⟩
  have matrix_linear_eq_lem_9940 : idealIdealDef_62 ((idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).comap U'.ι)
        ⟨x', h_step_hyp_34408⟩
      = idealIdealDef_62 (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) x' :=
    schemes_curves_eq_of_ideal_scheme_lem_772 T.base q U'.ι
      (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) ⟨x', h_step_hyp_34408⟩
  have hmul := schemes_curves_eq_of_ideal_scheme_lem_602 T.base (U'.ι ≫ q)
      ((idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι)
      (((idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
      ⟨x', h_step_hyp_34408⟩
  have deriv_coeff_nat_deg_le_lem_6 := schemes_curves_eq_of_ideal_scheme_lem_968 T.base (U'.ι ≫ q)
      ((idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).comap U'.ι) ε
      ⟨x', h_step_hyp_34408⟩
  have h4 : idealIdealDef_62 (((idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).comap U'.ι)
        ^ ε) ⟨x', h_step_hyp_34408⟩
      = (ε : ℕ∞) *
        idealIdealDef_62 (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) x' :=
    deriv_coeff_nat_deg_le_lem_6.trans (congrArg (fun z : ℕ∞ => (ε : ℕ∞) * z) matrix_linear_eq_lem_9940)
  calc idealIdealDef_62 ((T.boundary.get i).comap π) x'
      = idealIdealDef_62 (((T.boundary.get i).comap π).comap U'.ι) ⟨x', h_step_hyp_34408⟩ := e1.symm
    _ = idealIdealDef_62 ((idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι *
          ((idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
          ⟨x', h_step_hyp_34408⟩ := by rw [h_le_hyp_9768]
    _ = idealIdealDef_62 ((idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι) ⟨x', h_step_hyp_34408⟩
        + idealIdealDef_62 (((idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).comap U'.ι)
            ^ ε) ⟨x', h_step_hyp_34408⟩ := hmul
    _ = idealIdealDef_62 (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
        + (ε : ℕ∞) *
          idealIdealDef_62 (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) x' := by
        rw [e2, h4]

private theorem schemes_curves_eq_of_ideal_scheme_lem_628 {X Y : Scheme.{u}} (f : Y ⟶ X) (l : List X.IdealSheafData) :
    (l.foldr (· * ·) ⊤).comap f = (l.map (fun A => A.comap f)).foldr (· * ·) ⊤ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.foldr_cons, List.map_cons,
      AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ih]

theorem schemes_curves_prop_of_ideal_scheme_lem_114 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : SchemesCurvesNs742 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 (idealSchemeDef_110 T π q I'))
    {J' : Finset (Fin (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      T.boundary).length)}
    (hJ' : idealSchemeDef_76 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ mvpoly_poly_ideal_eq_lem_2
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) J')
    (U : T.scheme.Opens)
    (hU : π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈ U)
    (a : Fin T.boundary.length → ℕ)
    (h_step_hyp_18768 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    {C₀ : Set ↥T.scheme}
    (hC₀ : C₀ ∈ idealSchemeDef_96 T.ideal T.mult T.boundary)
    (h_step_hyp_31200 : π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈ C₀) :
    idealIrredIdealDef_2 I' C' + (T.mult : ℕ∞) =
      ((∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + idealIrredIdealDef_2 T.ideal C₀ := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hC'' : C' ∈ mvpoly_poly_ideal_eq_lem_2 (idealSchemeDef_110 T π q I').boundary J' := hC'
  have h_step_hyp_9666 : ∀ i : Fin (idealIdealSchemeDef_14 π
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary).length,
      ((irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
        ((idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => supp_iff_lem_52 h_step_hyp_854 hT' hC'' i
  have h_mem_hyp_2436 : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
      (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).support := by
    have hx := (h_step_hyp_9666 (idealSchemeDef_76 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)).2 hJ'
    rwa [schemes_curves_eq_of_ideal_scheme_lem_110] at hx
  have h_step_hyp_31006 : idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      ∈ (idealSchemeDef_110 T π q I').boundary := by
    simp only [schemes_curves_eq_of_ideal_scheme_lem_666]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have h_step_hyp_42890 : idealIdealDef_62 (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
      (irred_prop_of_ideal_scheme_lem hC').genericPoint = 1 :=
    h_step_hyp_854.supp_mem_lem_74 (idealSchemeDef_110 T π q I') hT'.valid
      (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) h_step_hyp_31006
      (irred_prop_of_ideal_scheme_lem hC').genericPoint h_mem_hyp_2436
  have h_step_hyp_32530 : idealIdealDef_62 ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π)
      (irred_prop_of_ideal_scheme_lem hC').genericPoint = 1 := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_404]
    exact h_step_hyp_42890
  have h3 : idealIdealDef_62 (T.ideal.comap π) (irred_prop_of_ideal_scheme_lem hC').genericPoint
      = (T.mult : ℕ∞) + idealIdealDef_62 I' (irred_prop_of_ideal_scheme_lem hC').genericPoint := by
    rw [← hI', schemes_curves_eq_of_ideal_scheme_lem_602 T.base q, schemes_curves_eq_of_ideal_scheme_lem_968 T.base q, h_step_hyp_32530, mul_one]
  have h_mvpoly_poly_eq_hyp_4 : ∀ i ∈ idealDef_152 T.ideal T.mult T.boundary,
      (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme)
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
    intro i hi
    rw [supp_eq_lem_66 h_step_hyp_854 hT h, schemes_curves_eq_of_ideal_scheme_lem_26]
    rintro y ⟨C, h_poly_hyp_52, h_step_hyp_36306⟩
    exact (supp_iff_lem_46 h_step_hyp_854 hT
      (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary h_poly_hyp_52) i).2 hi h_step_hyp_36306
  have h_step_hyp_3074 : ∀ (i : Fin T.boundary.length) (V : T.scheme.Opens),
      π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈ V →
      ((↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme)
          ∩ (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) →
      i ∈ idealDef_152 T.ideal T.mult T.boundary := by
    intro i V h_step_hyp_35314 h_scheme_hyp_2
    have h_mem_hyp_1080 : C₀ ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary (idealDef_152 T.ideal T.mult T.boundary) :=
      schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary hC₀
    have h_irred_hyp_28 : IsIrreducible C₀ := irred_prop_of_ideal_scheme_lem h_mem_hyp_1080
    have h_subset_hyp_42 : C₀ ⊆ (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
      rw [supp_eq_lem_66 h_step_hyp_854 hT h, schemes_curves_eq_of_ideal_scheme_lem_26]
      intro y hy
      exact ⟨C₀, hC₀, hy⟩
    have hclosed : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      (T.boundary.get i).support.2
    have polynomial_rings_eq_lem_148 : closure (C₀ ∩ (V : Set ↥T.scheme))
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      closure_minimal (fun z hz => h_scheme_hyp_2 ⟨h_subset_hyp_42 hz.1, hz.2⟩) hclosed
    have h_step_hyp_51202 : C₀ ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
      intro y hy
      refine polynomial_rings_eq_lem_148 ?_
      rw [mem_closure_iff]
      intro W hW h_step_hyp_4652
      obtain ⟨z, hzC, h_le_hyp_14420, hzV⟩ :=
        h_irred_hyp_28.2 W (V : Set ↥T.scheme) hW V.isOpen ⟨y, hy, h_step_hyp_4652⟩
          ⟨π (irred_prop_of_ideal_scheme_lem hC').genericPoint, h_step_hyp_31200, h_step_hyp_35314⟩
      exact ⟨z, h_le_hyp_14420, hzC, hzV⟩
    exact (supp_iff_lem_46 h_step_hyp_854 hT h_mem_hyp_1080 i).1 h_step_hyp_51202
  have h_mem_hyp_1244 : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈ π ⁻¹ᵁ U := hU
  have h_step_hyp_7684 : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap (π ∣_ U) = (A.comap π).comap (π ⁻¹ᵁ U).ι := by
    intro A
    have h1 : A.comap ((π ∣_ U) ≫ U.ι) = A.comap ((π ⁻¹ᵁ U).ι ≫ π) := by
      rw [morphismRestrict_ι]
    simpa only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp] using h1
  have h_eq_hyp_6784 : (T.ideal.comap π).comap (π ⁻¹ᵁ U).ι
      = (List.ofFn fun i : Fin T.boundary.length =>
          ((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i).foldr (· * ·) ⊤ := by
    rw [← h_step_hyp_7684 T.ideal, h_step_hyp_18768, schemes_curves_eq_of_ideal_scheme_lem_628]
    congr 1
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, h_step_hyp_7684]
  have : AlgebraicGeometry.Smooth (π ⁻¹ᵁ U).ι := inferInstance
  have : AlgebraicGeometry.Smooth ((π ⁻¹ᵁ U).ι ≫ q) := inferInstance
  have e0 : idealIdealDef_62 ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩
      = idealIdealDef_62 (T.ideal.comap π) (irred_prop_of_ideal_scheme_lem hC').genericPoint :=
    schemes_curves_eq_of_ideal_scheme_lem_772 T.base q (π ⁻¹ᵁ U).ι (T.ideal.comap π)
      ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩
  have h_step_hyp_24402 : ∀ i : Fin T.boundary.length,
      idealIdealDef_62 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι)
          ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩
        = idealIdealDef_62 ((T.boundary.get i).comap π)
            (irred_prop_of_ideal_scheme_lem hC').genericPoint :=
    fun i => schemes_curves_eq_of_ideal_scheme_lem_772 T.base q (π ⁻¹ᵁ U).ι ((T.boundary.get i).comap π)
      ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩
  have e2 : idealIdealDef_62 ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩
      = ∑ i : Fin T.boundary.length,
          idealIdealDef_62 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
            ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩ := by
    rw [h_eq_hyp_6784, schemes_curves_eq_of_ideal_scheme_lem_938 T.base ((π ⁻¹ᵁ U).ι ≫ q)
      ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have matrix_linear_eq_lem_9940 : ∀ i : Fin T.boundary.length,
      idealIdealDef_62 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
          ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩
        = (a i : ℕ∞) * idealIdealDef_62 ((T.boundary.get i).comap π)
            (irred_prop_of_ideal_scheme_lem hC').genericPoint := by
    intro i
    have hp := schemes_curves_eq_of_ideal_scheme_lem_968 T.base ((π ⁻¹ᵁ U).ι ≫ q)
      (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι) (a i)
      ⟨(irred_prop_of_ideal_scheme_lem hC').genericPoint, h_mem_hyp_1244⟩
    exact hp.trans (congrArg (fun z : ℕ∞ => (a i : ℕ∞) * z) (h_step_hyp_24402 i))
  have h1 : idealIdealDef_62 (T.ideal.comap π) (irred_prop_of_ideal_scheme_lem hC').genericPoint
      = ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
          idealIdealDef_62 ((T.boundary.get i).comap π)
            (irred_prop_of_ideal_scheme_lem hC').genericPoint := by
    rw [← e0, e2]
    exact Finset.sum_congr rfl fun i _ => matrix_linear_eq_lem_9940 i
  have h_step_hyp_40996 : ∀ i : Fin T.boundary.length,
      idealIdealDef_62 ((T.boundary.get i).comap π)
          (irred_prop_of_ideal_scheme_lem hC').genericPoint
        = (((if idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ idealDef_152 T.ideal T.mult T.boundary then 1 else 0) : ℕ) : ℕ∞) := by
    intro i
    obtain ⟨ε, h_step_hyp_44816, h_step_hyp_24738, h_le_hyp_9768⟩ :=
      schemes_curves_iff_of_scheme_lem_26 h_step_hyp_854 hT h π q hT'.valid.smooth hπ i
        (irred_prop_of_ideal_scheme_lem hC').genericPoint
    have h_step_hyp_13496 : idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        (T.boundary.get i) ∈ (idealSchemeDef_110 T π q I').boundary := by
      simp only [schemes_curves_eq_of_ideal_scheme_lem_666]
      exact List.mem_append_left _
        (List.mem_map_of_mem
          (f := idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) (by simp))
    have hstrict : idealIdealDef_62 (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
          (T.boundary.get i)) (irred_prop_of_ideal_scheme_lem hC').genericPoint
        = ((if idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0 : ℕ) : ℕ∞) := by
      by_cases hi : idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
      · have hmem := (h_step_hyp_9666
          (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i)).2 hi
        rw [schemes_curves_eq_of_ideal_scheme_lem_516] at hmem
        have matrix_linear_le_lem_796 : idealIdealDef_62 (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
            (T.boundary.get i)) (irred_prop_of_ideal_scheme_lem hC').genericPoint = 1 :=
          h_step_hyp_854.supp_mem_lem_74 (idealSchemeDef_110 T π q I') hT'.valid _ h_step_hyp_13496 _ hmem
        rw [matrix_linear_le_lem_796]
        simp [hi]
      · have hnot : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∉
            (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
              (T.boundary.get i)).support := by
          intro hc
          refine hi ((h_step_hyp_9666
            (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i)).1 ?_)
          rw [schemes_curves_eq_of_ideal_scheme_lem_516]
          exact hc
        rw [(supp_iff_of_ideal_lem_4 _ _).2 hnot]
        simp [hi]
    have h_step_hyp_4088 : ε = (if i ∈ idealDef_152 T.ideal T.mult T.boundary then 1 else 0) := by
      by_cases hi : i ∈ idealDef_152 T.ideal T.mult T.boundary
      · rw [if_pos hi]
        exact h_step_hyp_24738.2 ⟨⊤, trivial, fun y hy => h_mvpoly_poly_eq_hyp_4 i hi hy.1⟩
      · rw [if_neg hi]
        rcases h_step_hyp_44816 with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨V, h_step_hyp_35314, h_scheme_hyp_2⟩ := h_step_hyp_24738.1 h1
          exact hi (h_step_hyp_3074 i V h_step_hyp_35314 h_scheme_hyp_2)
    rw [h_le_hyp_9768, hstrict, h_step_hyp_42890, mul_one, h_step_hyp_4088, Nat.cast_add]
  have hA : ∑ i : Fin T.boundary.length,
      a i * ((if idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
        then 1 else 0 : ℕ))
      = ∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J', a i := by
    simp [idealSchemeDef_16, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have hB : ∑ i : Fin T.boundary.length,
      a i * ((if i ∈ idealDef_152 T.ideal T.mult T.boundary then 1 else 0 : ℕ))
      = ∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j := by
    simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
  have log_height_abs_le_lem : ∑ i : Fin T.boundary.length,
      a i * ((if idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
          then 1 else 0)
        + (if i ∈ idealDef_152 T.ideal T.mult T.boundary then 1 else 0))
      = (∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J', a i)
        + ∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j := by
    calc ∑ i : Fin T.boundary.length,
        a i * ((if idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0)
          + (if i ∈ idealDef_152 T.ideal T.mult T.boundary then 1 else 0))
        = ∑ i : Fin T.boundary.length,
            (a i * (if idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
              + a i * (if i ∈ idealDef_152 T.ideal T.mult T.boundary then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i : Fin T.boundary.length,
            a i * (if idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0))
          + ∑ i : Fin T.boundary.length,
            a i * (if i ∈ idealDef_152 T.ideal T.mult T.boundary then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J', a i)
          + ∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j := by rw [hA, hB]
  have h_step_hyp_1586 : idealIrredIdealDef_2 T.ideal C₀
      = ((∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    sum_mem_lem_1046 h_step_hyp_854 hT
      (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary hC₀) h_step_hyp_31200 U hU a h_step_hyp_18768
  have h_sum_hyp_262 : ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
        idealIdealDef_62 ((T.boundary.get i).comap π)
          (irred_prop_of_ideal_scheme_lem hC').genericPoint
      = ((∑ i : Fin T.boundary.length,
          a i * ((if idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ idealDef_152 T.ideal T.mult T.boundary then 1 else 0)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_step_hyp_40996 i, Nat.cast_mul]
  have key : (T.mult : ℕ∞) + idealIdealDef_62 I' (irred_prop_of_ideal_scheme_lem hC').genericPoint
      = ((∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + ((∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
    rw [← h3, h1, h_sum_hyp_262, log_height_abs_le_lem, Nat.cast_add]
  rw [schemes_curves_eq_of_ideal_scheme_lem_948 I' hC', h_step_hyp_1586,
    add_comm (idealIdealDef_62 I' (irred_prop_of_ideal_scheme_lem hC').genericPoint) ((T.mult : ℕ∞))]
  exact key

private theorem schemes_curves_prop_of_ideal_scheme_lem_272 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : SchemesCurvesNs742 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 (idealSchemeDef_110 T π q I'))
    (hr : IsIdealAbsIdealExistsPred12 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
      = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
    (core_arithmetic_eq_lem_15176 : wittSubspaceDef_336 I' T.mult
             (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
      = wittSubspaceDef_336 T.ideal T.mult T.boundary)
    {J' : Finset (Fin (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      T.boundary).length)}
    {C' : Set ↥X'}
    (h_step_hyp_40 : IsIdealPropPred14 I' T.mult
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
      (IsIdealAbsIdealExistsPred12 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)) J' C')
    (h_step_hyp_59434 : idealIrredIdealDef_2 I' C'
      = wittSubspaceDef_336 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)) :
    idealSchemeDef_76 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary ∉ J' := by
  classical
  intro hnew
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have h_mem_hyp_4326 : C' ∈ mvpoly_poly_ideal_eq_lem_2
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) J' := by
    have hc := h_step_hyp_40
    unfold IsIdealPropPred14 at hc
    tauto
  have hC'' : C' ∈ mvpoly_poly_ideal_eq_lem_2 (idealSchemeDef_110 T π q I').boundary J' := h_mem_hyp_4326
  have h_step_hyp_9666 : ∀ i : Fin (idealIdealSchemeDef_14 π
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary).length,
      ((irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
        ((idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => supp_iff_lem_52 h_step_hyp_854 hT' hC'' i
  have h_mem_hyp_2436 : (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
      (idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).support := by
    have hx := (h_step_hyp_9666 (idealSchemeDef_76 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)).2 hnew
    rwa [schemes_curves_eq_of_ideal_scheme_lem_110] at hx
  have h_mem_hyp_1044 : (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
      ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π).support := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_404]
    exact h_mem_hyp_2436
  have h_step_hyp_28844 : π (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support :=
    (AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).mp h_mem_hyp_1044
  have h_step_hyp_43418 : π (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
      (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := h_step_hyp_28844
  have hcos : π (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
      IsIdealAbsIdealIffPred2 T.ideal T.mult := supp_subset_lem_42 h_step_hyp_854 hT h h_step_hyp_43418
  obtain ⟨U, hU, a, h_step_hyp_18768⟩ := hT.prop_fld_2180 _ hcos
  have h_step_hyp_36282 : π (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
      idealAbsSchemeDef_6 T.ideal T.mult T.boundary := by
    rw [← supp_eq_lem_66 h_step_hyp_854 hT h]
    exact h_step_hyp_43418
  rw [schemes_curves_eq_of_ideal_scheme_lem_26] at h_step_hyp_36282
  obtain ⟨C₀, hC₀, h_step_hyp_31200⟩ := Set.mem_sUnion.1 h_step_hyp_36282
  have h_eq_hyp_4326 := schemes_curves_prop_of_ideal_scheme_lem_114 h_step_hyp_854 hT h π q hπ I' hI' hT'
    hnew h_mem_hyp_4326 U hU a h_step_hyp_18768 hC₀ h_step_hyp_31200
  have abs_sum_le_lem_246 : idealIrredIdealDef_2 T.ideal C₀ = wittSubspaceDef_336 T.ideal T.mult T.boundary :=
    ((schemes_curves_iff_of_ideal_scheme_lem_10 T.ideal T.mult T.boundary C₀).1 hC₀).2
  have hvU : idealIrredIdealDef_2 I' C' = wittSubspaceDef_336 T.ideal T.mult T.boundary := by rw [h_step_hyp_59434, core_arithmetic_eq_lem_15176]
  rw [hvU, abs_sum_le_lem_246] at h_eq_hyp_4326
  have h_step_hyp_58714 : wittSubspaceDef_336 T.ideal T.mult T.boundary < ⊤ := (schemes_curves_exists_lem_88 h_step_hyp_854 hT h).2.2.2
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt h_step_hyp_58714)
  rw [← hN] at h_eq_hyp_4326
  have h_step_hyp_46410 : N + T.mult
      = (∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J', a i) + N := by
    exact_mod_cast h_eq_hyp_4326
  have h_sum_mem_hyp_84 : (∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J', a i)
      = T.mult := by omega
  have h_lt_hyp_344 : 1 ≤ T.mult := hT.valid.one_le_mult
  have h_le_hyp_12128 :
      1 ≤ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card := by
    rcases Finset.eq_empty_or_nonempty
        (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J') with he | coeff_ne_zero_of_val_lem
    · exfalso
      rw [he, Finset.sum_empty] at h_sum_mem_hyp_84
      omega
    · exact Finset.card_pos.2 coeff_ne_zero_of_val_lem
  have log_height_le_lem_26 : ∀ j ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J',
      π (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    have hj' : idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary j ∈ J' :=
      (schemes_curves_iff_of_ideal_scheme_lem_6 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J' j).1 hj
    have hmem := (h_step_hyp_9666
      (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary j)).2 hj'
    rw [schemes_curves_eq_of_ideal_scheme_lem_516] at hmem
    obtain ⟨ε, h_step_hyp_44816, h_step_hyp_24738, h_le_hyp_9768⟩ :=
      schemes_curves_iff_of_scheme_lem_26 h_step_hyp_854 hT h π q hT'.valid.smooth hπ j
        (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint
    have h1 : (1 : ℕ∞) ≤ idealIdealDef_62 (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        (T.boundary.get j)) (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint :=
      (supp_iff_of_ideal_lem_12 _ _).2 hmem
    have h2 : (1 : ℕ∞) ≤ idealIdealDef_62 ((T.boundary.get j).comap π)
        (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint := by
      rw [h_le_hyp_9768]
      exact le_trans h1 le_self_add
    have h3 : (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
        ((T.boundary.get j).comap π).support :=
      (supp_iff_of_ideal_lem_12 _ _).1 h2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.supp_mem_of_ideal_lem_30 ..).mp h3
  have hsupp : π (irred_prop_of_ideal_scheme_lem h_mem_hyp_4326).genericPoint ∈
      (idealIdealDef_14 T.boundary
        (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J')).support :=
    supp_mem_of_ideal_lem_24 T.boundary
      (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J') _ log_height_le_lem_26
  obtain ⟨C₁, h_step_hyp_6108, h_step_hyp_24372⟩ := schemes_curves_mem_of_scheme_lem_16
    (↑(idealIdealDef_14 T.boundary
      (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J')).support :
        Set ↥T.scheme) _ hsupp
  have hC₁ : C₁ ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary
      (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J') :=
    (supp_iff_of_ideal_scheme_lem_4 _ _ _).2 h_step_hyp_24372
  have h_step_hyp_2926 : idealIrredIdealDef_2 T.ideal C₁
      = ((∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J',
          a i : ℕ) : ℕ∞) :=
    sum_mem_lem_1046 h_step_hyp_854 hT hC₁ h_step_hyp_6108 U hU a h_step_hyp_18768
  have h_step_hyp_36670 : IsIdealPropPred14 T.ideal T.mult T.boundary
      (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card
      (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J') C₁ := by
    unfold IsIdealPropPred14
    refine ⟨rfl, hC₁, ?_⟩
    rw [h_step_hyp_2926, h_sum_mem_hyp_84]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      IsIdealPropPred14 T.ideal T.mult T.boundary r J C :=
    ⟨_, h_le_hyp_12128, _, _, h_step_hyp_36670⟩
  have hle := (schemes_curves_exists_of_ideal_scheme_lem_16 T.ideal T.mult T.boundary hex).2.2 _ h_le_hyp_12128 _ _ h_step_hyp_36670
  have h_card_hyp_96 : J'.card = IsIdealAbsIdealExistsPred12 I' T.mult
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) := by
    have hc := h_step_hyp_40
    unfold IsIdealPropPred14 at hc
    exact hc.1
  have h_step_hyp_8424 : (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card + 1
      = J'.card :=
    card_eq_of_ideal_scheme_lem_8 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J' hnew
  rw [hr] at h_card_hyp_96
  omega

theorem schemes_curves_prop_of_ideal_scheme_lem_232 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : SchemesCurvesNs742 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 (idealSchemeDef_110 T π q I'))
    (_h' : IsIdealAbsIdealExistsPred12 I' T.mult
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) ≠ 0)
    (hr : IsIdealAbsIdealExistsPred12 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
      = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
    (core_arithmetic_eq_lem_15176 : wittSubspaceDef_336 I' T.mult
             (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
      = wittSubspaceDef_336 T.ideal T.mult T.boundary) :
    (idealSchemeDef_112 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)).ncard
      < (idealSchemeDef_112 T.ideal T.mult T.boundary).ncard := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have h_eq_hyp_448 : (idealSchemeDef_112 T.ideal T.mult T.boundary).Finite :=
    schemes_curves_finite_lem_44 h_step_hyp_854 hT
  have h_step_hyp_7160 := (schemes_curves_lt_lem_100 h_step_hyp_854 hT h).1
  unfold IsCoprimeLePred18 at h_step_hyp_7160
  obtain ⟨C₀, h_step_hyp_57944, h_step_hyp_26588⟩ := h_step_hyp_7160
  have h_mem_hyp_564 : C₀ ∈ idealSchemeDef_96 T.ideal T.mult T.boundary :=
    (schemes_curves_iff_of_ideal_scheme_lem_10 T.ideal T.mult T.boundary C₀).2 ⟨h_step_hyp_57944, h_step_hyp_26588⟩
  have hp₀ : (idealDef_152 T.ideal T.mult T.boundary, C₀)
      ∈ idealSchemeDef_112 T.ideal T.mult T.boundary :=
    (schemes_curves_iff_of_ideal_scheme_lem_4 T.ideal T.mult T.boundary _).2 ⟨h_step_hyp_57944, h_step_hyp_26588⟩
  have hπ' : SchemesCurvesNs742 π (idealIdealSchemeDef_28 T.boundary (idealDef_152 T.ideal T.mult T.boundary)
      (idealSchemeDef_96 T.ideal T.mult T.boundary)
      (schemes_curves_prop_lem_418 h_step_hyp_854 hT)) := by
    rw [← schemes_curves_eq_lem_2232 h_step_hyp_854 hT h]
    exact hπ
  have htc := h_step_hyp_854.val_fld_3338 T hT.valid
    (idealDef_152 T.ideal T.mult T.boundary)
    (idealSchemeDef_96 T.ideal T.mult T.boundary)
    (schemes_curves_subset_of_ideal_scheme_lem T.ideal T.mult T.boundary)
    (schemes_curves_prop_lem_418 h_step_hyp_854 hT) X' π hπ'
  rw [← schemes_curves_eq_lem_2232 h_step_hyp_854 hT h] at htc
  have h_eq_hyp_322 : ∀ p ∈ idealSchemeDef_112 I' T.mult
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary),
      ((idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)) ∈ idealSchemeDef_112 T.ideal T.mult T.boundary) ∧
        closure (⇑π '' p.2) ∉ idealSchemeDef_96 T.ideal T.mult T.boundary ∧
        idealSchemeDef_76 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary ∉ p.1 ∧
        p.2 = closure ((⇑π ⁻¹' closure (⇑π '' p.2)) \
          (↑(idealIdealSchemeDef_24 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).support :
            Set ↥X')) := by
    intro p hp
    obtain ⟨h_step_hyp_40, h_step_hyp_59434⟩ := (schemes_curves_iff_of_ideal_scheme_lem_4 I' T.mult
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) p).1 hp
    have hnew := schemes_curves_prop_of_ideal_scheme_lem_272 h_step_hyp_854 hT h π q hπ I' hI' hT' hr core_arithmetic_eq_lem_15176
      h_step_hyp_40 h_step_hyp_59434
    have h_mem_hyp_4326 : p.2 ∈ mvpoly_poly_ideal_eq_lem_2
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) p.1 := by
      have hc := h_step_hyp_40
      unfold IsIdealPropPred14 at hc
      tauto
    have h_mem_hyp_454 : p.2 ∈ mvpoly_poly_ideal_eq_lem_2
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
        ((idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1).image
          (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)) := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_644 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1
        hnew]
      exact h_mem_hyp_4326
    have hgen : IsGenericPoint (irred_prop_of_ideal_scheme_lem h_mem_hyp_454).genericPoint p.2 :=
      schemes_curves_prop_of_ideal_scheme_lem_190 h_mem_hyp_454
    obtain ⟨hoff, C, hC, h_step_hyp_18798, h_step_hyp_44848, hlast⟩ :=
      htc (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1) p.2 h_mem_hyp_454 _ hgen
    have h_step_hyp_45642 : IsIrreducible C := irred_prop_of_ideal_scheme_lem hC
    have h_subset_hyp_198 : IsClosed C := closed_prop_of_ideal_scheme_lem_2 hC
    have h_step_hyp_52904 : IsGenericPoint h_step_hyp_45642.genericPoint C :=
      schemes_curves_prop_of_ideal_scheme_lem_190 hC
    have h_step_hyp_60362 : π (irred_prop_of_ideal_scheme_lem h_mem_hyp_454).genericPoint = h_step_hyp_45642.genericPoint :=
      hlast _ h_step_hyp_52904
    have h_step_hyp_53490 : closure (⇑π '' p.2) = C := by
      rw [schemes_curves_eq_of_cont_lem_4 (f := ⇑π) π.continuous hgen, h_step_hyp_60362, h_step_hyp_52904]
    have h_irred_hyp_70 : IsIrreducible (⇑π '' p.2) :=
      (irred_prop_of_ideal_scheme_lem h_mem_hyp_454).image _ π.continuous.continuousOn
    have h_closed_hyp_28 : closure (⇑π '' p.2) = closure C := by
      rw [h_step_hyp_53490, h_subset_hyp_198.closure_eq]
    have h_step_hyp_1998 : idealIrredIdealDef_2 I' p.2 = idealIrredIdealDef_2 T.ideal C := by
      have h1 := schemes_curves_prop_of_ideal_scheme_lem_122 h_step_hyp_854 hT h π hπ I' hI' h_mem_hyp_454 hoff
      rw [h1]
      exact schemes_curves_eq_of_ideal_irred_lem_6 T.ideal h_irred_hyp_70 h_step_hyp_45642 h_closed_hyp_28
    have h_step_hyp_31030 : idealIrredIdealDef_2 T.ideal C = wittSubspaceDef_336 T.ideal T.mult T.boundary := by
      rw [← h_step_hyp_1998, h_step_hyp_59434, core_arithmetic_eq_lem_15176]
    refine ⟨?_, ?_, hnew, ?_⟩
    · refine (schemes_curves_iff_of_ideal_scheme_lem_4 T.ideal T.mult T.boundary _).2 ⟨?_, ?_⟩
      · unfold IsIdealPropPred14
        refine ⟨?_, ?_, ?_⟩
        · rw [card_eq_of_ideal_scheme_lem_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
            T.boundary p.1 hnew]
          have hc := h_step_hyp_40
          unfold IsIdealPropPred14 at hc
          rw [hc.1]
          exact hr
        · rw [h_step_hyp_53490]
          exact hC
        · rw [h_step_hyp_53490, h_step_hyp_31030]
          exact (schemes_curves_exists_lem_88 h_step_hyp_854 hT h).2.2.1
      · rw [h_step_hyp_53490, h_step_hyp_31030]
    · rw [h_step_hyp_53490]
      exact h_step_hyp_18798
    · rw [h_step_hyp_53490]
      exact h_step_hyp_44848
  have hinj : Set.InjOn
      (fun p : Finset (Fin (idealIdealSchemeDef_14 π
          (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)))
      (idealSchemeDef_112 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)) := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hnew1, h_exists_hyp_90⟩ := h_eq_hyp_322 p hp
    obtain ⟨-, -, hnew2, h_dvd_hyp_144⟩ := h_eq_hyp_322 p' hp'
    have matrix_eq_zero_lem_168 : idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1
        = idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p'.1 :=
      congrArg Prod.fst heq
    have hC : closure (⇑π '' p.2) = closure (⇑π '' p'.2) := congrArg Prod.snd heq
    have hfst : p.1 = p'.1 := by
      rw [← schemes_curves_eq_of_ideal_scheme_lem_644 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1
          hnew1,
        ← schemes_curves_eq_of_ideal_scheme_lem_644 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p'.1
          hnew2,
        matrix_eq_zero_lem_168]
    have hsnd : p.2 = p'.2 := by
      rw [h_exists_hyp_90, hC]
      exact h_dvd_hyp_144.symm
    exact Prod.ext hfst hsnd
  have h_step_hyp_6472 : (fun p : Finset (Fin (idealIdealSchemeDef_14 π
        (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (idealSchemeDef_112 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))
      ⊆ idealSchemeDef_112 T.ideal T.mult T.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h_eq_hyp_322 p hp).1
  have h_step_hyp_63334 : (idealDef_152 T.ideal T.mult T.boundary, C₀) ∉
      (fun p : Finset (Fin (idealIdealSchemeDef_14 π
          (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2))) ''
      (idealSchemeDef_112 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)) := by
    rintro ⟨p, hp, heq⟩
    have hsnd : closure (⇑π '' p.2) = C₀ := congrArg Prod.snd heq
    refine (h_eq_hyp_322 p hp).2.1 ?_
    rw [hsnd]
    exact h_mem_hyp_564
  have hss : (fun p : Finset (Fin (idealIdealSchemeDef_14 π
        (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (idealSchemeDef_112 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))
      ⊂ idealSchemeDef_112 T.ideal T.mult T.boundary := by
    refine Set.ssubset_iff_subset_ne.2 ⟨h_step_hyp_6472, ?_⟩
    intro h_zmod_eq_hyp_14
    apply h_step_hyp_63334
    rw [h_zmod_eq_hyp_14]
    exact hp₀
  have hlt := Set.ncard_lt_ncard hss h_eq_hyp_448
  rwa [Set.InjOn.ncard_image hinj] at hlt

end SchemesCurvesNs936

end
