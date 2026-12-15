import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedIdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme110
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.CoreArithmetic.SchemesCurvesNs936CoreArithmeticLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart79
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

noncomputable abbrev schemesCurvesDef_284 (T : SchemesCurvesNs932.{u}) : SchemesCurvesNs932.{u} :=
  @SchemesCurvesNs932.mk T.base T.instField
    (SchemesCurvesNs690 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) ≫ T.schemesCurvesDef_52)
    (mvpolyPolyDef_18 (T.ideal.comap (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)))
      ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap
        (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) T.mult)
    T.mult
    (idealIdealSchemeDef_14 (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)

private theorem ideal_prod_eq_of_scheme_lem {Y : Scheme.{u}} :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      List.foldr (· * ·) (⊤ : Y.IdealSheafData) (List.ofFn F) = ∏ i, F i := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [List.ofFn_zero, List.foldr_nil, Finset.univ_eq_empty, Finset.prod_empty]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

private theorem ideal_prod_eq_of_scheme_lem_2 {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∀ {n : ℕ} (F : Fin n → Y.IdealSheafData),
      (∏ i, F i).comap f = ∏ i, (F i).comap f := by
  intro n
  induction n with
  | zero =>
      intro F
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.comap_top]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ n ih =>
      intro F
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ih, Fin.prod_univ_succ]

private theorem prod_lt_of_ideal_scheme_lem {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (W : X'.Opens)
    (a : Fin L.length → ℕ) (d : ℕ) :
    (∏ i : Fin (idealIdealSchemeDef_14 π Z L).length,
        (((idealIdealSchemeDef_14 π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      = (∏ i : Fin L.length, ((idealIdealSchemeDef_4 π Z (L.get i)).comap W.ι) ^ a i)
          * ((idealIdealSchemeDef_24 π Z).comap W.ι) ^ d := by
  classical
  have hlen : (idealIdealSchemeDef_14 π Z L).length = L.length + 1 := schemes_curves_eq_of_ideal_scheme_lem_20 π Z L
  have hg1 : ∀ j : Fin L.length,
      (idealIdealSchemeDef_14 π Z L).get (Fin.cast hlen.symm (Fin.castSucc j))
        = idealIdealSchemeDef_4 π Z (L.get j) := by
    intro j
    simp [idealIdealSchemeDef_14, List.get_eq_getElem, j.isLt]
  have hg2 : (idealIdealSchemeDef_14 π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = idealIdealSchemeDef_24 π Z := by
    simp [idealIdealSchemeDef_14, List.get_eq_getElem]
  rw [Fintype.prod_equiv (finCongr hlen)
      (fun i : Fin (idealIdealSchemeDef_14 π Z L).length =>
        (((idealIdealSchemeDef_14 π Z L).get i).comap W.ι) ^
          (if hi : (i : ℕ) < L.length then a ⟨i, hi⟩ else d))
      (fun j : Fin (L.length + 1) =>
        (((idealIdealSchemeDef_14 π Z L).get (Fin.cast hlen.symm j)).comap W.ι) ^
          (if hj : (j : ℕ) < L.length then a ⟨j, hj⟩ else d))
      (fun i => by simp)]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl ?_
    intro j _
    rw [hg1 j]
    exact congrArg (fun t : ℕ => ((idealIdealSchemeDef_4 π Z (L.get j)).comap W.ι) ^ t) (dif_pos j.isLt)
  · rw [hg2, dif_neg (by simp : ¬ ((Fin.last L.length : Fin (L.length + 1)) : ℕ) < L.length)]

private theorem schemes_curves_prop_of_ideal_supp_lem_44 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (val_fld_2040 : SchemesCurvesNs742 π Z)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.schemesCurvesDef_52))
    (h_step_hyp_59650 : SchemesCurvesBaseNs2 T.schemesCurvesDef_52 Z T.boundary)
    (h_step_hyp_27604 : (↑Z.support : Set ↥T.scheme) ⊆ IsIdealAbsIdealIffPred2 T.ideal T.mult)
    (h_supp_scheme_eq_hyp : (↑Z.support : Set ↥T.scheme) = ⋃₀ idealSchemeDef_96 T.ideal T.mult T.boundary)
    (J : X'.IdealSheafData)
    (matrix_eq_zero_lem_168 : (Z.comap π) ^ T.mult * J = T.ideal.comap π)
    (x' : ↥X') (hx' : x' ∈ IsIdealAbsIdealIffPred2 J T.mult) :
    SchemesCurvesNs122.SchemesCurvesNs462 (idealIdealSchemeDef_14 π Z T.boundary) J x' := by
  classical
  have h_step_hyp_29066 : ∀ y : ↥T.scheme, y ∈ (Z.support.compl : T.scheme.Opens) ↔ y ∉ Z.support :=
    fun y => Iff.rfl
  have deriv_card_coeff_prop_lem : π x' ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · exact h_step_hyp_27604 (by exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 hxe)
    · have h1 : (T.mult : ℕ∞) ≤ idealIdealDef_62 J x' := (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 hx'
      have h2 : idealIdealDef_62 J x' ≤ idealIdealDef_62 (T.ideal.comap π) x' := by
        have hmul := schemes_curves_le_of_ideal_lem_152 ((Z.comap π) ^ T.mult) J x'
        rw [matrix_eq_zero_lem_168] at hmul
        exact le_trans le_add_self hmul
      have h3 : idealIdealDef_62 (T.ideal.comap π) x' = idealIdealDef_62 T.ideal (π x') := by
        refine h_step_hyp_854.prop_fld_1662 T hT.valid _ π Z val_fld_2040 x' ?_ T.ideal
        rw [schemes_curves_eq_of_ideal_scheme_lem_404]
        exact hxe
      exact (schemes_curves_iff_of_ideal_lem_38 _ _ _).2 (by rw [← h3]; exact le_trans h1 h2)
  obtain ⟨U, h_mem_hyp_1992, a, h_step_hyp_18768⟩ := hT.prop_fld_2180 (π x') deriv_card_coeff_prop_lem
  have hbt : ∀ i : Fin T.boundary.length, ∃ (V : X'.Opens) (ε : ℕ),
      x' ∈ V ∧ (ε = 0 ∨ ε = 1) ∧
        (ε = 1 ↔ ∃ O : T.scheme.Opens, π x' ∈ O ∧
          (↑Z.support : Set ↥T.scheme) ∩ (↑O : Set ↥T.scheme) ⊆
            (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
        ((T.boundary.get i).comap π).comap V.ι =
          (idealIdealSchemeDef_4 π Z (T.boundary.get i)).comap V.ι *
            (idealIdealSchemeDef_24 π Z).comap V.ι ^ ε := by
    intro i
    exact h_step_hyp_854.val_fld_3872 T hT.valid Z polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_59650
      _ π val_fld_2040 (T.boundary.get i) (List.getElem_mem i.isLt) x'
  choose matrixLinearDef_644 coreArithmeticDef_570 hxV h_step_hyp_9706 h_step_hyp_508 h_step_hyp_48438 using hbt
  set e := ∑ i : Fin T.boundary.length, coreArithmeticDef_570 i * a i with h_step_hyp_48986
  have h_step_hyp_3144 : T.mult ≤ e := by
    by_cases hxe : x' ∈ (Z.comap π).support
    · have h_eq_hyp_194 : π x' ∈ Z.support := Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 hxe
      obtain ⟨C, hC, hzC⟩ : ∃ C ∈ idealSchemeDef_96 T.ideal T.mult T.boundary, π x' ∈ C := by
        have hmem : π x' ∈ ⋃₀ idealSchemeDef_96 T.ideal T.mult T.boundary := by
          rw [← h_supp_scheme_eq_hyp]; exact h_eq_hyp_194
        exact hmem
      have h_compact_hyp_6 : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary (idealDef_152 T.ideal T.mult T.boundary) :=
        schemes_curves_subset_of_ideal_scheme_lem _ _ _ hC
      have h_step_hyp_30152 : idealIrredIdealDef_2 T.ideal C
          = ((∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
        sum_mem_lem_1046 h_step_hyp_854 hT h_compact_hyp_6 hzC U h_mem_hyp_1992 a h_step_hyp_18768
      have h_step_hyp_22746 : idealIrredIdealDef_2 T.ideal C = wittSubspaceDef_336 T.ideal T.mult T.boundary :=
        ((schemes_curves_iff_of_ideal_scheme_lem_10 T.ideal T.mult T.boundary C).1 hC).2
      have hmax : (T.mult : ℕ∞) ≤ wittSubspaceDef_336 T.ideal T.mult T.boundary := by
        have coeff_ne_zero_of_val_lem : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0 := by
          intro h0
          have hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = (∅ : Set ↥T.scheme) :=
            schemes_curves_eq_lem_386 h_step_hyp_854 hT h0
          have : π x' ∈ (∅ : Set ↥T.scheme) := by rw [← hemp]; exact deriv_card_coeff_prop_lem
          exact this.elim
        exact (schemes_curves_exists_lem_88 h_step_hyp_854 hT coeff_ne_zero_of_val_lem).2.2.1
      have hsum : T.mult ≤ ∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
          rw [← h_step_hyp_30152, h_step_hyp_22746]; exact hmax
        exact_mod_cast hcast
      have h_mem_hyp_674 : ∀ j ∈ idealDef_152 T.ideal T.mult T.boundary, coreArithmeticDef_570 j = 1 := by
        intro j hj
        refine (h_step_hyp_508 j).2 ⟨⊤, trivial, ?_⟩
        intro y hy
        have hy1 : y ∈ (↑Z.support : Set ↥T.scheme) := hy.1
        rw [h_supp_scheme_eq_hyp] at hy1
        obtain ⟨C', hC', h_mem_hyp_3912⟩ := hy1
        exact (supp_iff_lem_46 h_step_hyp_854 hT
          (schemes_curves_subset_of_ideal_scheme_lem _ _ _ hC') j).2 hj h_mem_hyp_3912
      calc T.mult ≤ ∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j := hsum
        _ = ∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, coreArithmeticDef_570 j * a j := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [h_mem_hyp_674 j hj, one_mul]
        _ ≤ e := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have h_eq_hyp_194 : π x' ∉ Z.support := fun hc => hxe (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.2 hc)
      have h_mem_hyp_674 : ∀ i : Fin T.boundary.length, coreArithmeticDef_570 i = 1 := by
        intro i
        refine (h_step_hyp_508 i).2 ⟨Z.support.compl, (h_step_hyp_29066 (π x')).2 h_eq_hyp_194, ?_⟩
        intro y hy
        have hy2 : y ∉ Z.support := (h_step_hyp_29066 y).1 hy.2
        exact absurd hy.1 hy2
      have h_step_hyp_48910 : idealIdealDef_62 T.ideal (π x')
          = ((∑ j ∈ idealSchemeDef_70 T.boundary (π x'), a j : ℕ) : ℕ∞) :=
        sum_mem_lem_1750 h_step_hyp_854 hT (π x') U h_mem_hyp_1992 a h_step_hyp_18768
      have h1 : (T.mult : ℕ∞) ≤ idealIdealDef_62 T.ideal (π x') := (schemes_curves_iff_of_ideal_lem_38 _ _ _).1 deriv_card_coeff_prop_lem
      have hsum : T.mult ≤ ∑ j ∈ idealSchemeDef_70 T.boundary (π x'), a j := by
        have hcast : (T.mult : ℕ∞)
            ≤ ((∑ j ∈ idealSchemeDef_70 T.boundary (π x'), a j : ℕ) : ℕ∞) := by
          rw [← h_step_hyp_48910]; exact h1
        exact_mod_cast hcast
      calc T.mult ≤ ∑ j ∈ idealSchemeDef_70 T.boundary (π x'), a j := hsum
        _ ≤ ∑ j : Fin T.boundary.length, a j :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = e := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [h_mem_hyp_674 j, one_mul]
  set W : X'.Opens :=
    ⟨(⋂ i : Fin T.boundary.length, ((matrixLinearDef_644 i : X'.Opens) : Set ↥X'))
        ∩ ((π ⁻¹ᵁ U : X'.Opens) : Set ↥X'),
      (isOpen_iInter_of_finite fun i => (matrixLinearDef_644 i).isOpen).inter (π ⁻¹ᵁ U).isOpen⟩ with h_eq_hyp_5796
  have hxW : x' ∈ W := ⟨Set.mem_iInter.2 (fun i => hxV i), h_mem_hyp_1992⟩
  have hWU : W ≤ π ⁻¹ᵁ U := fun y hy => hy.2
  have matrix_linear_eq_lem_7622 : ∀ i : Fin T.boundary.length,
      ((T.boundary.get i).comap π).comap W.ι =
        (idealIdealSchemeDef_4 π Z (T.boundary.get i)).comap W.ι
          * ((Z.comap π).comap W.ι) ^ coreArithmeticDef_570 i := by
    intro i
    have hle : W ≤ matrixLinearDef_644 i := fun y hy => Set.mem_iInter.1 hy.1 i
    have h_integral_hyp_50 := congrArg (fun A => A.comap (X'.homOfLE hle)) (h_step_hyp_48438 i)
    simpa [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36,
      ← schemes_curves_eq_of_ideal_scheme_lem_158, schemes_curves_eq_of_ideal_scheme_lem_404] using h_integral_hyp_50
  have hcomp : ((X'.homOfLE hWU) ≫ (π ∣_ U)) ≫ U.ι = W.ι ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hg : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) = (A.comap π).comap W.ι := by
    intro A
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomp]
  rw [ideal_prod_eq_of_scheme_lem] at h_step_hyp_18768
  have h_eq_hyp_4712 : (T.ideal.comap π).comap W.ι =
      ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
    calc (T.ideal.comap π).comap W.ι
        = (T.ideal.comap U.ι).comap ((X'.homOfLE hWU) ≫ (π ∣_ U)) := (hg _).symm
      _ = (∏ i : Fin T.boundary.length, ((T.boundary.get i).comap U.ι) ^ a i).comap
            ((X'.homOfLE hWU) ≫ (π ∣_ U)) := by rw [h_step_hyp_18768]
      _ = ∏ i : Fin T.boundary.length,
            (((T.boundary.get i).comap U.ι) ^ a i).comap
              ((X'.homOfLE hWU) ≫ (π ∣_ U)) := ideal_prod_eq_of_scheme_lem_2 _ _
      _ = ∏ i : Fin T.boundary.length, (((T.boundary.get i).comap π).comap W.ι) ^ a i := by
            refine Finset.prod_congr rfl ?_
            intro i _
            rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, hg]
  have mvpoly_poly_tot_deg_le_lem_206 : (T.ideal.comap π).comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((idealIdealSchemeDef_4 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [h_eq_hyp_4712]
    have h_abs_hyp_36 : ∀ i : Fin T.boundary.length,
        (((T.boundary.get i).comap π).comap W.ι) ^ a i
          = ((idealIdealSchemeDef_4 π Z (T.boundary.get i)).comap W.ι) ^ a i
              * (((Z.comap π).comap W.ι) ^ (coreArithmeticDef_570 i * a i)) := by
      intro i
      rw [matrix_linear_eq_lem_7622 i, mul_pow, ← pow_mul]
    rw [Finset.prod_congr rfl (fun i _ => h_abs_hyp_36 i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have h_step_hyp_53988 : SchemesCurvesNs714 ((Z.comap π).comap W.ι) := by
    have h0 : SchemesCurvesNs714 (Z.comap π) := by
      have hc := schemes_curves_prop_of_ideal_scheme_lem_522 val_fld_2040
      rwa [schemes_curves_eq_of_ideal_scheme_lem_404] at hc
    exact h0.schemes_curves_prop_of_ideal_scheme_lem_424 W.ι
  have h_step_hyp_5306 : ((Z.comap π).comap W.ι) ^ T.mult * J.comap W.ι
      = (T.ideal.comap π).comap W.ι := by
    rw [← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, matrix_eq_zero_lem_168]
  have hrw : ((Z.comap π).comap W.ι) ^ T.mult *
      ((∏ i : Fin T.boundary.length,
          ((idealIdealSchemeDef_4 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult))
      = (∏ i : Fin T.boundary.length,
          ((idealIdealSchemeDef_4 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ e := by
    rw [← mul_assoc, mul_comm (((Z.comap π).comap W.ι) ^ T.mult), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' h_step_hyp_3144]
  have h_card_le_hyp_212 : J.comap W.ι =
      (∏ i : Fin T.boundary.length,
          ((idealIdealSchemeDef_4 π Z (T.boundary.get i)).comap W.ι) ^ a i)
        * ((Z.comap π).comap W.ι) ^ (e - T.mult) := by
    refine schemes_curves_eq_of_ideal_scheme_lem_1070 h_step_hyp_53988 T.mult ?_
    rw [h_step_hyp_5306, hrw, mvpoly_poly_tot_deg_le_lem_206]
  refine ⟨W, hxW, fun i => if hi : (i : ℕ) < T.boundary.length then a ⟨i, hi⟩ else e - T.mult, ?_⟩
  rw [ideal_prod_eq_of_scheme_lem,
    prod_lt_of_ideal_scheme_lem π Z T.boundary W a (e - T.mult), schemes_curves_eq_of_ideal_scheme_lem_404]
  exact h_card_le_hyp_212

theorem schemes_curves_prop_lem_1328 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    SchemesCurvesNs122.SchemesCurvesNs50 (schemesCurvesDef_284 T) := by
  refine ⟨?_, ?_⟩
  · have key := h_step_hyp_854.prop_fld_2056 T hT.valid
      (SchemesCurvesDataNs.idealSuppDef T.schemesCurvesDef_52 T.ideal T.mult T.boundary
        (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        (schemes_curves_prop_lem_82 h_step_hyp_854 hT h) (schemes_curves_prop_lem_888 h_step_hyp_854 hT h)
        (supp_subset_lem_42 h_step_hyp_854 hT h)
        (ideal_eq_lem_220 h_step_hyp_854 hT h)).schemesCurvesDef_138 1
      (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]; exact Nat.le_refl 1)
    exact key
  · intro x' hx'
    refine schemes_curves_prop_of_ideal_supp_lem_44 h_step_hyp_854 hT
      (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 _)
      (schemes_curves_prop_lem_82 h_step_hyp_854 hT h)
      (schemes_curves_prop_lem_888 h_step_hyp_854 hT h)
      (supp_subset_lem_42 h_step_hyp_854 hT h)
      (by
        rw [supp_eq_lem_66 h_step_hyp_854 hT h, schemes_curves_eq_of_ideal_scheme_lem_26])
      (mvpolyPolyDef_18 (T.ideal.comap (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)))
        ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap
          (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) T.mult)
      (schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ (ideal_eq_lem_220 h_step_hyp_854 hT h))
      x' hx'

private theorem schemes_curves_le_lem_432 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (d : SchemesCurvesDataNs T.schemesCurvesDef_52 T.ideal T.mult T.boundary)
    (hlen : 1 ≤ d.length) :
    schemeSchemeDef_8 (d.obj 1) ≤ T.dim := by
  have key := h_step_hyp_854.prop_fld_70 T hT.valid d.schemesCurvesDef_138 1
    (by rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2562]; exact hlen)
  rwa [SchemesCurvesDataNs.schemes_curves_eq_lem_3960] at key

theorem schemes_curves_le_lem_152 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    schemeSchemeDef_8 (schemesCurvesDef_284 T).scheme ≤ T.dim :=
  schemes_curves_le_lem_432 h_step_hyp_854 hT
    (SchemesCurvesDataNs.idealSuppDef T.schemesCurvesDef_52 T.ideal T.mult T.boundary
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      (schemes_curves_prop_lem_82 h_step_hyp_854 hT h) (schemes_curves_prop_lem_888 h_step_hyp_854 hT h)
      (supp_subset_lem_42 h_step_hyp_854 hT h)
      (ideal_eq_lem_220 h_step_hyp_854 hT h))
    (Nat.le_refl 1)

private theorem schemes_curves_eq_of_ideal_supp_lem_28 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (Z : T.scheme.IdealSheafData) (hπ : SchemesCurvesNs742 π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π) (x' : ↥X')
    (hx' : x' ∉ (Z.comap π).support) :
    idealIdealDef_62 I' x' = idealIdealDef_62 T.ideal (π x') := by
  have h1 : IsIdealPrimeAbsExistsPred4 (Z.comap π) x' = 1 := by
    rw [Ideal.one_eq_top]
    by_contra hc
    exact hx' ((supp_iff_of_ideal_lem_14 _ _).2 hc)
  have h2 : IsIdealPrimeAbsExistsPred4 (T.ideal.comap π) x' = IsIdealPrimeAbsExistsPred4 I' x' := by
    rw [← hI', schemes_curves_eq_of_ideal_lem_438, schemes_curves_eq_of_ideal_lem_284, h1, one_pow, one_mul]
  have h3 : idealIdealDef_62 I' x' = idealIdealDef_62 (T.ideal.comap π) x' :=
    schemes_curves_eq_of_ideal_lem_354 h2.symm
  rw [h3]
  exact h_step_hyp_854.prop_fld_1662 T hT.valid _ π Z hπ x'
    (by rw [schemes_curves_eq_of_ideal_scheme_lem_404]; exact hx') T.ideal

private theorem schemes_curves_eq_of_ideal_scheme_lem_700 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (idealIdealSchemeDef_14 π Z L).get (idealSchemeDef_20 π Z L j) = idealIdealSchemeDef_4 π Z (L.get j) := by
  simp [idealIdealSchemeDef_14, List.get_eq_getElem, schemes_curves_eq_of_ideal_scheme_lem_364, j.isLt]

private theorem schemes_curves_eq_of_ideal_scheme_lem_1090 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (idealIdealSchemeDef_14 π Z L).get (idealSchemeDef_76 π Z L) = Z.comap π := by
  have hlen : (idealIdealSchemeDef_14 π Z L).length = L.length + 1 :=
    schemes_curves_eq_of_ideal_scheme_lem_20 π Z L
  have hg2 : (idealIdealSchemeDef_14 π Z L).get (Fin.cast hlen.symm (Fin.last L.length))
      = idealIdealSchemeDef_24 π Z := by
    simp [idealIdealSchemeDef_14, List.get_eq_getElem]
  have hfin : idealSchemeDef_76 π Z L = Fin.cast hlen.symm (Fin.last L.length) := by
    apply Fin.val_injective
    simp [schemes_curves_eq_of_ideal_scheme_lem_594]
  rw [hfin, hg2, schemes_curves_eq_of_ideal_scheme_lem_404]

private theorem inj_prop_of_ideal_scheme_lem_2 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (idealSchemeDef_20 π Z L) := by
  intro i j hij
  apply Fin.val_injective
  have h := congrArg (fun z : Fin (idealIdealSchemeDef_14 π Z L).length => (z : ℕ)) hij
  simpa [schemes_curves_eq_of_ideal_scheme_lem_364] using h

private theorem schemes_curves_prop_of_ideal_scheme_lem_148 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : StrictMono (idealSchemeDef_20 π Z L) := by
  intro i j hij
  rw [Fin.lt_def, schemes_curves_eq_of_ideal_scheme_lem_364, schemes_curves_eq_of_ideal_scheme_lem_364]
  exact hij

private theorem schemes_curves_eq_of_ideal_scheme_lem_912 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (S : Finset (Fin L.length)) :
    SchemesCurvesNs122.IsSchemesCurvesLePred36 (Finset.image (idealSchemeDef_20 π Z L) S)
      = SchemesCurvesNs122.IsSchemesCurvesLePred36 S := by
  rw [SchemesCurvesNs122.core_arithmetic_le_lem_3006 (idealSchemeDef_20 π Z L)
    (schemes_curves_prop_of_ideal_scheme_lem_148 π Z L) S]
  simp only [schemes_curves_eq_of_ideal_scheme_lem_364]
  rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_644 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (idealIdealSchemeDef_14 π Z L).length)) :
    Finset.image (idealSchemeDef_20 π Z L) (idealSchemeDef_16 π Z L J') = J'.erase (idealSchemeDef_76 π Z L) := by
  classical
  have hlen : (idealIdealSchemeDef_14 π Z L).length = L.length + 1 :=
    schemes_curves_eq_of_ideal_scheme_lem_20 π Z L
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    refine Finset.mem_erase.2 ⟨?_, (schemes_curves_iff_of_ideal_scheme_lem_6 π Z L J' j).1 hj⟩
    intro hc
    have h1 : ((idealSchemeDef_20 π Z L j : Fin (idealIdealSchemeDef_14 π Z L).length) : ℕ) = L.length := by
      rw [hc, schemes_curves_eq_of_ideal_scheme_lem_594]
    rw [schemes_curves_eq_of_ideal_scheme_lem_364] at h1
    exact absurd h1 (Nat.ne_of_lt j.isLt)
  · intro hi
    obtain ⟨coeff_ne_zero_of_val_lem, hmem⟩ := Finset.mem_erase.1 hi
    have h1 : (i : ℕ) < (idealIdealSchemeDef_14 π Z L).length := i.isLt
    have h2 : (i : ℕ) ≠ L.length := by
      intro hc
      exact coeff_ne_zero_of_val_lem (Fin.val_injective (by rw [hc, schemes_curves_eq_of_ideal_scheme_lem_594]))
    have hlt : (i : ℕ) < L.length := by omega
    have coreArithmeticDef_2274 : idealSchemeDef_20 π Z L ⟨(i : ℕ), hlt⟩ = i := Fin.val_injective (by rw [schemes_curves_eq_of_ideal_scheme_lem_364])
    refine Finset.mem_image.2 ⟨⟨(i : ℕ), hlt⟩, ?_, coreArithmeticDef_2274⟩
    exact (schemes_curves_iff_of_ideal_scheme_lem_6 π Z L J' ⟨(i : ℕ), hlt⟩).2 (by rw [coreArithmeticDef_2274]; exact hmem)

private theorem schemes_curves_prop_of_card_supp_lem (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) {x : ↥T.scheme} {U : T.scheme.Opens}
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_step_hyp_18768 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (S : Finset (Fin T.boundary.length)) (hS : ∀ j ∈ S, x ∈ (T.boundary.get j).support)
    (hcard : S.card < IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary) :
    ∑ j ∈ S, a j < T.mult := by
  classical
  by_contra hc
  push Not at hc
  have h_mem_hyp_1918 : x ∈ (↑(idealIdealDef_14 T.boundary S).support : Set ↥T.scheme) :=
    supp_mem_of_ideal_lem_24 T.boundary S x hS
  obtain ⟨C, hxC, hC⟩ := schemes_curves_mem_of_ideal_supp_lem T.boundary S x h_mem_hyp_1918
  have h_step_hyp_30152 : idealIrredIdealDef_2 T.ideal C = ((∑ j ∈ S, a j : ℕ) : ℕ∞) :=
    sum_mem_lem_1046 h_step_hyp_854 hT hC hxC U hxU a h_step_hyp_18768
  have h_step_hyp_40 : IsIdealPropPred14 T.ideal T.mult T.boundary S.card S C :=
    ⟨rfl, hC, by rw [h_step_hyp_30152]; exact_mod_cast hc⟩
  have matrix_linear_le_lem_796 : 1 ≤ S.card := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hp
    · exfalso
      have hS0 : S = ∅ := Finset.card_eq_zero.1 h0
      rw [hS0, Finset.sum_empty] at hc
      have hm1 : 1 ≤ T.mult := hT.valid.one_le_mult
      omega
    · exact hp
  have hle := (schemes_curves_exists_of_ideal_scheme_lem_16 T.ideal T.mult T.boundary ⟨S.card, matrix_linear_le_lem_796, S, C, h_step_hyp_40⟩).2.2
    S.card matrix_linear_le_lem_796 S C h_step_hyp_40
  omega

private theorem schemes_curves_prop_of_ideal_scheme_lem_72 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData)
    (IsConvexMeasureExistsPred82 : Z = idealIdealSchemeDef_28 T.boundary (idealDef_152 T.ideal T.mult T.boundary)
      (idealSchemeDef_96 T.ideal T.mult T.boundary)
      (schemes_curves_prop_lem_418 h_step_hyp_854 hT))
    (hπ : SchemesCurvesNs742 π Z) (I' : X'.IdealSheafData)
    (hI' : (Z.comap π) ^ T.mult * I' = T.ideal.comap π)
    (J' : Finset (Fin (idealIdealSchemeDef_14 π Z T.boundary).length))
    (hnew : idealSchemeDef_76 π Z T.boundary ∉ J') {C' : Set ↥X'}
    (hC' : C' ∈ mvpoly_poly_ideal_eq_lem_2 (idealIdealSchemeDef_14 π Z T.boundary) J') :
    ∃ C : Set ↥T.scheme,
      C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary (idealSchemeDef_16 π Z T.boundary J') ∧
        C ∉ idealSchemeDef_96 T.ideal T.mult T.boundary ∧
        idealIrredIdealDef_2 I' C' = idealIrredIdealDef_2 T.ideal C := by
  classical
  have h_step_hyp_6472 := (schemes_curves_eq_of_ideal_scheme_lem_644 π Z T.boundary J').trans
    (Finset.erase_eq_of_notMem hnew)
  subst IsConvexMeasureExistsPred82
  obtain ⟨hoff, C, hC, h_step_hyp_18798, -, hgen⟩ :=
    h_step_hyp_854.val_fld_3338 T hT.valid (idealDef_152 T.ideal T.mult T.boundary)
      (idealSchemeDef_96 T.ideal T.mult T.boundary)
      (schemes_curves_subset_of_ideal_scheme_lem _ _ _)
      (schemes_curves_prop_lem_418 h_step_hyp_854 hT) X' π hπ
      (idealSchemeDef_16 π _ T.boundary J') C' (by rw [h_step_hyp_6472]; exact hC')
      (irred_prop_of_ideal_scheme_lem hC').genericPoint
      (schemes_curves_prop_of_ideal_scheme_lem_190 hC')
  refine ⟨C, hC, h_step_hyp_18798, ?_⟩
  have h_step_hyp_55802 : π (irred_prop_of_ideal_scheme_lem hC').genericPoint
      = (irred_prop_of_ideal_scheme_lem hC).genericPoint :=
    hgen _ (schemes_curves_prop_of_ideal_scheme_lem_190 hC)
  rw [schemes_curves_eq_of_ideal_scheme_lem_948 I' hC', schemes_curves_eq_of_ideal_scheme_lem_948 T.ideal hC,
    ← h_step_hyp_55802]
  refine schemes_curves_eq_of_ideal_supp_lem_28 h_step_hyp_854 hT π _ hπ I' hI' _ ?_
  rw [schemes_curves_eq_of_ideal_scheme_lem_404] at hoff
  exact hoff

private theorem schemes_curves_prop_of_ideal_scheme_lem_284 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : SchemesCurvesNs742 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 (idealSchemeDef_110 T π q I'))
    (J' : Finset (Fin (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      T.boundary).length))
    (hnew : idealSchemeDef_76 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ mvpoly_poly_ideal_eq_lem_2 (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      T.boundary) J')
    (h_step_hyp_30152 : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 I' C') :
    IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary
        ≤ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card + 1 ∧
      ((idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card
          < IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary →
        idealIrredIdealDef_2 I' C' < wittSubspaceDef_336 T.ideal T.mult T.boundary) := by
  classical
  have h_step_hyp_25552 : IsGenericPoint (irred_prop_of_ideal_scheme_lem hC').genericPoint C' :=
    schemes_curves_prop_of_ideal_scheme_lem_190 hC'
  have h_mem_hyp_1266 : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈ C' := by
    have h0 : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
        closure ({(irred_prop_of_ideal_scheme_lem hC').genericPoint} : Set ↥X') :=
      subset_closure rfl
    rwa [h_step_hyp_25552] at h0
  have log_height_le_lem_26 : ∀ i : Fin (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      T.boundary).length, i ∈ J' →
      C' ⊆ (↑((idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        T.boundary).get i).support : Set ↥X') := by
    intro i hi
    exact (h_step_hyp_854.supp_iff_lem_26 (idealSchemeDef_110 T π q I') hT'.valid J' C' hC' i).2 hi
  have h_mem_hyp_3544 : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
      ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π).support := by
    have h1 := log_height_le_lem_26 _ hnew
    rw [schemes_curves_eq_of_ideal_scheme_lem_1090] at h1
    exact h1 h_mem_hyp_1266
  have h_supp_mem_hyp_30 : π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support :=
    Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 h_mem_hyp_3544
  have h_step_hyp_59346 : π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
      (↑(idealSchemeIdealDef_12 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := h_supp_mem_hyp_30
  rw [supp_eq_lem_66 h_step_hyp_854 hT h, schemes_curves_eq_of_ideal_scheme_lem_26] at h_step_hyp_59346
  obtain ⟨C₀, h_mem_hyp_564, h_step_hyp_31200⟩ := h_step_hyp_59346
  have h_step_hyp_61768 : π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈ IsIdealAbsIdealIffPred2 T.ideal T.mult :=
    supp_subset_lem_42 h_step_hyp_854 hT h h_supp_mem_hyp_30
  obtain ⟨U, hU, a, h_step_hyp_18768⟩ := hT.prop_fld_2180 _ h_step_hyp_61768
  have h_eq_hyp_322 := schemes_curves_prop_of_ideal_scheme_lem_114 h_step_hyp_854 hT h π q hπ I' hI' hT' hnew hC'
    U hU a h_step_hyp_18768 h_mem_hyp_564 h_step_hyp_31200
  have h_mem_hyp_1080 : C₀ ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary (idealDef_152 T.ideal T.mult T.boundary) :=
    schemes_curves_subset_of_ideal_scheme_lem _ _ _ h_mem_hyp_564
  have h_step_hyp_29108 : idealIrredIdealDef_2 T.ideal C₀
      = ((∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    sum_mem_lem_1046 h_step_hyp_854 hT h_mem_hyp_1080 h_step_hyp_31200 U hU a h_step_hyp_18768
  have h_step_hyp_26712 : idealIrredIdealDef_2 T.ideal C₀ = wittSubspaceDef_336 T.ideal T.mult T.boundary :=
    ((schemes_curves_iff_of_ideal_scheme_lem_10 _ _ _ C₀).1 h_mem_hyp_564).2
  rw [h_step_hyp_29108] at h_eq_hyp_322
  obtain ⟨S1, hS1⟩ : ∃ s : ℕ, s = ∑ i ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      T.boundary J', a i := ⟨_, rfl⟩
  obtain ⟨CoreArithmeticNs2740, hS2⟩ : ∃ s : ℕ, s = ∑ j ∈ idealDef_152 T.ideal T.mult T.boundary, a j :=
    ⟨_, rfl⟩
  rw [← hS1, ← hS2] at h_eq_hyp_322
  have h_lt_hyp_1842 : idealIrredIdealDef_2 I' C' < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_ne (le_top : ((S1 : ℕ∞) + (CoreArithmeticNs2740 : ℕ∞)) ≤ ⊤) ?_)
    · rw [← h_eq_hyp_322]
      exact le_self_add
    · intro hc
      have hcc : ((S1 + CoreArithmeticNs2740 : ℕ) : ℕ∞) = ⊤ := by rw [Nat.cast_add]; exact hc
      simp at hcc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt h_lt_hyp_1842)
  have hnm : n + T.mult = S1 + CoreArithmeticNs2740 := by
    have norm_le_lem_26 : ((n + T.mult : ℕ) : ℕ∞) = ((S1 + CoreArithmeticNs2740 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_add, hn]
      exact h_eq_hyp_322
    exact_mod_cast norm_le_lem_26
  have hmn : T.mult ≤ n := by
    have hc3 : ((T.mult : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by rw [hn]; exact h_step_hyp_30152
    exact_mod_cast hc3
  by_cases hk : (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card
      < IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary
  · have h_mem_hyp_916 : ∀ j ∈ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J',
        π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      have h1 := log_height_le_lem_26 _ ((schemes_curves_iff_of_ideal_scheme_lem_6 _ _ _ _ j).1 hj)
      rw [schemes_curves_eq_of_ideal_scheme_lem_700] at h1
      have h2 : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
          (idealIdealSchemeDef_4 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
            (T.boundary.get j)).support := h1 h_mem_hyp_1266
      have h3 : (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
          ((T.boundary.get j).comap π).support :=
        Scheme.IdealSheafData.support_antitone (schemes_curves_le_of_ideal_scheme_lem_156 π _ _) h2
      exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.1 h3
    have hp : S1 < T.mult := by
      rw [hS1]
      exact schemes_curves_prop_of_card_supp_lem h_step_hyp_854 hT hU a h_step_hyp_18768 _ h_mem_hyp_916 hk
    have h_card_hyp_6 : (idealDef_152 T.ideal T.mult T.boundary).card
        = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := card_eq_lem_330 h_step_hyp_854 hT h
    have h_mem_hyp_1622 : ∀ j ∈ idealDef_152 T.ideal T.mult T.boundary,
        π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈ (T.boundary.get j).support := by
      intro j hj
      exact (supp_iff_lem_46 h_step_hyp_854 hT h_mem_hyp_1080 j).2 hj h_step_hyp_31200
    obtain ⟨j₀, h_step_hyp_17914, h_step_hyp_53550⟩ : ∃ j₀ ∈ idealDef_152 T.ideal T.mult T.boundary,
        j₀ ∉ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J' := by
      by_contra hc
      push Not at hc
      have hsub : idealDef_152 T.ideal T.mult T.boundary
          ⊆ idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J' :=
        fun j hj => hc j hj
      have hcc := Finset.card_le_card hsub
      omega
    have h_card_le_hyp_132 : (∑ j ∈ (idealDef_152 T.ideal T.mult T.boundary).erase j₀, a j) < T.mult := by
      refine schemes_curves_prop_of_card_supp_lem h_step_hyp_854 hT hU a h_step_hyp_18768 _
        (fun j hj => h_mem_hyp_1622 j (Finset.mem_of_mem_erase hj)) ?_
      have hce := Finset.card_erase_of_mem h_step_hyp_17914
      omega
    have hsplit : (∑ j ∈ (idealDef_152 T.ideal T.mult T.boundary).erase j₀, a j) + a j₀ = CoreArithmeticNs2740 := by
      rw [hS2]
      exact Finset.sum_erase_add _ _ h_step_hyp_17914
    have h_sum_le_hyp_30 : T.mult ≤ ∑ j ∈ insert j₀ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        T.boundary J'), a j := by
      rw [Finset.sum_insert h_step_hyp_53550, ← hS1]
      omega
    have h_step_hyp_8110 : π (irred_prop_of_ideal_scheme_lem hC').genericPoint ∈
        (↑(idealIdealDef_14 T.boundary (insert j₀ (idealSchemeDef_16 π
          (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J'))).support : Set ↥T.scheme) := by
      refine supp_mem_of_ideal_lem_24 T.boundary _ _ ?_
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj2
      · exact h_mem_hyp_1622 _ h_step_hyp_17914
      · exact h_mem_hyp_916 _ hj2
    obtain ⟨C, hxC, h_step_hyp_61598⟩ :=
      schemes_curves_mem_of_ideal_supp_lem T.boundary _ _ h_step_hyp_8110
    have h_step_hyp_31030 : idealIrredIdealDef_2 T.ideal C
        = ((∑ j ∈ insert j₀ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
            T.boundary J'), a j : ℕ) : ℕ∞) :=
      sum_mem_lem_1046 h_step_hyp_854 hT h_step_hyp_61598 hxC U hU a h_step_hyp_18768
    have h_step_hyp_40 : IsIdealPropPred14 T.ideal T.mult T.boundary
        (insert j₀ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J')).card
        (insert j₀ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J')) C :=
      ⟨rfl, h_step_hyp_61598, by rw [h_step_hyp_31030]; exact_mod_cast h_sum_le_hyp_30⟩
    have matrix_linear_le_lem_796 : 1 ≤ (insert j₀ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        T.boundary J')).card := Finset.card_pos.2 ⟨j₀, Finset.mem_insert_self _ _⟩
    have h_eq_hyp_5462 := (schemes_curves_exists_of_ideal_scheme_lem_16 T.ideal T.mult T.boundary ⟨_, matrix_linear_le_lem_796, _, _, h_step_hyp_40⟩).2.2
      _ matrix_linear_le_lem_796 _ _ h_step_hyp_40
    have h_step_hyp_35856 : (insert j₀ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        T.boundary J')).card
        ≤ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card + 1 :=
      Finset.card_insert_le _ _
    refine ⟨by omega, fun _ => ?_⟩
    rw [← hn, ← h_step_hyp_26712, h_step_hyp_29108, ← hS2]
    have hlt : n < CoreArithmeticNs2740 := by omega
    exact_mod_cast hlt
  · exact ⟨by omega, fun hc => absurd hc hk⟩

private theorem schemes_curves_prop_of_scheme_lem_558 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T) (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (h_step_hyp_16092 : idealSchemeIdealDef_12 T.ideal T.mult T.boundary =
      idealIdealSchemeDef_28 T.boundary (idealDef_152 T.ideal T.mult T.boundary)
        (idealSchemeDef_96 T.ideal T.mult T.boundary)
        (schemes_curves_prop_lem_418 h_step_hyp_854 hT))
    (hπ : SchemesCurvesNs742 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap π) ^ T.mult * I' = T.ideal.comap π)
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 (idealSchemeDef_110 T π q I'))
    (h' : IsIdealAbsIdealExistsPred12 I' T.mult
      (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) ≠ 0) :
    IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary
        < IsIdealAbsIdealExistsPred12 I' T.mult
          (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) ∨
      (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary
          = IsIdealAbsIdealExistsPred12 I' T.mult
            (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) ∧
        (wittSubspaceDef_336 I' T.mult
              (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
            < wittSubspaceDef_336 T.ideal T.mult T.boundary ∨
          (wittSubspaceDef_336 T.ideal T.mult T.boundary
              = wittSubspaceDef_336 I' T.mult
                (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) ∧
            List.Lex (· < ·)
              (SchemesCurvesNs122.IsSchemesCurvesLePred36 (idealDef_152 T.ideal T.mult T.boundary))
              (SchemesCurvesNs122.IsSchemesCurvesLePred36
                (idealDef_152 I' T.mult
                  (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
                    T.boundary)))))) := by
  classical
  have hA : ∀ (J' : Finset (Fin (idealIdealSchemeDef_14 π
        (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary).length)) (C' : Set ↥X'),
      C' ∈ mvpoly_poly_ideal_eq_lem_2 (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        T.boundary) J' →
      (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 I' C' → 1 ≤ J'.card →
      IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≤ J'.card := by
    intro J' C' hmem h_step_hyp_39626 matrix_linear_le_lem_796
    by_cases hnew : idealSchemeDef_76 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary ∈ J'
    · have hx := schemes_curves_prop_of_ideal_scheme_lem_284 h_step_hyp_854 hT h π q hπ I' hI' hT' J' hnew hmem
        h_step_hyp_39626
      have h_card_eq_hyp_48 := Finset.card_erase_of_mem hnew
      have h_step_hyp_6472 := schemes_curves_eq_of_ideal_scheme_lem_644 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        T.boundary J'
      have h_card_le_hyp_414 : (Finset.image (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
            (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J')).card
          = (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (inj_prop_of_ideal_scheme_lem_2 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
      rw [h_step_hyp_6472] at h_card_le_hyp_414
      have h1 := hx.1
      omega
    · obtain ⟨C, hC, -, h_step_hyp_1998⟩ :=
        schemes_curves_prop_of_ideal_scheme_lem_72 h_step_hyp_854 hT π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
          h_step_hyp_16092 hπ I' hI' J' hnew hmem
      have h_step_hyp_6472 := (schemes_curves_eq_of_ideal_scheme_lem_644 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
        J').trans (Finset.erase_eq_of_notMem hnew)
      have h_card_le_hyp_414 : (Finset.image (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
            (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J')).card
          = (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card :=
        Finset.card_image_of_injective _
          (inj_prop_of_ideal_scheme_lem_2 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
      rw [h_step_hyp_6472] at h_card_le_hyp_414
      have h_step_hyp_40 : IsIdealPropPred14 T.ideal T.mult T.boundary
          (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J').card
          (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary J') C :=
        ⟨rfl, hC, by rw [← h_step_hyp_1998]; exact h_step_hyp_39626⟩
      have h_submodule_mem_hyp_18 : 1 ≤ (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
          T.boundary J').card := by omega
      have hle := (schemes_curves_exists_of_ideal_scheme_lem_16 T.ideal T.mult T.boundary ⟨_, h_submodule_mem_hyp_18, _, _, h_step_hyp_40⟩).2.2
        _ h_submodule_mem_hyp_18 _ _ h_step_hyp_40
      omega
  obtain ⟨J₁, C₁, h_step_hyp_36670⟩ := schemes_curves_exists_of_ideal_scheme_lem_20 I' T.mult
    (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) h'
  have h_card_hyp_2 : J₁.card = IsIdealAbsIdealExistsPred12 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) ∧
      C₁ ∈ mvpoly_poly_ideal_eq_lem_2 (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        T.boundary) J₁ ∧ (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 I' C₁ := h_step_hyp_36670
  obtain ⟨h_card_hyp_108, h_mem_hyp_4242, h_step_hyp_2926⟩ := h_card_hyp_2
  have h_mem_hyp_580 : 1 ≤ J₁.card := by
    rw [h_card_hyp_108]
    exact Nat.pos_of_ne_zero h'
  have h_eq_hyp_76 : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary
      ≤ IsIdealAbsIdealExistsPred12 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) := by
    rw [← h_card_hyp_108]
    exact hA J₁ C₁ h_mem_hyp_4242 h_step_hyp_2926 h_mem_hyp_580
  rcases lt_or_eq_of_le h_eq_hyp_76 with hlt | heq
  · exact Or.inl hlt
  refine Or.inr ⟨heq, ?_⟩
  have h_exists_hyp_334 : ∃ C : Set ↥X',
      IsIdealPropPred14 I' T.mult
          (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
          (IsIdealAbsIdealExistsPred12 I' T.mult
            (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))
          (idealDef_152 I' T.mult
            (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)) C ∧
        idealIrredIdealDef_2 I' C = wittSubspaceDef_336 I' T.mult
          (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) :=
    (schemes_curves_lt_lem_100 h_step_hyp_854 hT' h').1
  obtain ⟨C', h_step_hyp_15172, h_step_hyp_60354⟩ := h_exists_hyp_334
  have h_step_hyp_22218 : (idealDef_152 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)).card
        = IsIdealAbsIdealExistsPred12 I' T.mult
          (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) ∧
      C' ∈ mvpoly_poly_ideal_eq_lem_2 (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
        (idealDef_152 I' T.mult
          (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)) ∧
      (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 I' C' := h_step_hyp_15172
  obtain ⟨h_step_hyp_4838, h_step_hyp_47618, h_step_hyp_56434⟩ := h_step_hyp_22218
  by_cases hnew : idealSchemeDef_76 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary ∈
      idealDef_152 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
  · left
    have hx := schemes_curves_prop_of_ideal_scheme_lem_284 h_step_hyp_854 hT h π q hπ I' hI' hT' _ hnew h_step_hyp_47618
      h_step_hyp_56434
    have h_card_eq_hyp_48 := Finset.card_erase_of_mem hnew
    have h_step_hyp_6472 := schemes_curves_eq_of_ideal_scheme_lem_644 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
      (idealDef_152 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))
    have h_card_le_hyp_414 : (Finset.image (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
          (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
            (idealDef_152 I' T.mult
              (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
            (idealDef_152 I' T.mult
              (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (inj_prop_of_ideal_scheme_lem_2 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
    rw [h_step_hyp_6472] at h_card_le_hyp_414
    have h_eventually_hyp_196 : IsIdealAbsIdealExistsPred12 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary) ≠ 0 := h'
    have hpos : 1 ≤ (idealDef_152 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)).card := by
      rw [h_step_hyp_4838]
      exact Nat.pos_of_ne_zero h_eventually_hyp_196
    have h_eq_hyp_4868 : (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
        (idealDef_152 I' T.mult
          (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))).card
        < IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := by omega
    rw [← h_step_hyp_60354]
    exact hx.2 h_eq_hyp_4868
  · obtain ⟨C, hC, h_step_hyp_18798, h_step_hyp_1998⟩ :=
      schemes_curves_prop_of_ideal_scheme_lem_72 h_step_hyp_854 hT π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        h_step_hyp_16092 hπ I' hI' _ hnew h_step_hyp_47618
    have h_eq_hyp_4456 := (schemes_curves_eq_of_ideal_scheme_lem_644 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
      (idealDef_152 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))).trans
      (Finset.erase_eq_of_notMem hnew)
    have h_card_le_hyp_414 : (Finset.image (idealSchemeDef_20 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
          (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
            (idealDef_152 I' T.mult
              (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
                T.boundary)))).card
        = (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
            (idealDef_152 I' T.mult
              (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
                T.boundary))).card :=
      Finset.card_image_of_injective _
        (inj_prop_of_ideal_scheme_lem_2 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
    rw [h_eq_hyp_4456] at h_card_le_hyp_414
    have h_step_hyp_21098 : (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
        (idealDef_152 I' T.mult
          (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))).card
        = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary := by
      rw [← h_card_le_hyp_414, h_step_hyp_4838]
      exact heq.symm
    have h_lt_hyp_1426 : (T.mult : ℕ∞) ≤ idealIrredIdealDef_2 T.ideal C := by
      rw [← h_step_hyp_1998]
      exact h_step_hyp_56434
    have h_step_hyp_19926 : IsIdealPropPred14 T.ideal T.mult T.boundary
        (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
        (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
          (idealDef_152 I' T.mult
            (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))) C :=
      ⟨h_step_hyp_21098, hC, h_lt_hyp_1426⟩
    have h_step_hyp_13546 : wittSubspaceDef_336 I' T.mult
        (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary)
        ≤ wittSubspaceDef_336 T.ideal T.mult T.boundary := by
      rw [← h_step_hyp_60354, h_step_hyp_1998]
      exact (schemes_curves_exists_lem_88 h_step_hyp_854 hT h).2.1 _ _ h_step_hyp_19926
    rcases lt_or_eq_of_le h_step_hyp_13546 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    · exact Or.inl core_arithmetic_eq_lem_15176
    refine Or.inr ⟨core_arithmetic_eq_lem_15176.symm, ?_⟩
    have h_step_hyp_43236 : idealIrredIdealDef_2 T.ideal C = wittSubspaceDef_336 T.ideal T.mult T.boundary := by
      rw [← h_step_hyp_1998, h_step_hyp_60354, core_arithmetic_eq_lem_15176]
    have h_step_hyp_28156 : IsCoprimeLePred18 T.ideal T.mult T.boundary
        (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
          (idealDef_152 I' T.mult
            (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))) :=
      ⟨C, h_step_hyp_19926, h_step_hyp_43236⟩
    have h_eq_hyp_290 := (schemes_curves_lt_lem_100 h_step_hyp_854 hT h).2 _ h_step_hyp_28156
    have mvpoly_poly_submodule_exists_lem_6 : SchemesCurvesNs122.IsSchemesCurvesLePred36 (idealDef_152 I' T.mult
          (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))
        = SchemesCurvesNs122.IsSchemesCurvesLePred36
          (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
            (idealDef_152 I' T.mult
              (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))) := by
      conv_lhs => rw [← h_eq_hyp_4456]
      exact schemes_curves_eq_of_ideal_scheme_lem_912 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
        T.boundary _
    rcases trichotomous_of (List.Lex (· < ·))
        (SchemesCurvesNs122.IsSchemesCurvesLePred36 (idealDef_152 T.ideal T.mult T.boundary))
        (SchemesCurvesNs122.IsSchemesCurvesLePred36
          (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
            (idealDef_152 I' T.mult
              (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))))
      with h_eq_hyp_3692 | h_step_hyp_50988 | h_eq_hyp_3692
    · rw [mvpoly_poly_submodule_exists_lem_6]
      exact h_eq_hyp_3692
    · exfalso
      have h_step_hyp_38426 : idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
            (idealDef_152 I' T.mult
              (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary))
          = idealDef_152 T.ideal T.mult T.boundary := by
        ext j
        constructor
        · intro hj
          have h1 : (j : ℕ) ∈ SchemesCurvesNs122.IsSchemesCurvesLePred36
              (idealSchemeDef_16 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) T.boundary
                (idealDef_152 I' T.mult
                  (idealIdealSchemeDef_14 π (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
                    T.boundary))) := (SchemesCurvesNs122.schemes_curves_iff_lem_236 _ _).2 ⟨j, hj, rfl⟩
          rw [← h_step_hyp_50988] at h1
          obtain ⟨core_arithmetic_eq_lem_9840, hj2, h_eq_hyp_9068⟩ := (SchemesCurvesNs122.schemes_curves_iff_lem_236 _ _).1 h1
          have h_le_hyp_13486 : core_arithmetic_eq_lem_9840 = j := Fin.val_injective h_eq_hyp_9068
          rwa [h_le_hyp_13486] at hj2
        · intro hj
          have h1 : (j : ℕ) ∈ SchemesCurvesNs122.IsSchemesCurvesLePred36
              (idealDef_152 T.ideal T.mult T.boundary) :=
            (SchemesCurvesNs122.schemes_curves_iff_lem_236 _ _).2 ⟨j, hj, rfl⟩
          rw [h_step_hyp_50988] at h1
          obtain ⟨core_arithmetic_eq_lem_9840, hj2, h_eq_hyp_9068⟩ := (SchemesCurvesNs122.schemes_curves_iff_lem_236 _ _).1 h1
          have h_le_hyp_13486 : core_arithmetic_eq_lem_9840 = j := Fin.val_injective h_eq_hyp_9068
          rwa [h_le_hyp_13486] at hj2
      apply h_step_hyp_18798
      refine (schemes_curves_iff_of_ideal_scheme_lem_10 _ _ _ C).2 ⟨⟨?_, ?_, ?_⟩, h_step_hyp_43236⟩
      · exact card_eq_lem_330 h_step_hyp_854 hT h
      · rw [← h_step_hyp_38426]
        exact hC
      · exact h_lt_hyp_1426
    · exact absurd h_eq_hyp_3692 h_eq_hyp_290

theorem schemes_curves_eq_zero_lem_54 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0) :
    IsIdealAbsIdealExistsPred12 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
        (schemesCurvesDef_284 T).boundary = 0 ∨
      SchemesCurvesNs122.SchemesCurvesNs38.ArtinGaloisFramesNs (SchemesCurvesNs122.sum_eq_lem_20 T.ideal T.mult T.boundary)
        (SchemesCurvesNs122.sum_eq_lem_20 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
          (schemesCurvesDef_284 T).boundary) := by
  classical
  by_cases h' : IsIdealAbsIdealExistsPred12 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
      (schemesCurvesDef_284 T).boundary = 0
  · exact Or.inl h'
  refine Or.inr ?_
  have hT' : SchemesCurvesNs122.SchemesCurvesNs50
      (idealSchemeDef_110 T (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
        (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) ≫ T.schemesCurvesDef_52)
        (mvpolyPolyDef_18 (T.ideal.comap (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)))
          ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap
            (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) T.mult)) :=
    schemes_curves_prop_lem_1328 h_step_hyp_854 hT h
  have hI' : ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap
        (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) ^ T.mult *
      mvpolyPolyDef_18 (T.ideal.comap (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)))
        ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap
          (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) T.mult
      = T.ideal.comap (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) :=
    schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ (ideal_eq_lem_220 h_step_hyp_854 hT h)
  exact schemes_curves_prop_of_scheme_lem_558 h_step_hyp_854 hT h
    (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
    (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) ≫ T.schemesCurvesDef_52)
    (schemes_curves_eq_lem_2232 h_step_hyp_854 hT h) (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 _) _ hI' hT' h'

noncomputable def ncardAbsDef (T : SchemesCurvesNs932.{u}) : ℕ :=
  {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      IsIdealPropPred14 T.ideal T.mult T.boundary (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary) p.1 p.2 ∧
        idealIrredIdealDef_2 T.ideal p.2 = wittSubspaceDef_336 T.ideal T.mult T.boundary}.ncard

noncomputable def schemesCurvesDef_100 (D : ℕ) (T : SchemesCurvesNs932.{u}) :
    Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (D - IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary,
    toLex ((wittSubspaceDef_336 T.ideal T.mult T.boundary).toNat, ncardAbsDef T))

private theorem schemes_curves_lt_lem_152 {a b : ℕ∞} (hab : a < b) (hb : b ≠ ⊤) :
    a.toNat < b.toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hb
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hab)
  subst hn
  subst hm
  have hmn : m < n := by exact_mod_cast hab
  simpa using hmn

private theorem schemes_curves_prop_lem_1610 {D : ℕ} {T1 MatrixLinearNs352 : SchemesCurvesNs932.{u}}
    (core_arithmetic_exists_lem_630 :
      D - IsIdealAbsIdealExistsPred12 T1.ideal T1.mult T1.boundary
          < D - IsIdealAbsIdealExistsPred12 MatrixLinearNs352.ideal MatrixLinearNs352.mult MatrixLinearNs352.boundary ∨
        (D - IsIdealAbsIdealExistsPred12 T1.ideal T1.mult T1.boundary
            = D - IsIdealAbsIdealExistsPred12 MatrixLinearNs352.ideal MatrixLinearNs352.mult MatrixLinearNs352.boundary ∧
          ((wittSubspaceDef_336 T1.ideal T1.mult T1.boundary).toNat
              < (wittSubspaceDef_336 MatrixLinearNs352.ideal MatrixLinearNs352.mult MatrixLinearNs352.boundary).toNat ∨
            ((wittSubspaceDef_336 T1.ideal T1.mult T1.boundary).toNat
                = (wittSubspaceDef_336 MatrixLinearNs352.ideal MatrixLinearNs352.mult MatrixLinearNs352.boundary).toNat ∧
              ncardAbsDef T1 < ncardAbsDef MatrixLinearNs352)))) :
    schemesCurvesDef_100 D T1 < schemesCurvesDef_100 D MatrixLinearNs352 := by
  have hgen : ∀ {a b c a' b' c' : ℕ},
      (a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c')))) →
      (toLex (a, toLex (b, c)) : Lex (ℕ × Lex (ℕ × ℕ)))
        < toLex (a', toLex (b', c')) := by
    intro a b c a' b' c' hh
    rcases hh with h1 | ⟨rfl, h1⟩
    · exact Prod.Lex.left _ _ h1
    · refine Prod.Lex.right _ ?_
      rcases h1 with h2 | ⟨rfl, h2⟩
      · exact Prod.Lex.left _ _ h2
      · exact Prod.Lex.right _ h2
  exact hgen core_arithmetic_exists_lem_630

theorem schemes_curves_lt_lem_56 (h_step_hyp_854 : SchemesCurvesNs584.{u}) {D : ℕ} {T : SchemesCurvesNs932.{u}}
    (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    (hD : schemeSchemeDef_8 T.scheme ≤ D)
    (h' : IsIdealAbsIdealExistsPred12 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
      (schemesCurvesDef_284 T).boundary ≠ 0) :
    schemesCurvesDef_100 D (schemesCurvesDef_284 T) < schemesCurvesDef_100 D T := by
  classical
  have h_step_hyp_40934 : SchemesCurvesNs122.SchemesCurvesNs50 (schemesCurvesDef_284 T) :=
    schemes_curves_prop_lem_1328 h_step_hyp_854 hT h
  have h_eq_hyp_6028 := (schemes_curves_eq_zero_lem_54 h_step_hyp_854 hT h).resolve_left h'
  have h_step_hyp_47600 :
      IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary
          < IsIdealAbsIdealExistsPred12 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
              (schemesCurvesDef_284 T).boundary ∨
        (IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary
            = IsIdealAbsIdealExistsPred12 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
                (schemesCurvesDef_284 T).boundary ∧
          (wittSubspaceDef_336 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
                (schemesCurvesDef_284 T).boundary
              < wittSubspaceDef_336 T.ideal T.mult T.boundary ∨
            (wittSubspaceDef_336 T.ideal T.mult T.boundary
                = wittSubspaceDef_336 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
                    (schemesCurvesDef_284 T).boundary ∧
              List.Lex (· < ·)
                (SchemesCurvesNs122.IsSchemesCurvesLePred36 (idealDef_152 T.ideal T.mult T.boundary))
                (SchemesCurvesNs122.IsSchemesCurvesLePred36
                  (idealDef_152 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
                    (schemesCurvesDef_284 T).boundary))))) := h_eq_hyp_6028
  refine schemes_curves_prop_lem_1610 ?_
  rcases h_step_hyp_47600 with hrank | ⟨hrank, h_prod_mem_hyp_4⟩
  · left
    obtain ⟨J, C, h_step_hyp_40⟩ :=
      schemes_curves_exists_of_ideal_scheme_lem_20 (schemesCurvesDef_284 T).ideal (schemesCurvesDef_284 T).mult
        (schemesCurvesDef_284 T).boundary h'
    unfold IsIdealPropPred14 at h_step_hyp_40
    obtain ⟨hcard, h_poly_hyp_52, -⟩ := h_step_hyp_40
    have hlt : J.card < schemeSchemeDef_8 (schemesCurvesDef_284 T).scheme :=
      h_step_hyp_854.prop_fld_992 (schemesCurvesDef_284 T) h_step_hyp_40934.valid J ⟨C, h_poly_hyp_52⟩
    have hdim : schemeSchemeDef_8 (schemesCurvesDef_284 T).scheme ≤ D :=
      le_trans (schemes_curves_le_lem_152 h_step_hyp_854 hT h) hD
    omega
  · right
    refine ⟨by rw [hrank], ?_⟩
    rcases h_prod_mem_hyp_4 with zmodDef_48 | ⟨zmodDef_48, hpos⟩
    · left
      exact schemes_curves_lt_lem_152 zmodDef_48 (schemes_curves_exists_lem_88 h_step_hyp_854 hT h).2.2.2.ne
    · right
      refine ⟨by rw [zmodDef_48], ?_⟩
      exact schemes_curves_prop_of_ideal_scheme_lem_232 h_step_hyp_854 hT h
        (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))
        (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) ≫ T.schemesCurvesDef_52)
        (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 _)
        (mvpolyPolyDef_18 (T.ideal.comap (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)))
          ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap
            (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary))) T.mult)
        (schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ (ideal_eq_lem_220 h_step_hyp_854 hT h))
        h_step_hyp_40934 h' hrank.symm zmodDef_48.symm

private theorem schemes_curves_prop_of_ideal_scheme_lem_304 {X Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian Y] (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (Z : X.IdealSheafData) (Z' : Y.IdealSheafData) (IsConvexMeasureExistsPred82 : Z' = Z.comap g)
    (I : X.IdealSheafData) (m : ℕ) (L : List X.IdealSheafData) (L' : List Y.IdealSheafData)
    (hL : SchemesCurvesNs932.SchemesCurvesNs256 (List.map (fun D => D.comap g) L) L')
    (log_height_le_lem_26 : ∃ J : (SchemesCurvesNs690 Z).IdealSheafData,
      (Z.comap (SchemesCurvesNs690.proj Z)) ^ m * J = I.comap (SchemesCurvesNs690.proj Z))
    (h_step_hyp_42360 : ∃ J : (SchemesCurvesNs690 Z').IdealSheafData,
      (Z'.comap (SchemesCurvesNs690.proj Z')) ^ m * J = (I.comap g).comap (SchemesCurvesNs690.proj Z'))
    (hBC : SchemesCurvesNs742 (CategoryTheory.Limits.pullback.snd (SchemesCurvesNs690.proj Z) g) (Z.comap g)) :
    ∃ φ : SchemesCurvesNs690 Z' ⟶ SchemesCurvesNs690 Z, AlgebraicGeometry.Flat φ ∧
      φ ≫ SchemesCurvesNs690.proj Z = SchemesCurvesNs690.proj Z' ≫ g ∧
        mvpolyPolyDef_18 ((I.comap g).comap (SchemesCurvesNs690.proj Z')) (Z'.comap (SchemesCurvesNs690.proj Z')) m =
            (mvpolyPolyDef_18 (I.comap (SchemesCurvesNs690.proj Z)) (Z.comap (SchemesCurvesNs690.proj Z)) m).comap φ ∧
          SchemesCurvesNs932.SchemesCurvesNs256
            (List.map (fun D => D.comap φ) (idealIdealSchemeDef_14 (SchemesCurvesNs690.proj Z) Z L))
            (idealIdealSchemeDef_14 (SchemesCurvesNs690.proj Z') Z' L') := by
  classical
  have : AlgebraicGeometry.IsNoetherian (SchemesCurvesNs690 Z) :=
    schemes_curves_prop_of_ideal_scheme_lem_56 (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 Z)
  have : AlgebraicGeometry.IsNoetherian (SchemesCurvesNs690 Z') :=
    schemes_curves_prop_of_ideal_scheme_lem_56 (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 Z')
  have h_step_hyp_53282 : SchemesCurvesNs742 (SchemesCurvesNs690.proj Z') (Z.comap g) := by
    rw [← IsConvexMeasureExistsPred82]
    exact SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 Z'
  obtain ⟨e, hsnd⟩ := h_step_hyp_53282.schemes_curves_eq_lem_1428 hBC
  obtain ⟨φ, hφ⟩ : ∃ φ : SchemesCurvesNs690 Z' ⟶ SchemesCurvesNs690 Z, φ = e.hom ≫
      CategoryTheory.Limits.pullback.fst (SchemesCurvesNs690.proj Z) g := ⟨_, rfl⟩
  have hcomm : φ ≫ SchemesCurvesNs690.proj Z = SchemesCurvesNs690.proj Z' ≫ g := by
    rw [hφ, Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc, hsnd]
  have hsq : IsPullback φ (SchemesCurvesNs690.proj Z') (SchemesCurvesNs690.proj Z) g := by
    refine IsPullback.of_iso_pullback ⟨hcomm⟩ e ?_ hsnd
    exact hφ.symm
  have hF : (Z.comap (SchemesCurvesNs690.proj Z)).comap φ = Z'.comap (SchemesCurvesNs690.proj Z') := by
    have h1 : (Z.comap (SchemesCurvesNs690.proj Z)).comap φ = (Z.comap g).comap (SchemesCurvesNs690.proj Z') := by
      simp only [← Scheme.IdealSheafData.comap_comp]
      rw [hcomm]
    rw [h1, ← IsConvexMeasureExistsPred82]
  have hI : (I.comap (SchemesCurvesNs690.proj Z)).comap φ = (I.comap g).comap (SchemesCurvesNs690.proj Z') := by
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [hcomm]
  refine ⟨φ, ?_, hcomm, ?_, ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Flat) hsq.flip ‹AlgebraicGeometry.Flat g›
  · have hc1 : (Z.comap (SchemesCurvesNs690.proj Z)) ^ m *
        mvpolyPolyDef_18 (I.comap (SchemesCurvesNs690.proj Z)) (Z.comap (SchemesCurvesNs690.proj Z)) m = I.comap (SchemesCurvesNs690.proj Z) :=
      schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ log_height_le_lem_26
    have norm_le_lem_26 : (Z'.comap (SchemesCurvesNs690.proj Z')) ^ m *
        mvpolyPolyDef_18 ((I.comap g).comap (SchemesCurvesNs690.proj Z')) (Z'.comap (SchemesCurvesNs690.proj Z')) m =
          (I.comap g).comap (SchemesCurvesNs690.proj Z') := schemes_curves_eq_of_ideal_scheme_lem_1084 _ _ _ h_step_hyp_42360
    have hc3 : (Z'.comap (SchemesCurvesNs690.proj Z')) ^ m *
        (mvpolyPolyDef_18 (I.comap (SchemesCurvesNs690.proj Z)) (Z.comap (SchemesCurvesNs690.proj Z)) m).comap φ =
          (I.comap g).comap (SchemesCurvesNs690.proj Z') := by
      have h4 := congrArg (fun J : (SchemesCurvesNs690 Z).IdealSheafData => J.comap φ) hc1
      simpa only [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, hF, hI]
        using h4
    exact (((SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 Z').schemes_curves_prop_of_ideal_scheme_lem_554).pow m).schemes_curves_eq_of_ideal_lem_188
      (norm_le_lem_26.trans hc3.symm)
  · have hst : ∀ D : X.IdealSheafData, (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z) Z D).comap φ =
        idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z') Z' (D.comap g) := by
      intro D
      have hD := schemes_curves_eq_of_ideal_scheme_lem_794 (SchemesCurvesNs690.proj Z) g
        (SchemesCurvesNs690.proj Z') φ hsq Z D (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 Z)
      rw [← IsConvexMeasureExistsPred82] at hD
      exact hD
    have h_step_hyp_41356 : (idealIdealSchemeDef_24 (SchemesCurvesNs690.proj Z) Z).comap φ =
        idealIdealSchemeDef_24 (SchemesCurvesNs690.proj Z') Z' := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_404, schemes_curves_eq_of_ideal_scheme_lem_404]
      exact hF
    have htop : idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z') Z' (⊤ : Y.IdealSheafData) = ⊤ := by
      have h0 := schemes_curves_le_of_ideal_scheme_lem_156 (SchemesCurvesNs690.proj Z') Z' (⊤ : Y.IdealSheafData)
      rw [Scheme.IdealSheafData.comap_top] at h0
      exact top_le_iff.mp h0
    have mvpoly_poly_coeff_eq_lem_106 : List.map (fun D => D.comap φ) (List.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z) Z) L) =
        List.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z') Z') (List.map (fun D => D.comap g) L) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro D _
      simp only [Function.comp_apply]
      exact hst D
    simp only [idealIdealSchemeDef_14, List.map_append, List.map_cons, List.map_nil, mvpoly_poly_coeff_eq_lem_106, h_step_hyp_41356]
    exact SchemesCurvesNs122.schemes_curves_prop_of_ideal_lem_402
      (SchemesCurvesNs932.SchemesCurvesNs256.map (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj Z') Z') htop hL)
      (SchemesCurvesNs122.ideal_eq_lem_482 _)

theorem schemes_curves_prop_of_ideal_scheme_lem_204 (h_step_hyp_854 : SchemesCurvesNs584.{u})
    {T : SchemesCurvesNs932.{u}} (hT : SchemesCurvesNs122.SchemesCurvesNs50 T)
    (h : IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary ≠ 0)
    {Y : Scheme.{u}} {k' : Type u} [Field k']
    {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme} [AlgebraicGeometry.Flat g]
    {E' : List (T.schemeDef_92 Y k' q g).scheme.IdealSheafData}
    (h_exp_le_hyp_114 : SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_92 Y k' q g).boundary E')
    (hT' : SchemesCurvesNs122.SchemesCurvesNs50 ((T.schemeDef_92 Y k' q g).idealDef_138 E'))
    (h' : IsIdealAbsIdealExistsPred12 ((T.schemeDef_92 Y k' q g).idealDef_138 E').ideal
        ((T.schemeDef_92 Y k' q g).idealDef_138 E').mult
        ((T.schemeDef_92 Y k' q g).idealDef_138 E').boundary ≠ 0)
    (h_step_hyp_12018 : SchemesCurvesNs122.SchemesCurvesNs648 T Y k' q g)
    (h_step_hyp_17134 : IsIdealAbsIdealExistsPred12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary = IsIdealAbsIdealExistsPred12 T.ideal T.mult T.boundary)
    (h_step_hyp_47442 : wittSubspaceDef_336 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary = wittSubspaceDef_336 T.ideal T.mult T.boundary)
    (h_step_hyp_35212 : idealDef_152 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
        (T.schemeDef_92 Y k' q g).boundary =
      Finset.image (SchemesCurvesNs122.schemeDef_118 T Y k' q g)
        (idealDef_152 T.ideal T.mult T.boundary)) :
    ∃ g' : (schemesCurvesDef_284 ((T.schemeDef_92 Y k' q g).idealDef_138 E')).scheme ⟶
        (schemesCurvesDef_284 T).scheme,
      AlgebraicGeometry.Flat g' ∧
        g' ≫ SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary) =
            SchemesCurvesNs690.proj (idealSchemeIdealDef_12 ((T.schemeDef_92 Y k' q g).idealDef_138 E').ideal
              ((T.schemeDef_92 Y k' q g).idealDef_138 E').mult
              ((T.schemeDef_92 Y k' q g).idealDef_138 E').boundary) ≫ g ∧
          (schemesCurvesDef_284 ((T.schemeDef_92 Y k' q g).idealDef_138 E')).ideal =
              (schemesCurvesDef_284 T).ideal.comap g' ∧
            SchemesCurvesNs932.SchemesCurvesNs256
              ((schemesCurvesDef_284 T).schemeDef_92
                  (schemesCurvesDef_284 ((T.schemeDef_92 Y k' q g).idealDef_138 E')).scheme k'
                  (schemesCurvesDef_284 ((T.schemeDef_92 Y k' q g).idealDef_138 E')).schemesCurvesDef_52
                  g').boundary
              (schemesCurvesDef_284 ((T.schemeDef_92 Y k' q g).idealDef_138 E')).boundary := by
  classical
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.schemes_curves_eq_lem_40
  have : AlgebraicGeometry.IsNoetherian Y := hT'.valid.schemes_curves_eq_lem_40
  have h_prime_mem_hyp_6 : SchemesCurvesNs122.SchemesCurvesNs50 (T.schemeDef_92 Y k' q g) :=
    SchemesCurvesNs122.schemes_curves_prop_of_ideal_lem_2 h_step_hyp_854
      ((T.schemeDef_92 Y k' q g).idealDef_138 E') hT' (T.schemeDef_92 Y k' q g).boundary h_exp_le_hyp_114.symm
  have prop_fld_860 : idealSchemeIdealDef_12 (T.schemeDef_92 Y k' q g).ideal (T.schemeDef_92 Y k' q g).mult
      (T.schemeDef_92 Y k' q g).boundary = (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap g :=
    SchemesCurvesNs122.schemes_curves_prop_of_scheme_lem_402 h_step_hyp_854 T Y k' q g hT h_prime_mem_hyp_6 h_step_hyp_12018 h_step_hyp_17134 h_step_hyp_47442
      h_step_hyp_35212
  have IsConvexMeasureExistsPred82 : idealSchemeIdealDef_12 ((T.schemeDef_92 Y k' q g).idealDef_138 E').ideal
      ((T.schemeDef_92 Y k' q g).idealDef_138 E').mult
      ((T.schemeDef_92 Y k' q g).idealDef_138 E').boundary =
      (idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap g :=
    ((SchemesCurvesNs122.schemes_curves_eq_of_ideal_scheme_lem_140 (T.schemeDef_92 Y k' q g).ideal
      (T.schemeDef_92 Y k' q g).mult h_exp_le_hyp_114).symm).trans prop_fld_860
  have hL : SchemesCurvesNs932.SchemesCurvesNs256 (List.map (fun D => D.comap g) T.boundary) E' := h_exp_le_hyp_114
  have hBC : SchemesCurvesNs742 (CategoryTheory.Limits.pullback.snd
      (SchemesCurvesNs690.proj (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)) g)
      ((idealSchemeIdealDef_12 T.ideal T.mult T.boundary).comap g) :=
    (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)).schemes_curves_prop_of_ideal_scheme_lem_394 g
  obtain ⟨φ, matrix_linear_exists_of_mvpoly_poly_lem_80, hcomm, h_ideal_norm_ideal_le_hyp_10, supp_coeff_le_of_mvpoly_poly_lem_80⟩ :=
    schemes_curves_prop_of_ideal_scheme_lem_304 g (idealSchemeIdealDef_12 T.ideal T.mult T.boundary)
      (idealSchemeIdealDef_12 ((T.schemeDef_92 Y k' q g).idealDef_138 E').ideal
        ((T.schemeDef_92 Y k' q g).idealDef_138 E').mult
        ((T.schemeDef_92 Y k' q g).idealDef_138 E').boundary) IsConvexMeasureExistsPred82 T.ideal T.mult T.boundary E' hL
      (ideal_eq_lem_220 h_step_hyp_854 hT h)
      (ideal_eq_lem_220 h_step_hyp_854 hT' h') hBC
  exact ⟨φ, matrix_linear_exists_of_mvpoly_poly_lem_80, hcomm, h_ideal_norm_ideal_le_hyp_10, supp_coeff_le_of_mvpoly_poly_lem_80⟩

end SchemesCurvesNs936

end
