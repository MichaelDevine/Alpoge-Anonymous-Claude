import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936DetEq138
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936TransportIdealDisjointIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLe48
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct34
import Reductions.SchemesCurves.SchemesCurvesNs928IdealEqBij
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs934

def IsSchemeIffPred : Prop :=
  ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.schemesCurvesDef_52 = q → (T.schemeDef_36 Y q h).CoreArithmeticModelNs

theorem scheme_iff_lem_36 :
    IsSchemeIffPred.{u} ↔
      ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs → ∀ (Y : Scheme.{u})
        (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
        h ≫ T.schemesCurvesDef_52 = q → (T.schemeDef_36 Y q h).CoreArithmeticModelNs :=
  Iff.rfl

theorem SchemesCurvesNs278.schemes_curves_eq_lem_1460 (ci : SchemesCurvesNs278.{u}) :
    IsSchemeIffPred.{u} :=
  ci.scheme_fld_14

end SchemesCurvesNs934

namespace SchemesCurvesNs504

private theorem supp_subset_of_ideal_scheme_lem_34 {X : Scheme.{u}} (I : X.IdealSheafData) (s : ℕ) :
    ((I ^ s).support : Set ↥X) ⊆ (I.support : Set ↥X) := by
  intro x hx
  simp only [SetLike.mem_coe] at hx ⊢
  rw [supp_iff_of_ideal_lem_14] at hx ⊢
  intro hI
  refine hx ?_
  rw [schemes_curves_eq_of_ideal_lem_284, hI, Ideal.top_pow]

private theorem schemes_curves_eq_of_ideal_scheme_lem_150 {X : Scheme.{u}} (A : ℕ → X.IdealSheafData) (n s : ℕ) :
    (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range (n + 1))).prod = A n ^ s := by
  have h1 : (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range n)).prod = 1 := by
    refine List.prod_eq_one ?_
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [if_neg (Nat.ne_of_lt hj), pow_zero]
  rw [List.range_succ, List.map_append, List.prod_append, h1, one_mul]
  simp

private theorem ideal_le_of_scheme_lem_2 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ J : X.IdealSheafData, I ≤ J ∧ J ^ s ≤ idealIdealSchemeDef_10 k p I m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨idealAbsDef_28 k p n I, schemes_curves_le_of_ideal_scheme_lem_76 k p n I, ?_⟩
  have h0 : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0))
      = (n + 1 - n) * (if n = n then s else 0) := by
    refine Finset.sum_eq_single n (fun b _ hb => by simp [hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hsum : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0)) = s := by
    rw [h0, if_pos rfl, Nat.add_sub_cancel_left, one_mul]
  have hc : s ≤ ∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0) := hsum.ge
  have h := schemes_curves_le_of_ideal_sum_lem_2 k p I (n + 1) s
    (fun j => if j = n then s else 0) hc
  rw [schemes_curves_eq_of_ideal_scheme_lem_150] at h
  exact h

theorem schemes_curves_eq_lem_1910 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    [AlgebraicGeometry.LocallyOfFiniteType T.schemesCurvesDef_52] :
    IsIdealIdealLePred T core_arithmetic_eq_lem_15176 = SchemesCurvesNs936.idealIdealSchemeDef_16 T.base T.schemesCurvesDef_52 T.ideal T.mult :=
  rfl

theorem schemes_curves_prop_lem_288 (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs) :
    SchemesCurvesNs420 (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) := by
  have := core_arithmetic_eq_lem_15176.val_fld_6262
  obtain ⟨J, hIJ, matrix_eq_zero_lem_168⟩ :=
    ideal_le_of_scheme_lem_2 T.base T.schemesCurvesDef_52 T.ideal T.mult (IsSchemesCurvesLePred40 T.mult) core_arithmetic_eq_lem_15176.one_le_mult
  have hle : J ^ IsSchemesCurvesLePred40 T.mult ≤ IsIdealIdealLePred T core_arithmetic_eq_lem_15176 := by
    rw [schemes_curves_eq_lem_1910 T core_arithmetic_eq_lem_15176, schemes_curves_eq_of_ideal_scheme_lem_424]
    exact matrix_eq_zero_lem_168
  have hnz := core_arithmetic_eq_lem_15176.val_fld_2740
  rw [supp_iff_of_ideal_scheme_lem] at hnz ⊢
  intro C hC hsub
  refine hnz C hC ?_
  intro x hx
  have h1 := hsub hx
  have h2 := SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hle) h1
  have h3 := supp_subset_of_ideal_scheme_lem_34 J (IsSchemesCurvesLePred40 T.mult) h2
  exact SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hIJ) h3

theorem schemes_curves_le_lem_86 (htf : SchemesCurvesStruct16.{u}) (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_30152 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) (x : ↥T.scheme) :
    idealIdealDef_62 (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) x ≤ ((schemesCurvesDef_746 T : ℕ) : ℕ∞) := by
  have := core_arithmetic_eq_lem_15176.val_fld_6262
  have := core_arithmetic_eq_lem_15176.charZero
  have := core_arithmetic_eq_lem_15176.smooth
  by_cases hemp : IsIdealAbsIdealIffPred2 T.ideal T.mult = ∅
  · have htop : IsIdealIdealLePred T core_arithmetic_eq_lem_15176 = ⊤ := by
      rw [schemes_curves_eq_lem_1910 T core_arithmetic_eq_lem_15176]
      exact schemes_curves_eq_of_ideal_scheme_lem_432 T.base T.schemesCurvesDef_52 T.ideal core_arithmetic_eq_lem_15176.one_le_mult hemp
    rw [htop, ideal_eq_zero_lem_46]
    simp
  · have hmax : IdealStruct26 T.ideal T.mult :=
      ⟨(schemes_curves_le_of_ideal_lem_22 T.ideal T.mult).2 h_step_hyp_30152, Set.nonempty_iff_ne_empty.2 hemp⟩
    have hLE := htf.schemes_curves_eq_lem_1250.schemes_curves_prop_of_ideal_scheme_lem_544 T.base T.scheme T.schemesCurvesDef_52
      T.ideal T.mult core_arithmetic_eq_lem_15176.one_le_mult hmax (IsSchemesCurvesLePred40 T.mult) (abs_le_lem_1602 T.mult)
    rw [schemes_curves_le_of_ideal_lem_22] at hLE
    have h2 : IsIdealIdealLePred T core_arithmetic_eq_lem_15176 = idealIdealSchemeDef_10 T.base T.schemesCurvesDef_52 T.ideal T.mult (IsSchemesCurvesLePred40 T.mult) := by
      rw [schemes_curves_eq_lem_1910 T core_arithmetic_eq_lem_15176, schemes_curves_eq_of_ideal_scheme_lem_424]
    rw [h2]
    exact hLE x

theorem schemes_curves_prop_lem_1132 (hpb : SchemesCurvesNs934.IsSchemeIffPred.{u})
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T)) :
    (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).CoreArithmeticModelNs := by
  have hvt := SchemesCurvesNs680.schemes_curves_prop_lem_542 T core_arithmetic_eq_lem_15176 (schemes_curves_prop_lem_288 T core_arithmetic_eq_lem_15176)
  have hqc := SchemesCurvesNs680.schemes_curves_prop_lem_1134 T core_arithmetic_eq_lem_15176 h_step_hyp_58940
  rw [SchemesCurvesNs680.schemes_curves_eq_lem_2778 T core_arithmetic_eq_lem_15176]
  exact @hpb (SchemesCurvesNs680.schemesCurvesDef_478 T core_arithmetic_eq_lem_15176) hvt (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176).matrix_linear_eq_lem_60
    (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176 ≫ T.schemesCurvesDef_52) (schemesCurvesDef_756 T core_arithmetic_eq_lem_15176) (SchemesCurvesNs504.val_fld_1596 T core_arithmetic_eq_lem_15176) hqc rfl

theorem schemes_curves_prop_lem_494 (h_step_hyp_19642 : SchemesCurvesNs934.IsSchemeIffPred.{u})
    (T : SchemesCurvesNs932.{u}) (core_arithmetic_eq_lem_15176 : T.CoreArithmeticModelNs)
    (h_step_hyp_58940 : SchemesCurvesNs346.IdealStruct76 T (schemesCurvesDef_562 T core_arithmetic_eq_lem_15176) core_arithmetic_eq_lem_15176.val_fld_6262
      (IsIdealIdealLePred T core_arithmetic_eq_lem_15176) (schemesCurvesDef_746 T)) :
    IsIdealSchemePropPred2 (schemesCurvesDef_618 T core_arithmetic_eq_lem_15176).schemesCurvesDef_52 (idealDef_108 T core_arithmetic_eq_lem_15176) := by
  refine SchemesCurvesNs936.schemes_curves_prop_of_ideal_lem_132 (idealDef_108 T core_arithmetic_eq_lem_15176) ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h_step_hyp_4160, hnone, hsome⟩ :=
    (SchemesCurvesNs928.schemes_curves_prop_lem_1454 T core_arithmetic_eq_lem_15176 h_step_hyp_58940 x).convex_measure_exists_lem_112
  refine ⟨U, hxU, m, c, ?_⟩
  rcases ha : a 0 with _ | t
  · exact Or.inl (hnone 0 (by simp) ha)
  · exact Or.inr ⟨t, hsome 0 (by simp) t ha⟩

end SchemesCurvesNs504

namespace SchemesCurvesNs934

theorem schemes_curves_prop_lem_728 (htf : SchemesCurvesStruct16.{u}) (hdim : IsSchemesCurvesLePred44.{u})
    (hpb : IsSchemeIffPred.{u}) : SchemesCurvesNs356.{u} := by
  refine
    { val_fld_2936 := ?_
      val_fld_592 := ?_
      val_fld_4482 := ?_
      val_fld_6400 := ?_
      val_fld_4002 := ?_
      val_fld_2082 := ?_
      schemes_curves_le_lem_106 := ?_
      schemes_curves_le_lem_278 := ?_
      val_fld_5128 := ?_
      val_fld_3488 := ?_
      val_fld_4582 := ?_
      val_fld_6468 := htf }
  · intro k _ _ P P₁ p _ _ _ π _ Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ h_supp_mem_hyp_20 hsupp matrix_linear_mem_lem_1702 H hH
    exact SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_224 k p π Z E IsConvexMeasureExistsPred82 hπ A A₁ μ hμ h_supp_mem_hyp_20
      hsupp matrix_linear_mem_lem_1702 H hH
  · intro X X₁ π Z hπ A A₁ μ matrix_linear_mem_lem_1702 hsupp
    exact SchemesCurvesNs936.SchemesCurvesNs22.schemes_curves_subset_of_ideal_supp_lem_2 π Z hπ A A₁ μ matrix_linear_mem_lem_1702 hsupp
  · intro T hT s i hi
    exact hdim T hT s i hi
  · intro T core_arithmetic_eq_lem_15176 h_step_hyp_30152
    exact SchemesCurvesNs680.schemes_curves_prop_lem_762 T core_arithmetic_eq_lem_15176 (SchemesCurvesNs504.schemes_curves_le_lem_86 htf T core_arithmetic_eq_lem_15176 h_step_hyp_30152)
  · intro k _ P p _ Z H N h_step_hyp_40186 h_step_hyp_59650 h_step_hyp_50910 h_mem_hyp_2262
    exact SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_568 p Z H N h_step_hyp_59650 h_step_hyp_50910 h_mem_hyp_2262
  · intro T hT s i hi
    exact SchemesCurvesNs932.CoreArithmeticModelNs.artinGaloisDef_40 ideal_scheme_eq_lem_54 hT s i hi
  · intro T hT h_step_hyp_30152 s i hi x
    exact SchemesCurvesNs936.schemes_curves_le_lem_106 T hT h_step_hyp_30152 s i hi x
  · intro T core_arithmetic_eq_lem_15176
    exact SchemesCurvesNs680.schemes_curves_le_lem_278 T core_arithmetic_eq_lem_15176
  · intro T core_arithmetic_eq_lem_15176 h_step_hyp_42294 h_step_hyp_58940
    exact SchemesCurvesNs504.schemes_curves_prop_lem_1132 hpb T core_arithmetic_eq_lem_15176 h_step_hyp_58940
  · intro T core_arithmetic_eq_lem_15176 h_step_hyp_58940 _
    exact SchemesCurvesNs928.schemes_curves_prop_lem_310 T core_arithmetic_eq_lem_15176 h_step_hyp_58940
  · intro T core_arithmetic_eq_lem_15176 h_step_hyp_58940
    exact SchemesCurvesNs928.schemes_curves_prop_lem_1622 T core_arithmetic_eq_lem_15176 h_step_hyp_58940
      (SchemesCurvesNs504.schemes_curves_prop_lem_494 hpb T core_arithmetic_eq_lem_15176 h_step_hyp_58940)

theorem schemes_curves_prop_lem_146 (htf : SchemesCurvesStruct16.{u}) (hdim : IsSchemesCurvesLePred44.{u})
    (ci : SchemesCurvesNs278.{u}) : SchemesCurvesNs356.{u} :=
  schemes_curves_prop_lem_728 htf hdim (SchemesCurvesNs278.schemes_curves_eq_lem_1460 ci)

end SchemesCurvesNs934

end SchemesCurvesNs936

end
