import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936GeometrySchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.MatrixLinear.SchemesCurvesNs936CharZeroSum118

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_1046 {X : Scheme.{u}} (g : ℕ → X.IdealSheafData) (l : List ℕ)
    (U : X.affineOpens) :
    ((l.map g).prod).ideal U = (l.map (fun j => (g j).ideal U)).prod := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top,
        Scheme.IdealSheafData.ideal_top]
      exact Ideal.one_eq_top.symm
  | cons a t ih =>
      have hmul : ((g a) * (t.map g).prod).ideal U
          = (g a).ideal U * ((t.map g).prod).ideal U := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hmul, ih]

private theorem ideal_prod_mem_lem_12 {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ℕ → Ideal R) (n : ℕ) :
    Ideal.map φ (∏ j ∈ Finset.range n, g j) = ∏ j ∈ Finset.range n, Ideal.map φ (g j) :=
  map_prod (Ideal.mapHom φ) g (Finset.range n)

private theorem ideal_eq_lem_122 (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m : ℕ)
    (c : ℕ → ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (idealAbsDef_12 k j J) = idealAbsDef_12 k j (Ideal.map φ J)) :
    Ideal.map φ (idealProdIdealDef k J m c) = idealProdIdealDef k (Ideal.map φ J) m c := by
  rw [prod_mem_of_ideal_lem_2, prod_mem_of_ideal_lem_2, ideal_prod_mem_lem_12]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Ideal.map_pow, h j]

private theorem ideal_eq_lem_66 (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m s : ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (idealAbsDef_12 k j J) = idealAbsDef_12 k j (Ideal.map φ J)) :
    Ideal.map φ (IsIdealIdealLePred k J m s) = IsIdealIdealLePred k (Ideal.map φ J) m s := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine (matrix_linear_le_of_ideal_lem_44 k J m s _).mpr ?_
    intro c hc
    rw [← Ideal.map_le_iff_le_comap, ideal_eq_lem_122 k φ J m c h]
    exact matrix_linear_le_of_ideal_lem_16 k (Ideal.map φ J) m s c hc
  · refine (matrix_linear_le_of_ideal_lem_44 k (Ideal.map φ J) m s _).mpr ?_
    intro c hc
    rw [← ideal_eq_lem_122 k φ J m c h]
    exact Ideal.map_mono (matrix_linear_le_of_ideal_lem_16 k J m s c hc)

private theorem schemes_curves_le_of_ideal_lem_76 (k : Type u) [CommRing k] {S : Type u}
    [CommRing S] [Algebra k S] (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (idealAbsDef_12 k (m - 1) J) ^ t ≤ IsIdealIdealLePred k J m t := by
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : m - (m - 1) = 1 := by omega
  have hmono : idealProdIdealDef k J m (fun j => if j = m - 1 then t else 0)
      = (idealAbsDef_12 k (m - 1) J) ^ t := by
    rw [prod_mem_of_ideal_lem_2]
    refine (Finset.prod_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp
  have hw : sumDef_118 m (fun j => if j = m - 1 then t else 0) = t := by
    rw [sum_mem_lem_1828]
    refine (Finset.sum_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp [h1]
  rw [← hmono]
  exact matrix_linear_le_of_ideal_lem_16 k J m t _ (le_of_eq hw.symm)

private theorem schemes_curves_eq_of_ideal_scheme_lem_354 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (c : ℕ → ℕ) (U : X.affineOpens) :
    (((List.range m).map (fun j => idealAbsDef_28 k p j I ^ (c j))).prod).ideal U =
      @idealProdIdealDef k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m c := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (J : X.IdealSheafData) (n : ℕ), (J ^ n).ideal U = (J.ideal U) ^ n := by
    intro J n
    exact congrFun (show (J ^ n).ideal = J.ideal ^ n by
      rw [Scheme.IdealSheafData.ideal_pow]) U
  have key : ((List.range m).map
        (fun j =>
          (@idealAbsDef_12 k _ Γ(X, U.1) _ (schemesCurvesDef_540 k p U.1) j (I.ideal U)) ^ c j)).prod
      = @idealProdIdealDef k _ Γ(X, U.1) _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m c :=
    prod_mem_lem_234 _ m
  simp only [schemes_curves_eq_of_ideal_scheme_lem_1046, deriv_coeff_nat_deg_le_lem_6, schemes_curves_eq_of_ideal_scheme_lem_632]
  exact key

private theorem ideal_eq_of_scheme_lem (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@IsIdealIdealLePred k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m s) =
        @IsIdealIdealLePred k _ _ _ (schemesCurvesDef_540 k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) m s := by
  intro U f
  let polynomial_rings_prop_of_matrix_det_lem_4 : Algebra k Γ(X, U.1) := schemesCurvesDef_540 k p U.1
  let h_step_hyp_62960 : Algebra k Γ(X, X.basicOpen f) := schemesCurvesDef_540 k p (X.basicOpen f)
  have hI : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have hd : ∀ j : ℕ,
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@idealAbsDef_12 k _ Γ(X, U.1) _ polynomial_rings_prop_of_matrix_det_lem_4 j (I.ideal U)) =
        @idealAbsDef_12 k _ Γ(X, X.basicOpen f) _ h_step_hyp_62960 j
          (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U)) := by
    intro j
    have h1 := (idealAbsDef_28 k p j I).map_ideal_basicOpen U f
    rw [schemes_curves_eq_of_ideal_scheme_lem_632, schemes_curves_eq_of_ideal_scheme_lem_632] at h1
    exact h1.trans (congrArg (@idealAbsDef_12 k _ Γ(X, X.basicOpen f) _ h_step_hyp_62960 j) hI.symm)
  have h2 := @ideal_eq_lem_66 k _ Γ(X, U.1) Γ(X, X.basicOpen f) _ _ polynomial_rings_prop_of_matrix_det_lem_4 h_step_hyp_62960
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) m s hd
  exact h2.trans (congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    @IsIdealIdealLePred k _ Γ(X, X.basicOpen f) _ h_step_hyp_62960 J m s) hI)

private noncomputable def idealIdealSchemeDef_26 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    X.IdealSheafData where
  ideal U := @IsIdealIdealLePred k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m s
  map_ideal_basicOpen := ideal_eq_of_scheme_lem k p I m s

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_776 (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) (U : X.affineOpens) :
    (idealIdealSchemeDef_10 k p I m s).ideal U =
      @IsIdealIdealLePred k _ _ _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m s := by
  refine le_antisymm ?_ ?_
  · have hle : idealIdealSchemeDef_10 k p I m s ≤ idealIdealSchemeDef_26 k p I m s := by
      rw [sum_le_of_ideal_scheme_lem]
      refine iSup_le fun c => ?_
      have key : ∀ V : X.affineOpens,
          (((List.range m).map (fun j => idealAbsDef_28 k p j I ^ (c.1 j))).prod).ideal V ≤
            (idealIdealSchemeDef_26 k p I m s).ideal V := by
        intro V
        rw [schemes_curves_eq_of_ideal_scheme_lem_354 k p I m c.1 V]
        exact @matrix_linear_le_of_ideal_lem_16 k _ Γ(X, V.1) _ (schemesCurvesDef_540 k p V.1)
          (I.ideal V) m s c.1 c.2
      exact key
    exact hle U
  · refine (@matrix_linear_le_of_ideal_lem_44 k _ Γ(X, U.1) _ (schemesCurvesDef_540 k p U.1)
      (I.ideal U) m s _).mpr ?_
    intro c hc
    rw [← schemes_curves_eq_of_ideal_scheme_lem_354 k p I m c U]
    have hmono : ((List.range m).map (fun j => idealAbsDef_28 k p j I ^ (c j))).prod ≤
        idealIdealSchemeDef_10 k p I m s := by
      rw [sum_le_of_ideal_scheme_lem]
      exact le_iSup (fun d : {d : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * d j} =>
        ((List.range m).map (fun j => idealAbsDef_28 k p j I ^ (d.1 j))).prod) ⟨c, hc⟩
    exact hmono U

private theorem schemes_curves_le_of_ideal_scheme_lem_44 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (idealAbsDef_28 k p (m - 1) I) ^ t ≤ idealIdealSchemeDef_10 k p I m t := by
  have h : ∀ U : X.affineOpens,
      ((idealAbsDef_28 k p (m - 1) I) ^ t).ideal U ≤ (idealIdealSchemeDef_10 k p I m t).ideal U := by
    intro U
    have deriv_coeff_nat_deg_le_lem_6 : ((idealAbsDef_28 k p (m - 1) I) ^ t).ideal U
        = ((idealAbsDef_28 k p (m - 1) I).ideal U) ^ t :=
      congrFun (show ((idealAbsDef_28 k p (m - 1) I) ^ t).ideal
          = (idealAbsDef_28 k p (m - 1) I).ideal ^ t by
        rw [Scheme.IdealSheafData.ideal_pow]) U
    rw [deriv_coeff_nat_deg_le_lem_6, schemes_curves_eq_of_ideal_scheme_lem_632, schemes_curves_eq_of_ideal_scheme_lem_776]
    exact @schemes_curves_le_of_ideal_lem_76 k _ Γ(X, U.1) _ (schemesCurvesDef_540 k p U.1)
      (I.ideal U) m hm t
  exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_990 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    idealIdealSchemeDef_10 k p I m 1 = idealAbsDef_28 k p (m - 1) I := by
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (idealIdealSchemeDef_10 k p I m 1).ideal U ≤ (idealAbsDef_28 k p (m - 1) I).ideal U := by
      intro U
      rw [schemes_curves_eq_of_ideal_scheme_lem_776, schemes_curves_eq_of_ideal_scheme_lem_632]
      exact @matrix_linear_le_of_ideal_lem_58 k _ Γ(X, U.1) _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m hm
    exact h
  · have h := schemes_curves_le_of_ideal_scheme_lem_44 k p I m hm 1
    rwa [pow_one] at h

theorem schemes_curves_le_lem_320 : IdealSchemeStruct24.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m (s + 1))).ideal U ≤
          (idealIdealSchemeDef_10 k p I m s).ideal U := by
      intro U
      rw [schemes_curves_eq_of_ideal_scheme_lem_344, schemes_curves_eq_of_ideal_scheme_lem_776, schemes_curves_eq_of_ideal_scheme_lem_776]
      exact @matrix_linear_le_of_ideal_lem_6 k _ Γ(X, U.1) _ (schemesCurvesDef_540 k p U.1)
        (I.ideal U) m s
    exact h
  · rw [schemes_curves_le_of_ideal_scheme_lem_28]
    intro x
    have h_step_hyp_30152 : idealIdealDef_62 I x ≤ (m : ℕ∞) := hmax.schemes_curves_prop_of_ideal_scheme_lem_544 x
    rcases eq_or_lt_of_le h_step_hyp_30152 with heq | hlt
    · obtain ⟨U, hU, hxU, n, c, j, matrix_eq_lem_588, -⟩ := ideal_exists_lem_42 k p I hm x heq
      have h_step_hyp_46074 : c.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩ :=
        (schemes_curves_iff_of_ideal_lem_32 k p I m hU c j).mp matrix_eq_lem_588
      rw [schemes_curves_eq_of_ideal_lem_406] at h_step_hyp_46074
      have hle : @IsIdealIdealLePred k _ Γ(X, U) _ (schemesCurvesDef_540 k p U) (I.ideal ⟨U, hU⟩) m s ≤
          @idealIdealDef_28 k _ Γ(X, U) _ (schemesCurvesDef_540 k p U)
            (@IsIdealIdealLePred k _ Γ(X, U) _ (schemesCurvesDef_540 k p U)
              (I.ideal ⟨U, hU⟩) m (s + 1)) := by
        let polynomial_rings_prop_of_matrix_det_lem_4 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
        let polynomial_rings_prop_of_mvpoly_poly_lem_538 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
        have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.mvpoly_poly_prop_lem
        have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
          c.mvpoly_poly_prop_lem_322 hU
        let h_step_hyp_12130 : Algebra ℚ Γ(X, U) :=
          RingHom.toAlgebra ((algebraMap k Γ(X, U)).comp (algebraMap ℚ k))
        have hδ : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)
            (c.artinGaloisDef_50 j) = 1 := by
          rw [← SchemesCurvesNs632.schemes_curves_eq_lem_2532 c j]
          exact SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin n)) Γ(X, U)
            (ULift.up j)
        exact matrix_linear_le_of_ideal_lem_30 k (I.ideal ⟨U, hU⟩) m hm h_step_hyp_46074
          (SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)) hδ s
      rw [ideal_eq_lem_140 (idealIdealSchemeDef_10 k p I m s) x ⟨U, hU⟩ hxU,
        ideal_eq_lem_140 (idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m (s + 1))) x ⟨U, hU⟩ hxU]
      refine Ideal.map_mono ?_
      simp only [schemes_curves_eq_of_ideal_scheme_lem_776, schemes_curves_eq_of_ideal_scheme_lem_344]
      exact hle
    · have h_step_hyp_55466 : x ∉ (idealAbsDef_28 k p (m - 1) I).support := by
        intro hc
        have hmem : x ∈ IsIdealAbsIdealIffPred2 I m := by
          rw [← supp_eq_of_ideal_scheme_lem_4 k p I hm]
          exact hc
        exact absurd ((schemes_curves_iff_of_ideal_lem_38 I m x).mp hmem) (not_le.mpr hlt)
      have htop : IsIdealPrimeAbsExistsPred4 (idealAbsDef_28 k p (m - 1) I) x = ⊤ :=
        not_not.mp fun hne2 => h_step_hyp_55466 ((supp_iff_of_ideal_lem_14 _ x).mpr hne2)
      have h1 : IsIdealPrimeAbsExistsPred4 ((idealAbsDef_28 k p (m - 1) I) ^ (s + 1)) x = ⊤ := by
        rw [schemes_curves_eq_of_ideal_lem_284, htop, ← Ideal.one_eq_top, one_pow]
      have h2 : IsIdealPrimeAbsExistsPred4 (idealIdealSchemeDef_10 k p I m (s + 1)) x ≤
          IsIdealPrimeAbsExistsPred4 (idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m (s + 1))) x :=
        schemes_curves_le_of_ideal_lem_36 (schemes_curves_le_of_ideal_scheme_lem_186 k p (idealIdealSchemeDef_10 k p I m (s + 1))) x
      have h3 : (⊤ : Ideal _) ≤
          IsIdealPrimeAbsExistsPred4 (idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m (s + 1))) x := by
        rw [← h1]
        exact le_trans
          (schemes_curves_le_of_ideal_lem_36 (schemes_curves_le_of_ideal_scheme_lem_44 k p I m hm (s + 1)) x) h2
      exact le_trans le_top h3

theorem schemes_curves_eq_lem_2986 : IdealSchemeStruct2.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s hs
  have h3 : ∀ t : ℕ, idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m (t + 1)) = idealIdealSchemeDef_10 k p I m t :=
    schemes_curves_le_lem_320 k X p I m hm hmax
  have step : ∀ j t : ℕ, j ≤ t →
      idealAbsDef_28 k p j (idealIdealSchemeDef_10 k p I m t) = idealIdealSchemeDef_10 k p I m (t - j) := by
    intro j
    induction j with
    | zero =>
        intro t _
        rw [schemes_curves_eq_of_ideal_scheme_lem_36, Nat.sub_zero]
    | succ n ih =>
        intro t ht
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hn : n ≤ t' := by omega
        have he : t' + 1 - (n + 1) = t' - n := by omega
        rw [he, schemes_curves_eq_of_ideal_scheme_lem_680 k p n 1 (idealIdealSchemeDef_10 k p I m (t' + 1)),
          schemes_curves_eq_of_ideal_scheme_lem_162, h3 t', ih t' hn]
  have core_arithmetic_exists_lem_630 := step (s - 1) s (by omega)
  have matrix_linear_eq_lem_6442 : s - (s - 1) = 1 := by omega
  rw [core_arithmetic_exists_lem_630, matrix_linear_eq_lem_6442, schemes_curves_eq_of_ideal_scheme_lem_990 k p I m hm]

theorem schemes_curves_prop_lem_1446 :
    IdealSchemeStruct26.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s hs
  have key : ∀ U : X.affineOpens,
      ((idealAbsDef_28 k p (s - 1) (idealIdealSchemeDef_10 k p I m s)) *
          idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m s)).ideal U ≤
        (idealIdealSchemeDef_10 k p I m s).ideal U := by
    intro U
    have hmul : ((idealAbsDef_28 k p (s - 1) (idealIdealSchemeDef_10 k p I m s)) *
          idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m s)).ideal U =
        (idealAbsDef_28 k p (s - 1) (idealIdealSchemeDef_10 k p I m s)).ideal U *
          (idealIdealSchemeDef_22 k p (idealIdealSchemeDef_10 k p I m s)).ideal U := by
      simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    rw [hmul, schemes_curves_eq_of_ideal_scheme_lem_632, schemes_curves_eq_of_ideal_scheme_lem_344, schemes_curves_eq_of_ideal_scheme_lem_776]
    exact @matrix_linear_le_of_ideal_lem_66 k _ Γ(X, U.1) _ (schemesCurvesDef_540 k p U.1) (I.ideal U) m s hs
  exact key

end SchemesCurvesNs936
