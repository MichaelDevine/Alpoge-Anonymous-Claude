import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyStruct218
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.MatrixLinear.SchemesCurvesNs936MatrixLinear1246
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

theorem supp_subset_of_ideal_scheme_lem_20 {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (h : I ≤ Z ^ m) : (Z.support : Set X) ⊆ IsIdealAbsIdealIffPred2 I m := by
  intro x hx
  rw [ideal_iff_lem_34]
  have h1 : IsIdealPrimeAbsExistsPred4 I x ≤ IsIdealPrimeAbsExistsPred4 (Z ^ m) x := schemes_curves_le_of_ideal_lem_36 h x
  rw [schemes_curves_eq_of_ideal_lem_284] at h1
  refine h1.trans (Ideal.pow_right_mono ?_ m)
  exact (ideal_supp_iff_lem Z x).mp hx

private theorem ideal_supp_iff_of_scheme_lem_2 {X : Scheme.{u}} (I : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  rw [ideal_supp_iff_lem, ideal_eq_lem_140 I (x : X) ⟨U, hU⟩ x.2]
  constructor
  · intro hle y hy
    have h2 : (X.presheaf.germ U (x : X) x.2).hom y ∈
        IsLocalRing.maximalIdeal ↑(X.presheaf.stalk (x : X)) := hle (Ideal.mem_map_of_mem _ hy)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mp h2
  · intro hle
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal y).mpr (hle hy)

private theorem ideal_mem_of_prime_scheme_lem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) : ∃ x : U, hU.primeIdealOf x = q := by
  have hmem : hU.fromSpec.base q ∈ U := by
    have h1 : hU.fromSpec.base q ∈ Set.range hU.fromSpec.base := ⟨q, rfl⟩
    rw [hU.range_fromSpec] at h1
    exact h1
  refine ⟨⟨hU.fromSpec.base q, hmem⟩, ?_⟩
  have hinj : Function.Injective hU.fromSpec.base := hU.fromSpec.isOpenEmbedding.injective
  apply hinj
  exact hU.fromSpec_primeIdealOf ⟨hU.fromSpec.base q, hmem⟩

private theorem ideal_prop_of_scheme_lem_16 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (g : Γ(X, U)) (x : U) (hxg : (x : X) ∈ X.basicOpen g) :
    g ∉ (hU.primeIdealOf x).asIdeal := by
  have := hU.isLocalization_stalk x
  have hunit : IsUnit ((X.presheaf.germ U (x : X) x.2).hom g) :=
    (X.mem_basicOpen g (x : X) x.2).mp hxg
  intro hmem
  have h2 := (IsLocalization.AtPrime.to_map_mem_maximal_iff
    (X.presheaf.stalk (x : X)) (hU.primeIdealOf x).asIdeal g).mpr hmem
  exact (IsLocalRing.mem_maximalIdeal _).mp h2 hunit

private theorem schemes_curves_le_of_ideal_supp_lem_12 {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (Z J : X.IdealSheafData) (h_integral_hyp_2 : (Z.ideal ⟨U, hU⟩).IsRadical)
    (hsupp : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ J.support) :
    J.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
  have h_eq_hyp_2980 : (Z.ideal ⟨U, hU⟩).radical = Z.ideal ⟨U, hU⟩ := h_integral_hyp_2.radical
  rw [← h_eq_hyp_2980, Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro q ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩
  obtain ⟨x, hxq⟩ := ideal_mem_of_prime_scheme_lem hU ⟨q, norm_le_lem_540⟩
  have h_ideal_prime_eq_hyp_6 : (hU.primeIdealOf x).asIdeal = q := congrArg PrimeSpectrum.asIdeal hxq
  have h_step_hyp_54742 : (x : X) ∈ Z.support := by
    refine (ideal_supp_iff_of_scheme_lem_2 Z hU x).mpr ?_
    rw [h_ideal_prime_eq_hyp_6]
    exact polynomial_rings_eq_lem_774
  have hxJ := hsupp (x : X) h_step_hyp_54742 x.2
  have hfin := (ideal_supp_iff_of_scheme_lem_2 J hU x).mp hxJ
  rw [h_ideal_prime_eq_hyp_6] at hfin
  exact hfin

private theorem schemes_curves_eq_of_ideal_supp_lem_14 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (W : X.affineOpens) (hW : ∀ y : X, y ∈ W.1 → y ∉ Z.support) : Z.ideal W = ⊤ := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ coeff_ne_zero_of_val_lem
  have : P.IsPrime := hP.isPrime
  obtain ⟨x, hxq⟩ := ideal_mem_of_prime_scheme_lem W.2 ⟨P, hP.isPrime⟩
  have h_ideal_prime_eq_hyp_6 : (W.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
  refine hW (x : X) x.2 ?_
  refine (ideal_supp_iff_of_scheme_lem_2 Z W.2 x).mpr ?_
  rw [h_ideal_prime_eq_hyp_6]
  exact hle

private theorem schemes_curves_le_of_ideal_scheme_lem_98 {X : Scheme.{u}} (Z I : X.IdealSheafData) (m : ℕ)
    (hloc : ∀ (V : X.affineOpens) (x : X), x ∈ V.1 →
      ∃ g : Γ(X, V.1), x ∈ X.basicOpen g ∧
        I.ideal (X.affineBasicOpen g) ≤ Z.ideal (X.affineBasicOpen g) ^ m) :
    I ≤ Z ^ m := by
  have key : ∀ V : X.affineOpens, I.ideal V ≤ (Z ^ m).ideal V := by
    intro V
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    intro a ha
    by_contra hcon
    have hcol : ((Z.ideal V) ^ m).colon (Ideal.span {a}) ≠ ⊤ := by
      intro htop
      have h1 : (1 : Γ(X, V.1)) ∈ ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
        rw [htop]; exact Submodule.mem_top
      have h2 := Submodule.mem_colon.mp h1 a (Ideal.mem_span_singleton_self a)
      rw [smul_eq_mul, one_mul] at h2
      exact hcon h2
    obtain ⟨P, hP, h_abs_le_hyp_186⟩ := Ideal.exists_le_maximal _ hcol
    have : P.IsPrime := hP.isPrime
    obtain ⟨x, hxq⟩ := ideal_mem_of_prime_scheme_lem V.2 ⟨P, hP.isPrime⟩
    have h_ideal_prime_eq_hyp_6 : (V.2.primeIdealOf x).asIdeal = P := congrArg PrimeSpectrum.asIdeal hxq
    obtain ⟨g, hxg, h_step_hyp_3412⟩ := hloc V (x : X) x.2
    have h_step_hyp_13988 : g ∉ P := by
      have hg := ideal_prop_of_scheme_lem_16 V.2 g x hxg
      rw [h_ideal_prime_eq_hyp_6] at hg
      exact hg
    let _ : Algebra Γ(X, V.1) Γ(X, X.basicOpen g) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
    have : IsLocalization.Away g Γ(X, X.basicOpen g) := V.2.isLocalization_basicOpen g
    have hI : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (I.ideal V) =
        I.ideal (X.affineBasicOpen g) := I.map_ideal_basicOpen V g
    have IsConvexMeasureExistsPred82 : Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) (Z.ideal V) =
        Z.ideal (X.affineBasicOpen g) := Z.map_ideal_basicOpen V g
    have hmem : (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) a ∈
        Ideal.map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen g)) ((Z.ideal V) ^ m) := by
      rw [Ideal.map_pow, IsConvexMeasureExistsPred82]
      exact h_step_hyp_3412 (hI ▸ Ideal.mem_map_of_mem _ ha)
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)] at hmem
    obtain ⟨⟨matrix_det_ne_zero_of_lin_indep_lem_4, matrix_linear_le_lem_2338⟩, heq⟩ := hmem
    rw [← map_mul] at heq
    obtain ⟨tm, hct⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g)
      Γ(X, X.basicOpen g)).mp heq
    have h_step_hyp_38104 : ((tm : Γ(X, V.1)) * (matrix_linear_le_lem_2338 : Γ(X, V.1))) * a ∈ (Z.ideal V) ^ m := by
      have h3 : ((tm : Γ(X, V.1)) * (matrix_linear_le_lem_2338 : Γ(X, V.1))) * a
          = (tm : Γ(X, V.1)) * (a * (matrix_linear_le_lem_2338 : Γ(X, V.1))) := by ring
      rw [h3, hct]
      exact Ideal.mul_mem_left _ _ matrix_det_ne_zero_of_lin_indep_lem_4.2
    have h_mem_hyp_548 : ((tm : Γ(X, V.1)) * (matrix_linear_le_lem_2338 : Γ(X, V.1))) ∈
        ((Z.ideal V) ^ m).colon (Ideal.span {a}) := by
      refine Submodule.mem_colon.mpr ?_
      intro q hq
      obtain ⟨cc, rfl⟩ := Ideal.mem_span_singleton'.mp hq
      have h4 : ((tm : Γ(X, V.1)) * (matrix_linear_le_lem_2338 : Γ(X, V.1))) • (cc * a)
          = cc * (((tm : Γ(X, V.1)) * (matrix_linear_le_lem_2338 : Γ(X, V.1))) * a) := by
        rw [smul_eq_mul]; ring
      rw [h4]
      exact Ideal.mul_mem_left _ _ h_step_hyp_38104
    obtain ⟨i, hi⟩ := tm.2
    obtain ⟨j, hj⟩ := matrix_linear_le_lem_2338.2
    have primeSpectrumIdealPrimeDef : (tm : Γ(X, V.1)) * (matrix_linear_le_lem_2338 : Γ(X, V.1)) = g ^ (i + j) := by
      rw [← hi, ← hj, pow_add]
    have h_step_hyp_8946 : g ^ (i + j) ∈ P := primeSpectrumIdealPrimeDef ▸ h_abs_le_hyp_186 h_mem_hyp_548
    exact h_step_hyp_13988 (hP.isPrime.mem_of_pow_mem _ h_step_hyp_8946)
  exact key

private theorem schemes_curves_prop_lem_1462 (k : Type*) [Field k] [CharZero k]
    (R : Type*) [CommRing R] [Algebra k R] {r : ℕ} (hr : 1 ≤ r) : IsUnit ((r : ℕ) : R) := by
  have h0 : ((r : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((r : ℕ) : R) = algebraMap k R ((r : ℕ) : k) := (map_natCast (algebraMap k R) r).symm
  rw [h1]
  exact IsUnit.map (algebraMap k R) (IsUnit.mk0 ((r : ℕ) : k) h0)

theorem schemes_curves_prop_of_ideal_scheme_lem_324 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : SchemesCurvesNs632 p U n) (Z : X.IdealSheafData) (S : Finset (Fin n))
    (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) :
    (Z.ideal ⟨U, hU⟩).IsRadical := by
  classical
  have mvpoly_poly_coeff_eq_lem_106 : Ideal.map c.idealDef_158 (mvpolyPolyIdealDef_56 k n S) = Z.ideal ⟨U, hU⟩ :=
    c.ideal_eq_lem_350 hU Z S h
  have hg := ideal_prop_of_mvpoly_poly_lem k n S c.idealDef_158 (c.schemes_curves_prop_lem_92 hU)
    (Z.ideal ⟨U, hU⟩) mvpoly_poly_coeff_eq_lem_106.symm
  let _ : Algebra (MvpolyPolyStruct218 k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
    RingHom.toAlgebra
      (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.idealDef_158).comp (mvpolyPolyCardDef_8 k n S).toRingHom)
  have : Algebra.Etale (MvpolyPolyStruct218 k (n - S.card)) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := hg
  have h_step_hyp_26672 : IsReduced (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) := by
    refine isReduced_ofLocalizationMaximal _ ?_
    intro q hq
    have : q.IsPrime := hq.isPrime
    have := prime_prop_of_ideal_lem_14 k (n - S.card)
      (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) q
    have : IsDomain (Localization.AtPrime q) := inferInstance
    exact ⟨fun x hx => hx.eq_zero⟩
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr h_step_hyp_26672

theorem schemes_curves_le_of_ideal_supp_lem_10 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : SchemesCurvesNs632 p U n) (Z : X.IdealSheafData)
    (S : Finset (Fin n)) (h : idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S) (m : ℕ)
    (I : X.IdealSheafData)
    (h_step_hyp_30152 : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ IsIdealAbsIdealIffPred2 I m) :
    I.ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ ^ m := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  let h_step_hyp_14632 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let polynomial_rings_prop_of_mvpoly_poly_lem_538 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have h_finrank_hyp_4 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.mvpoly_poly_prop_lem
  have h_step_hyp_25072 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem_322 hU
  let xs : {i : Fin n // i ∈ S} → Γ(X, U) := fun i => c.artinGaloisDef_50 i.1
  let CoreArithmeticNs3580 : {i : Fin n // i ∈ S} → Derivation k Γ(X, U) Γ(X, U) :=
    fun i => SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1)
  have hD : ∀ i j : {i : Fin n // i ∈ S}, CoreArithmeticNs3580 i (xs j) = if i = j then 1 else 0 := by
    intro i j
    show (SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up i.1))
        (c.artinGaloisDef_50 j.1) = if i = j then 1 else 0
    rw [← c.schemes_curves_eq_lem_2532 j.1, SchemesCurvesNs228.schemes_curves_eq_lem_1696]
    have hiff : (ULift.up.{u} i.1 = ULift.up.{u} j.1) ↔ i = j := by
      constructor
      · intro hh
        exact Subtype.ext (congrArg ULift.down hh)
      · intro hh
        rw [hh]
    by_cases hij : i = j
    · rw [if_pos (hiff.mpr hij), if_pos hij]
    · rw [if_neg (fun hh => hij (hiff.mp hh)), if_neg hij]
  have hrange : Set.range xs = c.artinGaloisDef_50 '' (S : Set (Fin n)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  have h_mem_hyp_2074 : Ideal.span (Set.range xs) = Z.ideal ⟨U, hU⟩ := by
    rw [hrange, c.ideal_eq_lem_158 hU Z S h]
  have hunit : ∀ r : ℕ, 1 ≤ r → IsUnit ((r : ℕ) : Γ(X, U)) := by
    intro r hr
    exact schemes_curves_prop_lem_1462 k Γ(X, U) hr
  have hbase : idealAbsDef_12 k (m - 1) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ := by
    have h1 : (idealAbsDef_28 k p (m - 1) I).ideal ⟨U, hU⟩ ≤ Z.ideal ⟨U, hU⟩ := by
      refine schemes_curves_le_of_ideal_supp_lem_12 hU Z (idealAbsDef_28 k p (m - 1) I)
        (schemes_curves_prop_of_ideal_scheme_lem_324 p hU c Z S h) ?_
      intro y hy hyU
      have h2 : ((idealAbsDef_28 k p (m - 1) I).support : Set X) = IsIdealAbsIdealIffPred2 I m :=
        supp_eq_of_ideal_scheme_lem_4 k p I hm
      have h3 : y ∈ IsIdealAbsIdealIffPred2 I m := h_step_hyp_30152 y hy hyU
      rw [← h2] at h3
      exact h3
    calc idealAbsDef_12 k (m - 1) (I.ideal ⟨U, hU⟩)
        = (idealAbsDef_28 k p (m - 1) I).ideal ⟨U, hU⟩ :=
          (schemes_curves_eq_of_ideal_scheme_lem_632 k p (m - 1) I ⟨U, hU⟩).symm
      _ ≤ Z.ideal ⟨U, hU⟩ := h1
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      idealAbsDef_12 k (m - j) (I.ideal ⟨U, hU⟩) ≤ Z.ideal ⟨U, hU⟩ ^ j := by
    intro j
    induction j with
    | zero => intro hj; exact absurd hj (by omega)
    | succ j ih =>
      intro _ hjm
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        simpa using hbase
      · intro f hf
        have h_mem_hyp_2744 : f ∈ idealAbsDef_12 k (m - j) (I.ideal ⟨U, hU⟩) :=
          schemes_curves_le_of_ideal_lem_128 k (show m - (j + 1) ≤ m - j by omega) _ hf
        have h_mem_hyp_3396 : f ∈ Z.ideal ⟨U, hU⟩ ^ j := ih hj0 (by omega) h_mem_hyp_2744
        have artin_galois_eq_lem_6832 : ∀ i : {i : Fin n // i ∈ S}, (CoreArithmeticNs3580 i) f ∈ Z.ideal ⟨U, hU⟩ ^ j := by
          intro i
          refine ih hj0 (by omega) ?_
          have h4 : (CoreArithmeticNs3580 i) f ∈ idealIdealDef_28 k (idealAbsDef_12 k (m - (j + 1)) (I.ideal ⟨U, hU⟩)) :=
            schemes_curves_mem_of_ideal_lem_52 k _ (CoreArithmeticNs3580 i) hf
          rw [← schemes_curves_eq_of_ideal_lem_148] at h4
          exact schemes_curves_le_of_ideal_lem_128 k (show m - (j + 1) + 1 ≤ m - j by omega) _ h4
        have hf' : f ∈ Ideal.span (Set.range xs) ^ j := by rw [h_mem_hyp_2074]; exact h_mem_hyp_3396
        have h_diff_hyp_66 : ∀ i : {i : Fin n // i ∈ S}, (CoreArithmeticNs3580 i) f ∈ Ideal.span (Set.range xs) ^ j := by
          intro i
          rw [h_mem_hyp_2074]
          exact artin_galois_eq_lem_6832 i
        have hres := ideal_mem_lem_204 k xs CoreArithmeticNs3580 hD (hunit j hj0) hf' h_diff_hyp_66
        rw [h_mem_hyp_2074] at hres
        exact hres
  have hfin := key m hm le_rfl
  rw [Nat.sub_self, schemes_curves_eq_of_ideal_lem_372] at hfin
  exact hfin

theorem schemes_curves_le_of_ideal_supp_lem_14 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (m : ℕ)
    (h_step_hyp_260 : ∀ x : X, x ∈ Z.support →
      ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n) (S : Finset (Fin n)),
        idealSchemeIdealDef_4 Z U = c.mvpolyPolyIdealDef_54 S)
    (h_step_hyp_30152 : (Z.support : Set X) ⊆ IsIdealAbsIdealIffPred2 I m) :
    I ≤ Z ^ m := by
  refine schemes_curves_le_of_ideal_scheme_lem_98 Z I m ?_
  intro V x hx
  by_cases h_step_hyp_54742 : x ∈ Z.support
  · obtain ⟨U, hxU, n, c, S, hS⟩ := h_step_hyp_260 x h_step_hyp_54742
    obtain ⟨g, hgU, hxg⟩ := V.2.exists_basicOpen_le (⟨x, hxU⟩ : U) hx
    refine ⟨g, hxg, ?_⟩
    have h_step_hyp_50912 : IsAffineOpen (X.basicOpen g) := V.2.basicOpen g
    have h_step_hyp_22708 : idealSchemeIdealDef_4 Z (X.basicOpen g) = (c.core_arithmetic_prop_of_inj_lem hgU).mvpolyPolyIdealDef_54 S :=
      schemes_curves_eq_of_ideal_lem_314 hgU c Z S hS
    exact schemes_curves_le_of_ideal_supp_lem_10 p h_step_hyp_50912 (c.core_arithmetic_prop_of_inj_lem hgU) Z S h_step_hyp_22708 m I
      (fun y hy _ => h_step_hyp_30152 hy)
  · have h_step_hyp_45334 : IsOpen ((Z.support : Set X)ᶜ) := Z.support.2.isOpen_compl
    have h_mem_hyp_2324 : x ∈ (⟨(Z.support : Set X)ᶜ, h_step_hyp_45334⟩ : X.Opens) := h_step_hyp_54742
    obtain ⟨g, h_step_hyp_34110, hxg⟩ :=
      V.2.exists_basicOpen_le (⟨x, h_mem_hyp_2324⟩ : (⟨(Z.support : Set X)ᶜ, h_step_hyp_45334⟩ : X.Opens)) hx
    refine ⟨g, hxg, ?_⟩
    have htop : Z.ideal (X.affineBasicOpen g) = ⊤ := by
      refine schemes_curves_eq_of_ideal_supp_lem_14 Z (X.affineBasicOpen g) ?_
      intro y hy
      have hy' : y ∈ X.basicOpen g := hy
      exact h_step_hyp_34110 hy'
    rw [htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]
    exact le_top

theorem schemes_curves_le_of_ideal_supp_lem_8 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : SchemesCurvesBaseNs2 p Z E) (m : ℕ)
    (h_step_hyp_30152 : (Z.support : Set X) ⊆ IsIdealAbsIdealIffPred2 I m) :
    I ≤ Z ^ m := by
  refine schemes_curves_le_of_ideal_supp_lem_14 p Z I m ?_ h_step_hyp_30152
  unfold SchemesCurvesBaseNs2 at hE
  intro x hx
  obtain ⟨U, hxU, n, c, _, S, _, _, _, IsConvexMeasureExistsPred82⟩ := hE x hx
  exact ⟨U, hxU, n, c, S, IsConvexMeasureExistsPred82⟩

theorem supp_iff_of_ideal_scheme_lem_24 {X : Scheme.{u}} {k : Type u} [Field k] [CharZero k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z I : X.IdealSheafData)
    (E : List X.IdealSheafData) (hE : SchemesCurvesBaseNs2 p Z E) (m : ℕ) :
    I ≤ Z ^ m ↔ (Z.support : Set X) ⊆ IsIdealAbsIdealIffPred2 I m :=
  ⟨fun h => supp_subset_of_ideal_scheme_lem_20 Z I m h,
   fun h => schemes_curves_le_of_ideal_supp_lem_8 p Z I E hE m h⟩

end SchemesCurvesNs936
