import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CombinatoricsIdealIdeal14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_iff_of_scheme_lem_2 {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {x : ↥X} (hx : x ∈ V) (f : Γ(X, V)) :
    x ∈ X.basicOpen f ↔ f ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (hV.primeIdealOf ⟨x, hx⟩) ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen f ↔ x ∈ X.basicOpen f := by
    show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f ↔ _
    rw [h1]
  rw [← h2, hV.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen f _

private theorem ideal_supp_iff_of_scheme_lem_8 {X : Scheme.{u}} (I : X.IdealSheafData) {V : X.Opens}
    (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hfP
    exact h f hf ((ideal_iff_of_scheme_lem_2 hV hx f).mpr hfP)
  · intro h f hf hb
    exact (ideal_iff_of_scheme_lem_2 hV hx f).mp hb (h (SetLike.mem_coe.mp hf))

private theorem schemes_curves_mem_of_ideal_lem_96 {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I) :
    ∀ (n : ℕ) (u : R), u * g ^ n ∈ I → u ∈ I := by
  intro n
  induction n with
  | zero =>
      intro u h
      simpa using h
  | succ n ih =>
      intro u h
      refine ih u (hnzd _ ?_)
      have e : g * (u * g ^ n) = u * g ^ (n + 1) := by ring
      rw [e]
      exact h

private theorem ideal_prime_le_lem_4 {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I)
    (P : Ideal R) (hP : P.IsPrime) (hIP : I ≤ P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ g ∉ Q := by
  classical
  have h1P : (1 : R) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  let M : Submonoid R :=
    { carrier := {x : R | ∃ (u : R) (n : ℕ), u ∉ P ∧ x = u * g ^ n}
      mul_mem' := by
        rintro x y ⟨u, n, hu, rfl⟩ ⟨v, l, core_arithmetic_eq_lem_15176, rfl⟩
        refine ⟨u * v, n + l, ?_, by ring⟩
        intro h
        rcases hP.mem_or_mem h with h' | h'
        · exact hu h'
        · exact core_arithmetic_eq_lem_15176 h'
      one_mem' := ⟨1, 0, h1P, by ring⟩ }
  have hdisj : Disjoint (I : Set R) (M : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨u, n, hu, rfl⟩
    exact hu (hIP (schemes_curves_mem_of_ideal_lem_96 I g hnzd n u hxI))
  obtain ⟨Q, hQ, hIQ, h_le_hyp_2852⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  refine ⟨Q, hQ, hIQ, ?_, ?_⟩
  · intro x hx
    by_contra hxP
    exact Set.disjoint_left.mp h_le_hyp_2852 hx ⟨x, 0, hxP, by ring⟩
  · intro hg
    exact Set.disjoint_left.mp h_le_hyp_2852 hg ⟨1, 1, h1P, by ring⟩

private theorem ideal_mem_lem_246 {P A : Type u} [CommRing P] [CommRing A]
    {f : P →+* A} (hf : f.Etale) (I : Ideal P) (w : P)
    (hw : ∀ a b : P ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    ideal_prop_lem_28 hf I
  let _ : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have : Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I) := hg
  have : Module.Flat (P ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = (0 : A ⧸ Ideal.map f I) := by
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    exact hy
  have h_step_hyp_6936 : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have hreg : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := h_step_hyp_6936.of_flat
  have witt_subspace_eq_zero_lem_174 : (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    refine hreg ?_
    show ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = ((Ideal.Quotient.mk I) w) • (0 : A ⧸ Ideal.map f I)
    rw [smul_zero]
    exact polynomial_rings_eq_of_mvpoly_poly_lem_560
  exact Ideal.Quotient.eq_zero_iff_mem.mp witt_subspace_eq_zero_lem_174

private theorem schemes_curves_mem_of_mvpoly_poly_lem_14 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) {s : Fin m} (hs : s ∉ S) (r : MvPolynomial (ULift.{u} (Fin m)) k)
    (h : MvPolynomial.X (ULift.up.{u} s) * r ∈ mvpolyPolyIdealDef_56 k m S) :
    r ∈ mvpolyPolyIdealDef_56 k m S := by
  classical
  obtain ⟨ψ, h_step_hyp_14316, h_step_hyp_46422⟩ :
      ∃ ψ : MvPolynomial (ULift.{u} (Fin m)) k →+* MvPolynomial (ULift.{u} (Fin m)) k,
        (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        (∀ j : Fin m, ψ (MvPolynomial.X (ULift.up.{u} j))
          = if j ∈ S then 0 else MvPolynomial.X (ULift.up.{u} j)) := by
    refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : ULift.{u} (Fin m) =>
        if i.down ∈ S then (0 : MvPolynomial (ULift.{u} (Fin m)) k)
        else MvPolynomial.X i), ?_, ?_⟩
    · intro a
      simp
    · intro j
      simp
  have det_exists_lem_30 : mvpolyPolyIdealDef_56 k m S ≤ RingHom.ker ψ := by
    rw [mvpoly_poly_ideal_eq_lem_28, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hz : ψ (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
      rw [h_step_hyp_46422 j]
      exact if_pos (Finset.mem_coe.mp hj)
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr hz)
  have key : (Ideal.Quotient.mk (mvpolyPolyIdealDef_56 k m S)).comp ψ
      = Ideal.Quotient.mk (mvpolyPolyIdealDef_56 k m S) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, h_step_hyp_14316]
    · intro i
      obtain ⟨j⟩ := i
      rw [RingHom.comp_apply, h_step_hyp_46422 j]
      by_cases hi : j ∈ S
      · rw [if_pos hi, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (mvpoly_poly_mem_lem_160 k m S hi)).symm
      · rw [if_neg hi]
  have h0 : ψ (MvPolynomial.X (ULift.up.{u} s) * r) = 0 :=
    RingHom.mem_ker.mp (det_exists_lem_30 h)
  rw [map_mul, h_step_hyp_46422 s, if_neg hs] at h0
  have h_mem_hyp_3608 : (MvPolynomial.X (ULift.up.{u} s) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have h_step_hyp_11716 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 h_mem_hyp_3608
    · exact h1
  have hfin := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, h_step_hyp_11716, map_zero] at hfin
  exact Ideal.Quotient.eq_zero_iff_mem.mp hfin.symm

private theorem schemes_curves_prop_of_ideal_supp_lem_108 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : SchemesCurvesNs632 p V m) (Z D : X.IdealSheafData) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∉ S) (IsConvexMeasureExistsPred82 : idealSchemeIdealDef_4 Z V = c.mvpolyPolyIdealDef_54 S)
    (hD : idealSchemeIdealDef_4 D V = c.mvpolyPolyIdealDef_54 {s})
    (ξ : ↥X) (h_mem_hyp_2106 : ξ ∈ V) (h_mem_hyp_1574 : ξ ∈ Z.support) (h_supp_mem_hyp_16 : ξ ∈ D.support)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ η : ↥X, η ∈ Z.support → ξ ∈ closure ({η} : Set ↥X) → η ∈ D.support) : False := by
  classical
  have h_step_hyp_5958 : Ideal.map c.idealDef_158 (mvpolyPolyIdealDef_56 k m S) = Z.ideal ⟨V, hV⟩ :=
    c.ideal_eq_lem_350 hV Z S IsConvexMeasureExistsPred82
  have hID : Ideal.map c.idealDef_158 (mvpolyPolyIdealDef_56 k m {s}) = D.ideal ⟨V, hV⟩ :=
    c.ideal_eq_lem_350 hV D {s} hD
  have h_step_hyp_63082 : D.ideal ⟨V, hV⟩ = Ideal.span {c.artinGaloisDef_50 s} := by
    rw [← hID, mvpoly_poly_ideal_eq_lem_28, Finset.coe_singleton, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, c.mvpoly_poly_eq_lem_468]
  have hnzd : ∀ x : Γ(X, V), c.artinGaloisDef_50 s * x ∈ Z.ideal ⟨V, hV⟩ → x ∈ Z.ideal ⟨V, hV⟩ := by
    intro x hx
    rw [← h_step_hyp_5958] at hx ⊢
    refine ideal_mem_lem_246 (c.schemes_curves_prop_lem_92 hV) (mvpolyPolyIdealDef_56 k m S)
      (MvPolynomial.X (ULift.up.{u} s)) ?_ x ?_
    · intro A B hAB
      obtain ⟨A', rfl⟩ := Ideal.Quotient.mk_surjective A
      obtain ⟨B', rfl⟩ := Ideal.Quotient.mk_surjective B
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hAB
      exact Ideal.Quotient.eq.mpr (schemes_curves_mem_of_mvpoly_poly_lem_14 k m S hs (A' - B') hAB)
    · rw [c.mvpoly_poly_eq_lem_468]
      exact hx
  have hIP : Z.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩).asIdeal :=
    (ideal_supp_iff_of_scheme_lem_8 Z hV h_mem_hyp_2106).mp h_mem_hyp_1574
  obtain ⟨Q, hQp, hIQ, hQP, h_step_hyp_18892⟩ :=
    ideal_prime_le_lem_4 (Z.ideal ⟨V, hV⟩) (c.artinGaloisDef_50 s) hnzd
      (hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩).asIdeal (hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩).isPrime hIP
  obtain ⟨q, h_step_hyp_4534⟩ : ∃ q : PrimeSpectrum Γ(X, V), q.asIdeal = Q := ⟨⟨Q, hQp⟩, rfl⟩
  have hrange : hV.fromSpec.base q ∈ V := by
    have h0 : hV.fromSpec.base q ∈ Set.range ⇑hV.fromSpec.base := ⟨q, rfl⟩
    rw [hV.range_fromSpec] at h0
    exact h0
  have h_step_hyp_59266 : hV.primeIdealOf ⟨hV.fromSpec.base q, hrange⟩ = q := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hV.fromSpec_primeIdealOf]
  have h_mem_hyp_58 : hV.fromSpec.base q ∈ Z.support := by
    rw [ideal_supp_iff_of_scheme_lem_8 Z hV hrange, h_step_hyp_59266, h_step_hyp_4534]
    exact hIQ
  have hspec : ξ ∈ closure ({hV.fromSpec.base q} : Set ↥X) := by
    have hle : q.asIdeal ≤ (hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩).asIdeal := by
      rw [h_step_hyp_4534]
      exact hQP
    have h1 : q ⤳ hV.primeIdealOf ⟨ξ, h_mem_hyp_2106⟩ := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have h2 := h1.map hV.fromSpec.base.hom.continuous
    rw [hV.fromSpec_primeIdealOf] at h2
    exact specializes_iff_mem_closure.mp h2
  have h_eq_hyp_2760 := artin_galois_exists_of_submodule_matrix_lem _ h_mem_hyp_58 hspec
  rw [ideal_supp_iff_of_scheme_lem_8 D hV hrange, h_step_hyp_59266, h_step_hyp_63082, h_step_hyp_4534] at h_eq_hyp_2760
  exact h_step_hyp_18892 (h_eq_hyp_2760 (Ideal.mem_span_singleton_self _))

private theorem schemes_curves_not_of_supp_lem (T : SchemesCurvesNs932.{u}) (hT : T.CoreArithmeticModelNs)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J) (i : Fin T.boundary.length) (hi : i ∉ J)
    (hsub : C ⊆ ((T.boundary.get i).support : Set ↥T.scheme)) : False := by
  classical
  obtain ⟨hirr, h_subset_hyp_152, hmax⟩ := hC
  have h_irred_hyp_82 : IsIrreducible C := hirr
  have hclosed : IsClosed C :=
    closed_prop_of_ideal_irred_lem (idealIdealDef_14 T.boundary J) h_irred_hyp_82 h_subset_hyp_152 hmax
  have hgen : closure ({h_irred_hyp_82.genericPoint} : Set ↥T.scheme) = C := by
    have h : closure ({h_irred_hyp_82.genericPoint} : Set ↥T.scheme) = closure C :=
      h_irred_hyp_82.genericPoint_closure_eq
    rw [h, hclosed.closure_eq]
  have h_mem_hyp_1198 : h_irred_hyp_82.genericPoint ∈ C := IsGenericPoint.mem hgen
  have h_mem_hyp_3940 : h_irred_hyp_82.genericPoint ∈ (idealIdealDef_14 T.boundary J).support := h_subset_hyp_152 h_mem_hyp_1198
  have h_mem_hyp_1562 : h_irred_hyp_82.genericPoint ∈ (T.boundary.get i).support := hsub h_mem_hyp_1198
  obtain ⟨U, h_mem_hyp_484, m, c, a, hinj, hnone, hsome⟩ := hT.val_fld_1686.2 h_irred_hyp_82.genericPoint
  obtain ⟨V, hV0, h_eq_hyp_3536, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens h_mem_hyp_484
  have hV : IsAffineOpen V := hV0
  have key : ∀ j : Fin T.boundary.length, h_irred_hyp_82.genericPoint ∈ (T.boundary.get j).support →
      ∃ t : Fin m, a (j : ℕ) = some t ∧
        idealSchemeIdealDef_4 (T.boundary.get j) V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {t} := by
    intro j hj
    cases hA : a (j : ℕ) with
    | none =>
        exfalso
        have h1 : idealSchemeIdealDef_4 (T.boundary[(j : ℕ)]'j.isLt) U = ⊤ := hnone (j : ℕ) j.isLt hA
        have h2 : idealSchemeIdealDef_4 (T.boundary.get j) U = ⊤ := by
          rw [List.get_eq_getElem]
          exact h1
        exact supp_prop_of_ideal_scheme_lem_2 (T.boundary.get j) U h2
          h_irred_hyp_82.genericPoint h_mem_hyp_484 hj
    | some t =>
        refine ⟨t, rfl, ?_⟩
        have h1 : idealSchemeIdealDef_4 (T.boundary[(j : ℕ)]'j.isLt) U = c.mvpolyPolyIdealDef_54 {t} :=
          hsome (j : ℕ) j.isLt t hA
        have h2 : idealSchemeIdealDef_4 (T.boundary.get j) U = c.mvpolyPolyIdealDef_54 {t} := by
          rw [List.get_eq_getElem]
          exact h1
        exact schemes_curves_eq_of_ideal_lem_314 hVU c (T.boundary.get j) {t} h2
  have h_step_hyp_58852 : ∀ j ∈ J, h_irred_hyp_82.genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    refine Scheme.IdealSheafData.support_antitone ?_ h_mem_hyp_3940
    rw [schemes_curves_mem_of_ideal_lem_32]
    exact le_biSup T.boundary.get hj
  obtain ⟨sum_eq_lem_636, hsi, h_le_hyp_12454⟩ := key i h_mem_hyp_1562
  obtain ⟨S, h_mem_hyp_3954⟩ :
      ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t : Fin m => ∃ j ∈ J, a (j : ℕ) = some t), by
      intro t
      simp⟩
  have h_step_hyp_52318 : sum_eq_lem_636 ∉ S := by
    intro hmem
    obtain ⟨j, hj, haj⟩ := (h_mem_hyp_3954 sum_eq_lem_636).mp hmem
    have zmodDef_48 : (i : ℕ) = (j : ℕ) := hinj (i : ℕ) i.isLt (j : ℕ) j.isLt sum_eq_lem_636 hsi haj
    have hij : i = j := Fin.eq_of_val_eq zmodDef_48
    exact hi (by rw [hij]; exact hj)
  have h_step_hyp_16490 : idealSchemeIdealDef_4 (idealIdealDef_14 T.boundary J) V = (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 S := by
    have matrix_linear_eq_lem_7622 : idealSchemeIdealDef_4 (idealIdealDef_14 T.boundary J) V
        = ⨆ j ∈ J, idealSchemeIdealDef_4 (T.boundary.get j) V := by
      rw [schemes_curves_mem_of_ideal_lem_32]
      exact SchemesCurvesNs164.schemes_curves_mem_of_ideal_scheme_lem V T.boundary.get J
    have hcb : (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 S = ⨆ t ∈ S, (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {t} :=
      SchemesCurvesNs164.schemes_curves_mem_of_scheme_lem_8 T.schemesCurvesDef_52 V m (c.core_arithmetic_prop_of_inj_lem hVU) S
    rw [matrix_linear_eq_lem_7622, hcb]
    refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun t ht => ?_)
    · obtain ⟨t, hat, hres⟩ := key j (h_step_hyp_58852 j hj)
      rw [hres]
      exact le_biSup (fun t : Fin m => (c.core_arithmetic_prop_of_inj_lem hVU).mvpolyPolyIdealDef_54 {t})
        ((h_mem_hyp_3954 t).mpr ⟨j, hj, hat⟩)
    · obtain ⟨j, hj, hat⟩ := (h_mem_hyp_3954 t).mp ht
      obtain ⟨t', h_step_hyp_47218, hres⟩ := key j (h_step_hyp_58852 j hj)
      have h_ne_hyp_304 : t = t' := Option.some.inj (hat.symm.trans h_step_hyp_47218)
      rw [h_ne_hyp_304, ← hres]
      exact le_biSup (fun j : Fin T.boundary.length => idealSchemeIdealDef_4 (T.boundary.get j) V) hj
  refine schemes_curves_prop_of_ideal_supp_lem_108 hV (c.core_arithmetic_prop_of_inj_lem hVU) (idealIdealDef_14 T.boundary J) (T.boundary.get i)
    S sum_eq_lem_636 h_step_hyp_52318 h_step_hyp_16490 h_le_hyp_12454 h_irred_hyp_82.genericPoint h_eq_hyp_3536 h_mem_hyp_3940 h_mem_hyp_1562 ?_
  intro η h_mem_hyp_58 h_step_hyp_22014
  have h_irred_hyp_54 : IsIrreducible (closure ({η} : Set ↥T.scheme)) := isIrreducible_singleton.closure
  have hs1 : C ⊆ closure ({η} : Set ↥T.scheme) := by
    rw [← hgen]
    exact closure_minimal (Set.singleton_subset_iff.mpr h_step_hyp_22014) isClosed_closure
  have det_eq_lem_132 : closure ({η} : Set ↥T.scheme)
      ⊆ ((idealIdealDef_14 T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_58)
      (idealIdealDef_14 T.boundary J).support.2
  have heq : closure ({η} : Set ↥T.scheme) = C := hmax _ h_irred_hyp_54 hs1 det_eq_lem_132
  have h_mem_hyp_2474 : η ∈ C := by
    rw [← heq]
    exact subset_closure (Set.mem_singleton η)
  exact hsub h_mem_hyp_2474

theorem supp_iff_lem_26 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ C ∈ mvpoly_poly_ideal_eq_lem_2 T.boundary J,
        ∀ (i : Fin T.boundary.length),
          C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J := by
  intro T hT J C hC i
  constructor
  · intro hsub
    by_contra hi
    exact schemes_curves_not_of_supp_lem T hT J C hC i hi hsub
  · intro hi x hx
    have hle : T.boundary.get i ≤ idealIdealDef_14 T.boundary J := by
      rw [schemes_curves_mem_of_ideal_lem_32]
      exact le_biSup T.boundary.get hi
    exact Scheme.IdealSheafData.support_antitone hle (hC.2.1 hx)

end SchemesCurvesNs936

end
