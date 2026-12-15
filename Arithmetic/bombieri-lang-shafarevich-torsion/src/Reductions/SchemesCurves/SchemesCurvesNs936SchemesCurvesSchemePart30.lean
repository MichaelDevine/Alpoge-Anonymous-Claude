import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936AdaptedIdealMem86
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart6
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936CriterionSubmoduleNeCard
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936DetEq138
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_scheme_lem_352 {X₁ : Scheme.{u}} {k₁ : Type u} [Field k₁]
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {U₁ : X₁.Opens} {m₁ : ℕ}
    [Algebra k₁ Γ(X₁, U₁)]
    (hk : algebraMap k₁ Γ(X₁, U₁) = schemeDef_282 k₁ p₁ U₁)
    (hU : IsAffineOpen U₁) (c : SchemesCurvesNs632 p₁ U₁ m₁) :
    Algebra.FormallySmooth k₁ Γ(X₁, U₁) := by
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) := c.algebra
  have instT : IsScalarTower k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [hk, MvPolynomial.algebraMap_eq]
      exact (c.mvpoly_poly_eq_lem_2418 a).symm
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    c.mvpoly_poly_prop_lem_322 hU
  exact Algebra.FormallySmooth.comp k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁)

private theorem scheme_eq_lem_248 {Y : Scheme.{u}} {V₁ W₁ : Y.Opens} (h : W₁ ≤ V₁) :
    Scheme.Hom.appTop (Y.homOfLE h) ≫ W₁.topIso.hom =
      V₁.topIso.hom ≫ Y.presheaf.map (homOfLE h).op := by
  have h_integral_hyp_50 : ∀ {A B : (Y.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B),
      Y.presheaf.map g₁ = Y.presheaf.map g₂ := fun g₁ g₂ =>
    AlgebraicGeometry.Scheme.schemes_curves_eq_of_scheme_lem_1036 ..
  simp
  exact (Y.presheaf.map_comp _ _).symm.trans
    ((h_integral_hyp_50 _ _).trans (Y.presheaf.map_comp _ _))

private theorem supp_prop_of_ideal_scheme_lem_6 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (h : idealSchemeIdealDef_4 I U = ⊤) {y : Y} (hyU : y ∈ U) : y ∉ I.support := by
  intro hy
  have h1 : (⟨y, hyU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hy
  rw [← schemes_curves_eq_of_ideal_scheme_lem_962, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨y, hyU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

private theorem schemes_curves_eq_of_ideal_lem_204 {R : Type*} [CommRing R] {y z : R}
    (hy : y ∈ nonZeroDivisors R) (mvpoly_poly_submodule_exists_lem_6 : Ideal.span {z} = Ideal.span {y}) :
    ∃ u : R, IsUnit u ∧ z = u * y := by
  have hz : z ∈ Ideal.span {y} := by
    rw [← mvpoly_poly_submodule_exists_lem_6]
    exact Ideal.mem_span_singleton_self z
  have hy' : y ∈ Ideal.span {z} := by
    rw [mvpoly_poly_submodule_exists_lem_6]
    exact Ideal.mem_span_singleton_self y
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy'
  have hsub : (b * u - 1) * y = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hu, hb, sub_self]
  have h_step_hyp_41612 : ∀ w : R, w * y = 0 → w = 0 := (mem_nonZeroDivisors_iff.mp hy).2
  have h1 : b * u - 1 = 0 := h_step_hyp_41612 _ hsub
  have h2 : b * u = 1 := by
    rw [sub_eq_zero] at h1
    exact h1
  have h3 : u * b = 1 := by
    rw [mul_comm]
    exact h2
  exact ⟨u, ⟨⟨u, b, h3, h2⟩, rfl⟩, hu.symm⟩

private theorem sum_eq_lem_1686 {ι₀ : Type*} [Fintype ι₀]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι₀ R M) (cc : ι₀ → R) (i : ι₀) :
    b.repr (∑ j : ι₀, cc j • b j) i = cc i := by
  rw [Module.Basis.repr_sum_self]

private theorem schemes_curves_prop_of_mvpoly_poly_lem_86 (k₀ : Type*) [CommRing k₀] (ι₀ : Type*) [Fintype ι₀]
    [DecidableEq ι₀] (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k₀ S] [Algebra k₀ S'] [Algebra (MvPolynomial ι₀ k₀) S]
    [Algebra (MvPolynomial ι₀ k₀) S'] [Algebra S S']
    [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S] [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S']
    [IsScalarTower k₀ S S'] [IsScalarTower (MvPolynomial ι₀ k₀) S S']
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S]
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S']
    (ω : KaehlerDifferential k₀ S) (i : ι₀) :
    (SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S').repr (KaehlerDifferential.map k₀ k₀ S S' ω) i
      = algebraMap S S' ((SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S).repr ω i) := by
  have hb : ∀ j : ι₀,
      KaehlerDifferential.map k₀ k₀ S S' (SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S j)
        = SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S' j := by
    intro j
    simp only [SchemesCurvesNs228.schemes_curves_eq_lem_2342, KaehlerDifferential.map_D,
      SchemesCurvesNs228.schemes_curves_eq_lem_2076]
  have hω : ω = ∑ j : ι₀, (SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S).repr ω j •
      SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S j :=
    ((SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S).sum_repr ω).symm
  have key : KaehlerDifferential.map k₀ k₀ S S' ω
      = ∑ j : ι₀, algebraMap S S' ((SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S).repr ω j) •
        SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S).repr ω j)
      (SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S' j)
  rw [key]
  exact sum_eq_lem_1686 (SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S')
    (fun j => algebraMap S S' ((SchemesCurvesNs228.schemesCurvesDef_34 k₀ ι₀ S).repr ω j)) i

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  [AlgebraicGeometry.Smooth p] {V : X.Opens} {n : ℕ}

theorem schemes_curves_prop_lem_262 (hV : IsAffineOpen V)
    (c : SchemesCurvesNs632 p V n) (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_poly_prop_lem_322 hV
    IsUnit ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) →
      ∃ c' : SchemesCurvesNs632 p V n, ∀ j : Fin n, c'.artinGaloisDef_50 j = w (ULift.up j) := by
  intro h_matrix_det_eq_zero_hyp
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  have hk : algebraMap k Γ(X, V) = schemeDef_282 k p V := schemes_curves_eq_of_scheme_lem_832 k p V
  have h_step_hyp_12870 : Algebra.FormallySmooth k Γ(X, V) := schemes_curves_prop_of_scheme_lem_352 hk hV c
  have diff_det_eq_of_matrix_lem_6 : IsUnit ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := h_matrix_det_eq_zero_hyp
  obtain ⟨f, hfC, hfX, h_step_hyp_37014⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, V),
        (∀ a : k, f (MvPolynomial.C a) = schemeDef_282 k p V a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k) w).toRingHom, fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval w (MvPolynomial.C a) = schemeDef_282 k p V a
      rw [MvPolynomial.aeval_C, hk]
    · show MvPolynomial.aeval w (MvPolynomial.X i) = w i
      rw [MvPolynomial.aeval_X]
    · exact SchemesCurvesNs228.mvpoly_poly_prop_of_det_lem_2
        (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)) w diff_det_eq_of_matrix_lem_6
  exact schemes_curves_eq_of_mvpoly_poly_lem_46 p hV w f hfC hfX
    (schemes_curves_prop_of_mvpoly_poly_lem_50 p hV f hfC h_step_hyp_37014)

theorem schemes_curves_prop_lem_1686
    (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n) {x : X} (hx : x ∈ V)
    (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_poly_prop_lem_322 hV
    ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (h_le_hyp_8312 : V' ≤ V) (_ : x ∈ V')
        (c' : SchemesCurvesNs632 p V' n),
        ∀ j : Fin n,
          c'.artinGaloisDef_50 j = (X.presheaf.map (homOfLE h_le_hyp_8312).op).hom (w (ULift.up j)) := by
  intro hg0
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  obtain ⟨g, hgd⟩ : ∃ g : Γ(X, V),
      g = (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i) := ⟨_, rfl⟩
  have hg : g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hgd]
    exact hg0
  have hle : X.basicOpen g ≤ V := X.basicOpen_le g
  have h_step_hyp_8528 : IsAffineOpen (X.basicOpen g) := hV.basicOpen g
  have hxg : x ∈ X.basicOpen g := schemes_curves_mem_of_ideal_scheme_lem_30 hV hx g hg
  let h_step_hyp_15310 : Algebra k Γ(X, X.basicOpen g) := schemesCurvesDef_540 k p (X.basicOpen g)
  let h_step_hyp_37966 : Algebra Γ(X, V) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, X.basicOpen g) z =
        (X.presheaf.map (homOfLE hle).op).hom z := fun _ => rfl
  have h_step_hyp_50676 : IsScalarTower k Γ(X, V) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_506 k p hle a).symm
  have h_prime_hyp_12 : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hV.isLocalization_basicOpen g
  have hunit : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen g)
      ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i))) := by
    rw [← hgd]
    exact IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  obtain ⟨e, he⟩ := schemes_curves_prop_of_mvpoly_poly_lem_100 (k := k)
    (S' := Γ(X, X.basicOpen g)) (Submonoid.powers g) w hunit
  have h_step_hyp_12870 : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    schemes_curves_prop_of_scheme_lem_352 (schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen g)) h_step_hyp_8528
      (c.core_arithmetic_prop_of_inj_lem hle)
  obtain ⟨f, hfC, hfX, h_step_hyp_37014⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen g),
        (∀ a : k, f (MvPolynomial.C a) = schemeDef_282 k p (X.basicOpen g) a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) =
          algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen g) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k)
      (fun i : ULift.{u} (Fin n) =>
        algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))).toRingHom,
      fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.C a) = schemeDef_282 k p (X.basicOpen g) a
      rw [MvPolynomial.aeval_C, schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen g)]
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.X i) = algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)
      rw [MvPolynomial.aeval_X]
    · exact SchemesCurvesNs228.mvpoly_poly_prop_of_det_lem_2 e
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) he
  obtain ⟨c', hc'⟩ := schemes_curves_eq_of_mvpoly_poly_lem_46 p h_step_hyp_8528
    (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) f hfC hfX
    (schemes_curves_prop_of_mvpoly_poly_lem_50 p h_step_hyp_8528 f hfC h_step_hyp_37014)
  exact ⟨X.basicOpen g, h_step_hyp_8528, hle, hxg, c', fun j => (hc' j).trans (halg _)⟩

theorem schemes_curves_ne_lem_56 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n)
    (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : SchemesCurvesNs632 p V n,
      c'.artinGaloisDef_50 j₂ = c.artinGaloisDef_50 j₂ + schemeDef_282 k p V t * c.artinGaloisDef_50 j₁ ∧
        ∀ j : Fin n, j ≠ j₂ → c'.artinGaloisDef_50 j = c.artinGaloisDef_50 j := by
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  have hk : algebraMap k Γ(X, V) = schemeDef_282 k p V := schemes_curves_eq_of_scheme_lem_832 k p V
  have h_step_hyp_41694 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.idealDef_158 :=
    c.mvpoly_poly_eq_lem_472
  have h_step_hyp_46074 : ∀ j : Fin n,
      SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.artinGaloisDef_50 j :=
    fun j => c.schemes_curves_eq_lem_2532 j
  have h1 : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.artinGaloisDef_50 j₂) = 1 := by
    rw [← h_step_hyp_46074 j₂]
    exact SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
  have h2 : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.artinGaloisDef_50 j₁) = 0 := by
    rw [← h_step_hyp_46074 j₁]
    refine SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin n)) Γ(X, V)
      (ULift.up j₂) (ULift.up j₁) ?_
    intro hcon
    exact hj (congrArg ULift.down hcon).symm
  have h3 : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (schemeDef_282 k p V t) = 0 := by
    rw [← hk]
    simp
  have hpd : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.artinGaloisDef_50 j₂ + schemeDef_282 k p V t * c.artinGaloisDef_50 j₁) = 1 := by
    simp [Derivation.leibniz, h1, h2, h3]
  obtain ⟨w, h_eq_hyp_1886, h_abs_eq_hyp_10, h_step_hyp_28734⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₂) = c.artinGaloisDef_50 j₂ + schemeDef_282 k p V t * c.artinGaloisDef_50 j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → w (ULift.up j) = c.artinGaloisDef_50 j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₂)
          (KaehlerDifferential.D k Γ(X, V)
            (c.artinGaloisDef_50 j₂ + schemeDef_282 k p V t * c.artinGaloisDef_50 j₁)) := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.artinGaloisDef_50 i.down) (ULift.up j₂)
      (c.artinGaloisDef_50 j₂ + schemeDef_282 k p V t * c.artinGaloisDef_50 j₁), ?_, fun j h_eq_hyp_7040 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₂ => h_eq_hyp_7040 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₂
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (schemes_curves_prop_of_mvpoly_poly_lem_6 c hk h_step_hyp_41694 i.down).symm
  have diff_det_eq_of_matrix_lem_6 : IsUnit ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := by
    rw [h_step_hyp_28734, det_eq_lem_138, ← SchemesCurvesNs228.schemes_curves_eq_lem_1416, hpd]
    exact isUnit_one
  obtain ⟨c', hc'⟩ := schemes_curves_prop_lem_262 hV c w diff_det_eq_of_matrix_lem_6
  refine ⟨c', ?_, fun j h_eq_hyp_7040 => ?_⟩
  · rw [hc' j₂, h_eq_hyp_1886]
  · rw [hc' j, h_abs_eq_hyp_10 j h_eq_hyp_7040]

theorem schemes_curves_prop_lem_732
    (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n) {x : X} (hx : x ∈ V) (j₁ : Fin n)
    (x' : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_poly_prop_lem_322 hV
    SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (h_le_hyp_8312 : V' ≤ V) (_ : x ∈ V')
        (c' : SchemesCurvesNs632 p V' n),
        c'.artinGaloisDef_50 j₁ = (X.presheaf.map (homOfLE h_le_hyp_8312).op).hom x' ∧
          ∀ j : Fin n, j ≠ j₁ →
            c'.artinGaloisDef_50 j = (X.presheaf.map (homOfLE h_le_hyp_8312).op).hom (c.artinGaloisDef_50 j) := by
  intro h_step_hyp_26528
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  have hpd : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := h_step_hyp_26528
  have hk : algebraMap k Γ(X, V) = schemeDef_282 k p V := schemes_curves_eq_of_scheme_lem_832 k p V
  have h_step_hyp_41694 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.idealDef_158 :=
    c.mvpoly_poly_eq_lem_472
  obtain ⟨w, h_eq_hyp_1886, h_abs_eq_hyp_10, h_step_hyp_28734⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₁) = x' ∧
      (∀ j : Fin n, j ≠ j₁ → w (ULift.up j) = c.artinGaloisDef_50 j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₁) (KaehlerDifferential.D k Γ(X, V) x') := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.artinGaloisDef_50 i.down) (ULift.up j₁) x',
      ?_, fun j h_eq_hyp_7040 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₁ => h_eq_hyp_7040 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₁
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (schemes_curves_prop_of_mvpoly_poly_lem_6 c hk h_step_hyp_41694 i.down).symm
  have diff_det_eq_of_matrix_lem_6 : ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [h_step_hyp_28734, det_eq_lem_138, ← SchemesCurvesNs228.schemes_curves_eq_lem_1416]
    exact hpd
  obtain ⟨V', h_step_hyp_21732, hle, h_mem_hyp_364, c', hc'⟩ :=
    schemes_curves_prop_lem_1686 hV c hx w diff_det_eq_of_matrix_lem_6
  refine ⟨V', h_step_hyp_21732, hle, h_mem_hyp_364, c', ?_, fun j h_eq_hyp_7040 => ?_⟩
  · rw [hc' j₁, h_eq_hyp_1886]
  · rw [hc' j, h_abs_eq_hyp_10 j h_eq_hyp_7040]

def schemesCurvesDef_602 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n) (j : Fin n)
    (f : Γ(X, V)) : Γ(X, V) :=
  letI h_step_hyp_47268 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  letI h_step_hyp_19234 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  haveI h_step_hyp_23458 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  haveI h_step_hyp_32690 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f

omit [AlgebraicGeometry.Smooth p] in
theorem schemes_curves_prop_lem_1216 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n) (j : Fin n)
    (f : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_poly_prop_lem_322 hV
    schemesCurvesDef_602 hV c j f =
      SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f :=
  rfl

private theorem sum_eq_lem_530 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ι → Derivation R A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      simp [ih]

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_prop_of_sum_lem_12 {W : X.Opens} (hW : IsAffineOpen W) {n₁ n₂ : ℕ}
    (c₁ : SchemesCurvesNs632 p W n₁) (c₂ : SchemesCurvesNs632 p W n₂) (j : Fin n₂) (f : Γ(X, W)) :
    schemesCurvesDef_602 hW c₂ j f =
      ∑ i : Fin n₁, schemesCurvesDef_602 hW c₂ j (c₁.artinGaloisDef_50 i) * schemesCurvesDef_602 hW c₁ i f := by
  classical
  let h_step_hyp_15118 : Algebra k Γ(X, W) := schemesCurvesDef_540 k p W
  obtain ⟨D, hD⟩ : ∃ D : Derivation k Γ(X, W) Γ(X, W),
      ∀ z : Γ(X, W), D z = schemesCurvesDef_602 hW c₂ j z := by
    let h_step_hyp_23302 : Algebra (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) := c₂.algebra
    have h_step_hyp_23058 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.mvpoly_poly_prop_lem
    have h_step_hyp_49194 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.mvpoly_poly_prop_lem_322 hW
    exact ⟨SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n₂)) Γ(X, W) (ULift.up j),
      fun _ => rfl⟩
  let h_step_hyp_36494 : Algebra (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) := c₁.algebra
  have h_step_hyp_46396 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.mvpoly_poly_prop_lem
  have h_step_hyp_6356 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.mvpoly_poly_prop_lem_322 hW
  have h_step_hyp_46074 : ∀ i : ULift.{u} (Fin n₁),
      SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n₁)) Γ(X, W) i = c₁.artinGaloisDef_50 i.down := by
    rintro ⟨i⟩
    exact c₁.schemes_curves_eq_lem_2532 i
  have hpd : ∀ i : ULift.{u} (Fin n₁),
      SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n₁)) Γ(X, W) i f =
        schemesCurvesDef_602 hW c₁ i.down f := by
    rintro ⟨i⟩
    rfl
  have hsum := SchemesCurvesNs228.schemes_curves_prop_of_sum_lem_6 k (ULift.{u} (Fin n₁)) Γ(X, W) D
  have happ : D f = ∑ i : ULift.{u} (Fin n₁),
      D (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n₁)) Γ(X, W) i) *
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n₁)) Γ(X, W) i f := by
    conv_lhs => rw [hsum]
    rw [sum_eq_lem_530]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hbij : Function.Bijective (fun i : ULift.{u} (Fin n₁) => i.down) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up hab
    · intro b
      exact ⟨ULift.up b, rfl⟩
  rw [← hD f, happ]
  refine Fintype.sum_bijective (fun i : ULift.{u} (Fin n₁) => i.down) hbij _ _ ?_
  intro i
  rw [h_step_hyp_46074 i, hpd i, hD]

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_eq_lem_2446 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n)
    (j : Fin n) : schemesCurvesDef_602 hV c j (c.artinGaloisDef_50 j) = 1 := by
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  have h_step_hyp_46074 : SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.artinGaloisDef_50 j :=
    c.schemes_curves_eq_lem_2532 j
  show SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.artinGaloisDef_50 j) = 1
  rw [← h_step_hyp_46074]
  exact SchemesCurvesNs228.schemes_curves_eq_lem_2056 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_eq_zero_lem_110 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n)
    (j i : Fin n) (h : j ≠ i) : schemesCurvesDef_602 hV c j (c.artinGaloisDef_50 i) = 0 := by
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  have h_step_hyp_46074 : SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up i) = c.artinGaloisDef_50 i :=
    c.schemes_curves_eq_lem_2532 i
  show SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.artinGaloisDef_50 i) = 0
  rw [← h_step_hyp_46074]
  refine SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 k (ULift.{u} (Fin n)) Γ(X, V)
    (ULift.up j) (ULift.up i) ?_
  intro hcon
  exact h (congrArg ULift.down hcon)

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_eq_lem_778 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n)
    (j i : Fin n) :
    schemesCurvesDef_602 hV c j (c.artinGaloisDef_50 i) = if i = j then (1 : Γ(X, V)) else 0 := by
  by_cases h : i = j
  · rw [if_pos h, ← h]
    exact schemes_curves_eq_lem_2446 hV c i
  · rw [if_neg h]
    exact schemes_curves_eq_zero_lem_110 hV c j i (fun hc => h hc.symm)

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_eq_lem_3566 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n)
    (j : Fin n) (a b : Γ(X, V)) (t : k) :
    schemesCurvesDef_602 hV c j (a + schemeDef_282 k p V t * b) =
      schemesCurvesDef_602 hV c j a + schemeDef_282 k p V t * schemesCurvesDef_602 hV c j b := by
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  have hk : algebraMap k Γ(X, V) = schemeDef_282 k p V := schemes_curves_eq_of_scheme_lem_832 k p V
  have h3 : SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (schemeDef_282 k p V t) = 0 := by
    rw [← hk]
    simp
  show SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (a + schemeDef_282 k p V t * b)
    = SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
      + schemeDef_282 k p V t *
        SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
  simp [Derivation.leibniz, h3]

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_eq_lem_2556 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n) (j : Fin n)
    (a b : Γ(X, V)) :
    schemesCurvesDef_602 hV c j (a * b) =
      a * schemesCurvesDef_602 hV c j b + b * schemesCurvesDef_602 hV c j a := by
  let h_step_hyp_15118 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_40566 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  show SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (a * b)
    = a * SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
      + b * SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_prop_of_sum_lem (hV : IsAffineOpen V)
    (c c' : SchemesCurvesNs632 p V n) (j : Fin n) (f : Γ(X, V)) :
    schemesCurvesDef_602 hV c' j f =
      ∑ i : Fin n, schemesCurvesDef_602 hV c' j (c.artinGaloisDef_50 i) * schemesCurvesDef_602 hV c i f :=
  schemes_curves_prop_of_sum_lem_12 hV c c' j f

theorem schemes_curves_ne_lem_48 (hV : IsAffineOpen V)
    (c : SchemesCurvesNs632 p V n) (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : SchemesCurvesNs632 p V n,
      c'.artinGaloisDef_50 j₂ = c.artinGaloisDef_50 j₂ + schemeDef_282 k p V t * c.artinGaloisDef_50 j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → c'.artinGaloisDef_50 j = c.artinGaloisDef_50 j) ∧
      (∀ f : Γ(X, V),
        schemesCurvesDef_602 hV c' j₁ f =
          schemesCurvesDef_602 hV c j₁ f -
            schemeDef_282 k p V t * schemesCurvesDef_602 hV c j₂ f) ∧
      (∀ (j : Fin n) (f : Γ(X, V)), j ≠ j₁ →
        schemesCurvesDef_602 hV c' j f = schemesCurvesDef_602 hV c j f) := by
  classical
  obtain ⟨c', h1, h2⟩ := schemes_curves_ne_lem_56 hV c j₁ j₂ hj t
  have hc1 : c'.artinGaloisDef_50 j₁ = c.artinGaloisDef_50 j₁ := h2 j₁ hj
  have hB : ∀ j : Fin n, schemesCurvesDef_602 hV c' j (c.artinGaloisDef_50 j₂) =
      schemesCurvesDef_602 hV c' j (c'.artinGaloisDef_50 j₂) -
        schemeDef_282 k p V t * schemesCurvesDef_602 hV c' j (c.artinGaloisDef_50 j₁) := by
    intro j
    have happ : schemesCurvesDef_602 hV c' j (c'.artinGaloisDef_50 j₂) =
        schemesCurvesDef_602 hV c' j (c.artinGaloisDef_50 j₂) +
          schemeDef_282 k p V t * schemesCurvesDef_602 hV c' j (c.artinGaloisDef_50 j₁) := by
      rw [h1]
      exact schemes_curves_eq_lem_3566 hV c' j (c.artinGaloisDef_50 j₂) (c.artinGaloisDef_50 j₁) t
    exact eq_sub_of_add_eq happ.symm
  have hgen : ∀ j i : Fin n, schemesCurvesDef_602 hV c' j (c.artinGaloisDef_50 i) =
      (if i = j then (1 : Γ(X, V)) else 0) -
        (if i = j₂ then (if j = j₁ then schemeDef_282 k p V t else 0) else 0) := by
    intro j i
    by_cases hi : i = j₂
    · rw [hi, hB j, ← hc1, schemes_curves_eq_lem_778 hV c' j j₂, schemes_curves_eq_lem_778 hV c' j j₁]
      by_cases h_step_hyp_38906 : j = j₁
      · simp [h_step_hyp_38906]
      · simp [h_step_hyp_38906, Ne.symm h_step_hyp_38906]
    · rw [← h2 i hi, schemes_curves_eq_lem_778 hV c' j i, if_neg hi, sub_zero]
  refine ⟨c', h1, h2, ?_, ?_⟩
  · intro f
    rw [schemes_curves_prop_of_sum_lem hV c c' j₁ f]
    have h_abs_hyp_36 : ∀ i : Fin n,
        schemesCurvesDef_602 hV c' j₁ (c.artinGaloisDef_50 i) * schemesCurvesDef_602 hV c i f =
          (if i = j₁ then schemesCurvesDef_602 hV c j₁ f else 0) +
            (if i = j₂ then
              -(schemeDef_282 k p V t * schemesCurvesDef_602 hV c j₂ f) else 0) := by
      intro i
      rw [hgen j₁ i]
      by_cases hi1 : i = j₁
      · simp [hi1, hj]
      · by_cases norm_le_lem_352 : i = j₂
        · simp [norm_le_lem_352, Ne.symm hj]
        · simp [hi1, norm_le_lem_352]
    simp only [h_abs_hyp_36]
    simp [Finset.sum_add_distrib, sub_eq_add_neg]
  · intro j f h_eq_hyp_7040
    rw [schemes_curves_prop_of_sum_lem hV c c' j f]
    have h_abs_hyp_36 : ∀ i : Fin n,
        schemesCurvesDef_602 hV c' j (c.artinGaloisDef_50 i) * schemesCurvesDef_602 hV c i f =
          (if i = j then schemesCurvesDef_602 hV c j f else 0) := by
      intro i
      rw [hgen j i, if_neg h_eq_hyp_7040, ite_self, sub_zero]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi]
    simp only [h_abs_hyp_36]
    simp

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_eq_lem_2828 (c : SchemesCurvesNs632 p V n) {W : X.Opens}
    (hWV : W ≤ V) :
    (c.core_arithmetic_prop_of_inj_lem hWV).idealDef_158 =
      ((X.presheaf.map (homOfLE hWV).op).hom).comp c.idealDef_158 := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, SchemesCurvesNs632.mvpoly_poly_eq_lem_2418, SchemesCurvesNs632.mvpoly_poly_eq_lem_2418,
      SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_506]
  · obtain ⟨i⟩ := i
    rw [RingHom.comp_apply, SchemesCurvesNs632.mvpoly_poly_eq_lem_468, SchemesCurvesNs632.mvpoly_poly_eq_lem_468]
    exact SchemesCurvesNs936.SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_524 c hWV i

omit [AlgebraicGeometry.Smooth p] in
private theorem schemes_curves_eq_lem_3532 (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (j : Fin n) (f : Γ(X, V)) :
    (X.presheaf.map (homOfLE hWV).op).hom (schemesCurvesDef_602 hV c j f)
      = schemesCurvesDef_602 hW (c.core_arithmetic_prop_of_inj_lem hWV) j
          ((X.presheaf.map (homOfLE hWV).op).hom f) := by
  let h_step_hyp_18512 : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
  let h_step_hyp_53874 : Algebra k Γ(X, W) := schemesCurvesDef_540 k p W
  let h_step_hyp_12900 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  let h_step_hyp_41500 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.core_arithmetic_prop_of_inj_lem hWV).algebra
  let h_step_hyp_42220 : Algebra Γ(X, V) Γ(X, W) :=
    (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  have h_step_hyp_42228 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem
  have h_step_hyp_8048 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.core_arithmetic_prop_of_inj_lem hWV).mvpoly_poly_prop_lem
  have h_step_hyp_27474 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.mvpoly_poly_prop_lem_322 hV
  have h_step_hyp_59488 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.core_arithmetic_prop_of_inj_lem hWV).mvpoly_poly_prop_lem_322 hW
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, W) z = (X.presheaf.map (homOfLE hWV).op).hom z := fun _ => rfl
  have h_step_hyp_56226 : IsScalarTower k Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_506 k p hWV a).symm
  have h_step_hyp_17876 : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [halg]
      show (c.core_arithmetic_prop_of_inj_lem hWV).idealDef_158 z
        = (X.presheaf.map (homOfLE hWV).op).hom (c.idealDef_158 z)
      rw [schemes_curves_eq_lem_2828 c hWV]
      rfl
  have key : algebraMap Γ(X, V) Γ(X, W)
      ((SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j))
      = (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) (algebraMap Γ(X, V) Γ(X, W) f)) (ULift.up j) := by
    rw [← KaehlerDifferential.map_D k k Γ(X, V) Γ(X, W)]
    exact (schemes_curves_prop_of_mvpoly_poly_lem_86 k (ULift.{u} (Fin n)) Γ(X, V) Γ(X, W)
      (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j)).symm
  have hl : schemesCurvesDef_602 hV c j f
      = (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j) := rfl
  have hr : schemesCurvesDef_602 hW (c.core_arithmetic_prop_of_inj_lem hWV) j
      ((X.presheaf.map (homOfLE hWV).op).hom f)
      = (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) ((X.presheaf.map (homOfLE hWV).op).hom f))
        (ULift.up j) := rfl
  rw [hl, hr, ← halg]
  exact key

private theorem ideal_mem_lem_66 {V₁ W₁ : X.Opens} (hV₁ : IsAffineOpen V₁)
    (hW₁ : IsAffineOpen W₁) (hle : W₁ ≤ V₁) {y : X} (hyV : y ∈ V₁) (h_step_hyp_4652 : y ∈ W₁)
    (f : Γ(X, V₁)) (hf : f ∈ (hV₁.primeIdealOf ⟨y, hyV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom f ∈ (hW₁.primeIdealOf ⟨y, h_step_hyp_4652⟩).asIdeal := by
  by_contra hcon
  have h1 : y ∈ X.basicOpen ((X.presheaf.map (homOfLE hle).op).hom f) :=
    schemes_curves_mem_of_ideal_scheme_lem_30 hW₁ h_step_hyp_4652 _ hcon
  have h_step_hyp_46676 : (X.presheaf.germ W₁ y h_step_hyp_4652).hom ((X.presheaf.map (homOfLE hle).op).hom f)
      = (X.presheaf.germ V₁ y hyV).hom f := by
    simp
  have h2 : y ∈ X.basicOpen f := by
    rw [X.mem_basicOpen f y hyV, ← h_step_hyp_46676]
    exact (X.mem_basicOpen _ y h_step_hyp_4652).mp h1
  exact schemes_curves_prop_of_ideal_scheme_lem_368 hV₁ hyV f hf h2

omit [AlgebraicGeometry.Smooth p] in
theorem schemes_curves_prop_of_ideal_supp_lem_10
    (hV : IsAffineOpen V) (c : SchemesCurvesNs632 p V n) {x : X} (hx : x ∈ V)
    (N : List X.IdealSheafData) (γ : ℕ → Option (Fin n)) (H : X.IdealSheafData)
    (g : Γ(X, V)) (hγ : IsIdealSchemePropPred18 c γ N) (h_step_hyp_4160 : IsIdealSuppSchemeExistsPred γ N.length)
    (h_step_hyp_59650 : SchemesCurvesNs908 p (H :: N) x) (hg : H.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hxH : x ∈ H.support)
    (h_step_hyp_16150 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n,
      γ i = some j → x ∈ (N[i]'hi).support) :
    letI : Algebra k Γ(X, V) := schemesCurvesDef_540 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.mvpoly_poly_prop_lem
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.mvpoly_poly_prop_lem_322 hV
    ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      SchemesCurvesNs228.schemesCurvesDef_188 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) g ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  classical
  show ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      schemesCurvesDef_602 hV c j g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  by_contra hcon
  have core_arithmetic_eq_lem_7230 : ∀ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) →
      schemesCurvesDef_602 hV c j g ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    by_contra hm
    exact hcon ⟨j, hj, hm⟩
  obtain ⟨U, hxU, m, c₂, h_step_hyp_61086, hainj, h_step_hyp_14020, h_step_hyp_12040⟩ := h_step_hyp_59650.convex_measure_exists_lem_112
  have hlen0 : 0 < (H :: N).length := by
    rw [List.length_cons]
    omega
  have h_eq_hyp_2656 : (H :: N)[0]'hlen0 = H := rfl
  obtain ⟨t, hat⟩ : ∃ t : Fin m, h_step_hyp_61086 0 = some t := by
    rcases h_step_hyp_51478 : h_step_hyp_61086 0 with _ | t
    · exfalso
      have htop : idealSchemeIdealDef_4 ((H :: N)[0]'hlen0) U = ⊤ := h_step_hyp_14020 0 hlen0 h_step_hyp_51478
      rw [h_eq_hyp_2656] at htop
      exact (supp_prop_of_ideal_scheme_lem_6 H htop hxU) hxH
    · exact ⟨t, rfl⟩
  have h_le_hyp_1604 : idealSchemeIdealDef_4 H U = c₂.mvpolyPolyIdealDef_54 {t} := by
    have h1 := h_step_hyp_12040 0 hlen0 t hat
    rwa [h_eq_hyp_2656] at h1
  have h_mem_hyp_3304 : x ∈ (U ⊓ V : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨h_eq_hyp_2088, h_step_hyp_40170, h_step_hyp_3764⟩ := hV.exists_basicOpen_le (⟨x, h_mem_hyp_3304⟩ : (U ⊓ V : X.Opens)) hx
  obtain ⟨W, h_step_hyp_50912, hWV, hWU, hxW⟩ :
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ W ≤ U ∧ x ∈ W :=
    ⟨X.basicOpen h_eq_hyp_2088, hV.basicOpen h_eq_hyp_2088, X.basicOpen_le h_eq_hyp_2088,
      le_trans h_step_hyp_40170 inf_le_left, h_step_hyp_3764⟩
  have h_le_hyp_8184 : idealSchemeIdealDef_4 H W = (c₂.core_arithmetic_prop_of_inj_lem hWU).mvpolyPolyIdealDef_54 {t} :=
    schemes_curves_eq_of_ideal_lem_314 hWU c₂ H {t} h_le_hyp_1604
  have h_step_hyp_26720 : H.ideal ⟨W, h_step_hyp_50912⟩ = Ideal.span {(c₂.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 t} := by
    have h1 := (c₂.core_arithmetic_prop_of_inj_lem hWU).ideal_eq_lem_158 h_step_hyp_50912 H {t} h_le_hyp_8184
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have h_mem_hyp_906 : H.ideal ⟨W, h_step_hyp_50912⟩
      = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom g} := by
    have h1 := ideal_eq_of_scheme_lem_54 H hV h_step_hyp_50912 hWV {g} hg
    rwa [Set.image_singleton] at h1
  obtain ⟨u, hu, hgu⟩ := schemes_curves_eq_of_ideal_lem_204
    (schemes_curves_mem_of_scheme_lem_6 h_step_hyp_50912 (c₂.core_arithmetic_prop_of_inj_lem hWU) t) (h_mem_hyp_906.symm.trans h_step_hyp_26720)
  have polynomial_rings_eq_lem_3176 : (c₂.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 t ∈ (h_step_hyp_50912.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    refine ideal_le_of_supp_lem H h_step_hyp_50912 hxW hxH ?_
    rw [h_step_hyp_26720]
    exact Ideal.mem_span_singleton_self _
  have h_step_hyp_62284 : ∀ j : Fin n, (∃ i : ℕ, i < N.length ∧ γ i = some j) →
      schemesCurvesDef_602 h_step_hyp_50912 (c₂.core_arithmetic_prop_of_inj_lem hWU) t ((c.core_arithmetic_prop_of_inj_lem hWV).artinGaloisDef_50 j) ∈
        (h_step_hyp_50912.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rintro j ⟨i, hi, h_eq_hyp_1808⟩
    have h_step_hyp_50254 : idealSchemeIdealDef_4 (N[i]'hi) V = c.mvpolyPolyIdealDef_54 {j} := (hγ i hi).2 j h_eq_hyp_1808
    have h_eq_hyp_4796 : idealSchemeIdealDef_4 (N[i]'hi) W = (c.core_arithmetic_prop_of_inj_lem hWV).mvpolyPolyIdealDef_54 {j} :=
      schemes_curves_eq_of_ideal_lem_314 hWV c (N[i]'hi) {j} h_step_hyp_50254
    have h_step_hyp_39662 : (N[i]'hi).ideal ⟨W, h_step_hyp_50912⟩
        = Ideal.span {(c.core_arithmetic_prop_of_inj_lem hWV).artinGaloisDef_50 j} := by
      have h1 := (c.core_arithmetic_prop_of_inj_lem hWV).ideal_eq_lem_158 h_step_hyp_50912 (N[i]'hi) {j} h_eq_hyp_4796
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    have h_lt_hyp_494 : i + 1 < (H :: N).length := by
      rw [List.length_cons]
      omega
    have h_eq_hyp_1846 : (H :: N)[i + 1]'h_lt_hyp_494 = N[i]'hi := rfl
    obtain ⟨s, convex_measure_prop_lem_1812⟩ : ∃ s : Fin m, h_step_hyp_61086 (i + 1) = some s := by
      rcases h_step_hyp_51478 : h_step_hyp_61086 (i + 1) with _ | s
      · exfalso
        have htop := h_step_hyp_14020 (i + 1) h_lt_hyp_494 h_step_hyp_51478
        rw [h_eq_hyp_1846] at htop
        exact (supp_prop_of_ideal_scheme_lem_6 (N[i]'hi) htop hxU) (h_step_hyp_16150 i hi j h_eq_hyp_1808)
      · exact ⟨s, rfl⟩
    have hst : s ≠ t := by
      intro heq
      have h0 : (0 : ℕ) = i + 1 :=
        hainj 0 hlen0 (i + 1) h_lt_hyp_494 t hat (by rw [convex_measure_prop_lem_1812, heq])
      omega
    have h_step_hyp_43338 : idealSchemeIdealDef_4 (N[i]'hi) U = c₂.mvpolyPolyIdealDef_54 {s} := by
      have h1 := h_step_hyp_12040 (i + 1) h_lt_hyp_494 s convex_measure_prop_lem_1812
      rwa [h_eq_hyp_1846] at h1
    have h_step_hyp_4546 : idealSchemeIdealDef_4 (N[i]'hi) W = (c₂.core_arithmetic_prop_of_inj_lem hWU).mvpolyPolyIdealDef_54 {s} :=
      schemes_curves_eq_of_ideal_lem_314 hWU c₂ (N[i]'hi) {s} h_step_hyp_43338
    have h_step_hyp_13912 : (N[i]'hi).ideal ⟨W, h_step_hyp_50912⟩
        = Ideal.span {(c₂.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 s} := by
      have h1 := (c₂.core_arithmetic_prop_of_inj_lem hWU).ideal_eq_lem_158 h_step_hyp_50912 (N[i]'hi) {s} h_step_hyp_4546
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    obtain ⟨v, _, h_eq_zero_hyp_56⟩ := schemes_curves_eq_of_ideal_lem_204
      (schemes_curves_mem_of_scheme_lem_6 h_step_hyp_50912 (c₂.core_arithmetic_prop_of_inj_lem hWU) s) (h_step_hyp_39662.symm.trans h_step_hyp_13912)
    have hsq : (c₂.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 s ∈ (h_step_hyp_50912.primeIdealOf ⟨x, hxW⟩).asIdeal := by
      refine ideal_le_of_supp_lem (N[i]'hi) h_step_hyp_50912 hxW (h_step_hyp_16150 i hi j h_eq_hyp_1808) ?_
      rw [h_step_hyp_13912]
      exact Ideal.mem_span_singleton_self _
    rw [h_eq_zero_hyp_56, schemes_curves_eq_lem_2556,
      schemes_curves_eq_zero_lem_110 h_step_hyp_50912 (c₂.core_arithmetic_prop_of_inj_lem hWU) t s (Ne.symm hst),
      mul_zero, zero_add]
    exact Ideal.mul_mem_right _ _ hsq
  have h_step_hyp_17550 := schemes_curves_prop_of_sum_lem_12 h_step_hyp_50912 (c.core_arithmetic_prop_of_inj_lem hWV) (c₂.core_arithmetic_prop_of_inj_lem hWU) t
    ((X.presheaf.map (homOfLE hWV).op).hom g)
  have hsum : schemesCurvesDef_602 h_step_hyp_50912 (c₂.core_arithmetic_prop_of_inj_lem hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      ∈ (h_step_hyp_50912.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rw [h_step_hyp_17550]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases val_fld_5684 : ∃ l : ℕ, l < N.length ∧ γ l = some i
    · exact Ideal.mul_mem_right _ _ (h_step_hyp_62284 i val_fld_5684)
    · refine Ideal.mul_mem_left _ _ ?_
      have h_step_hyp_49138 : ∀ l : ℕ, l < N.length → γ l ≠ some i := by
        intro l hl h_ideal_mem_hyp_42
        exact val_fld_5684 ⟨l, hl, h_ideal_mem_hyp_42⟩
      have h1 := core_arithmetic_eq_lem_7230 i h_step_hyp_49138
      have h2 := ideal_mem_lem_66 hV h_step_hyp_50912 hWV hx hxW _ h1
      rw [schemes_curves_eq_lem_3532 hV c h_step_hyp_50912 hWV i g] at h2
      exact h2
  have hgt : schemesCurvesDef_602 h_step_hyp_50912 (c₂.core_arithmetic_prop_of_inj_lem hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      = u * 1 + (c₂.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 t *
        schemesCurvesDef_602 h_step_hyp_50912 (c₂.core_arithmetic_prop_of_inj_lem hWU) t u := by
    rw [hgu, schemes_curves_eq_lem_2556, schemes_curves_eq_lem_2446]
  rw [hgt] at hsum
  have h_mem_hyp_3092 : u ∈ (h_step_hyp_50912.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have h2 : (c₂.core_arithmetic_prop_of_inj_lem hWU).artinGaloisDef_50 t *
        schemesCurvesDef_602 h_step_hyp_50912 (c₂.core_arithmetic_prop_of_inj_lem hWU) t u
        ∈ (h_step_hyp_50912.primeIdealOf ⟨x, hxW⟩).asIdeal := Ideal.mul_mem_right _ _ polynomial_rings_eq_lem_3176
    have h3 := Ideal.sub_mem _ hsum h2
    rwa [add_sub_cancel_right, mul_one] at h3
  exact (h_step_hyp_50912.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h_mem_hyp_3092 hu)

end SchemesCurvesNs936
