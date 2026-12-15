import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme178
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def mvpolyPolyDef_306 (k : Type u) [Field k] (M n : ℕ) :
    MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) →+*
      Γ(schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤) :=
  MvPolynomial.eval₂Hom ((schemesCurvesDef_216 k M n).appTop).hom
    (fun i : Fin n =>
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)))

@[simp]
theorem mvpoly_poly_eq_lem_2144 (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤)) :
    mvpolyPolyDef_306 k M n (MvPolynomial.C t) = (schemesCurvesDef_216 k M n).appTop t := by
  simp [mvpolyPolyDef_306]

@[simp]
theorem mvpoly_poly_eq_lem_2030 (k : Type u) [Field k] (M n : ℕ) (i : Fin n) :
    mvpolyPolyDef_306 k M n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up (Sum.inr i) : ULift.{u} (Fin M ⊕ Fin n)) := by
  simp [mvpolyPolyDef_306]

private theorem scheme_eq_lem_70 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)) :
    (f ≫ g).appTop t = f.appTop (g.appTop t) := rfl

private theorem schemes_curves_eq_of_scheme_lem_418 (X : Scheme.{u}) (t : Γ(X, ⊤)) :
    (𝟙 X : X ⟶ X).appTop t = t := by simp

theorem scheme_eq_of_mvpoly_poly_lem (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M)) = polynomial_rings_eq_lem_1446)
    (p : MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤)) :
    (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop (mvpolyPolyDef_306 k M n p) =
      (Scheme.ΓSpecIso B').inv
        (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      have h1 : (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop ((schemesCurvesDef_216 k M n).appTop a)
          = (Scheme.ΓSpecIso B').inv (σ (e.appTop a)) := by
        rw [← scheme_eq_lem_70, schemes_curves_eq_of_scheme_lem_1126 k A polynomial_rings_eq_lem_1446 M e σ n b he,
          scheme_eq_lem_70, scheme_eq_lem_62]
      rw [mvpoly_poly_eq_lem_2144, h1]
      simp
  | add p q hp hq =>
      simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval₂_mul, mvpoly_poly_eq_lem_2030, hp,
        scheme_eq_lem_68, MvPolynomial.map_X, MvPolynomial.eval₂_X]

private theorem surj_prop_of_closed_scheme_lem {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsClosedImmersion f] :
    Function.Surjective ⇑((f.appTop).hom) :=
  (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine (f := f)).2

private theorem schemes_curves_eq_of_scheme_lem_730 {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h : ∀ t : Γ(Y, ⊤), f.appTop t = g.appTop t) : f.appTop = g.appTop := by
  ext t
  exact h t

private theorem scheme_eq_lem_260 {R S : CommRingCat.{u}} (f : R ⟶ S) (r : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (f r) := by
  have h := congrArg (fun m : R ⟶ Γ(Spec S, ⊤) => CommRingCat.Hom.hom m r)
    (Scheme.ΓSpecIso_inv_naturality f)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h.symm

private def mvpolyPolyDef_684 (k : Type u) [Field k] (M n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤))

private def schemesCurvesDef_768 (k : Type u) [Field k] (M n : ℕ) :
    Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) ⟶ mvpolyPolyDef_684 k M n :=
  CommRingCat.ofHom
    (MvPolynomial.C :
      Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤))

private theorem mvpoly_poly_eq_lem_2152 (k : Type u) [Field k] (M n : ℕ)
    (t : Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤)) :
    schemesCurvesDef_768 k M n t = MvPolynomial.C t := rfl

private def mvpolyPolyDef_748 (k : Type u) [Field k] (M n : ℕ) : Fin n → mvpolyPolyDef_684 k M n :=
  fun i => MvPolynomial.X i

private def schemesCurvesDef_412 (k : Type u) [Field k] (M n : ℕ) :
    Spec (mvpolyPolyDef_684 k M n) ⟶ schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n)) :=
  schemeDef_176 k (schemeDef_222 k (ULift.{u} (Fin M)))
    (schemesCurvesDef_584 k (ULift.{u} (Fin M))) M (𝟙 _) (schemesCurvesDef_768 k M n) n (mvpolyPolyDef_748 k M n)

private def schemesCurvesDef_92 (k : Type u) [Field k] (M n : ℕ) :
    schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n)) ⟶ Spec (mvpolyPolyDef_684 k M n) :=
  (schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (mvpolyPolyDef_306 k M n))

private theorem schemes_curves_eq_lem_746 (k : Type u) [Field k] (M n : ℕ) :
    schemesCurvesDef_412 k M n ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M ⊕ Fin n)) =
      schemeDef_178 (schemeDef_222 k (ULift.{u} (Fin M))) (schemesCurvesDef_768 k M n) ≫
        schemesCurvesDef_584 k (ULift.{u} (Fin M)) :=
  schemes_curves_eq_of_scheme_lem_836 k (schemeDef_222 k (ULift.{u} (Fin M)))
    (schemesCurvesDef_584 k (ULift.{u} (Fin M))) M (𝟙 _) (schemesCurvesDef_768 k M n) n (mvpolyPolyDef_748 k M n)

private theorem mvpoly_poly_scheme_eq_lem_22 (k : Type u) [Field k] (M n : ℕ) (a : Fin M) :
    (schemesCurvesDef_412 k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (mvpolyPolyDef_684 k M n)).inv
        (MvPolynomial.C (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up a))) := by
  have h := schemes_curves_eq_of_scheme_lem_756 k (schemeDef_222 k (ULift.{u} (Fin M)))
    (schemesCurvesDef_584 k (ULift.{u} (Fin M))) M (𝟙 _) (schemesCurvesDef_768 k M n) n (mvpolyPolyDef_748 k M n) a
  rw [Category.comp_id, scheme_eq_lem_62] at h
  exact h

private theorem mvpoly_poly_scheme_eq_lem_34 (k : Type u) [Field k] (M n : ℕ) (j : Fin n) :
    (schemesCurvesDef_412 k M n).appTop
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u} (Fin M ⊕ Fin n))) =
      (Scheme.ΓSpecIso (mvpolyPolyDef_684 k M n)).inv (MvPolynomial.X j) :=
  scheme_eq_lem_68 k (schemeDef_222 k (ULift.{u} (Fin M)))
    (schemesCurvesDef_584 k (ULift.{u} (Fin M))) M (𝟙 _) (schemesCurvesDef_768 k M n) n (mvpolyPolyDef_748 k M n) j

private theorem scheme_eq_of_mvpoly_poly_lem_2 (k : Type u) [Field k] (M n : ℕ)
    (r : MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤)) :
    (schemesCurvesDef_92 k M n).appTop ((Scheme.ΓSpecIso (mvpolyPolyDef_684 k M n)).inv r) =
      mvpolyPolyDef_306 k M n r := by
  have h1 : (Spec.map (CommRingCat.ofHom (mvpolyPolyDef_306 k M n))).appTop
        ((Scheme.ΓSpecIso (mvpolyPolyDef_684 k M n)).inv r) =
      (Scheme.ΓSpecIso Γ(schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤)).inv
        (mvpolyPolyDef_306 k M n r) :=
    scheme_eq_lem_260 (CommRingCat.ofHom (mvpolyPolyDef_306 k M n)) r
  have h2 : (schemesCurvesDef_92 k M n).appTop ((Scheme.ΓSpecIso (mvpolyPolyDef_684 k M n)).inv r) =
      ((schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n))).isoSpec.hom).appTop
        ((Spec.map (CommRingCat.ofHom (mvpolyPolyDef_306 k M n))).appTop
          ((Scheme.ΓSpecIso (mvpolyPolyDef_684 k M n)).inv r)) := rfl
  rw [h2, h1]
  simp [Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop]

private theorem surj_prop_lem_80 (k : Type u) [Field k] (M n : ℕ) :
    Function.Surjective ⇑(mvpolyPolyDef_306 k M n) := by
  have hcomp : schemesCurvesDef_92 k M n ≫ schemesCurvesDef_412 k M n =
      𝟙 (schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n))) := by
    refine AffineSpace.hom_ext ?_ ?_
    · apply AlgebraicGeometry.ext_of_isAffine
      apply schemes_curves_eq_of_scheme_lem_730
      intro t
      rw [Category.assoc, Category.id_comp, schemes_curves_eq_lem_746, scheme_eq_lem_70,
        scheme_eq_lem_70, scheme_eq_lem_62, mvpoly_poly_eq_lem_2152, scheme_eq_of_mvpoly_poly_lem_2,
        mvpoly_poly_eq_lem_2144, ← scheme_eq_lem_70, schemes_curves_eq_lem_4108]
    · rintro ⟨i⟩
      obtain a | j := i
      · rw [scheme_eq_lem_70, mvpoly_poly_scheme_eq_lem_22, scheme_eq_of_mvpoly_poly_lem_2, mvpoly_poly_eq_lem_2144,
          schemes_curves_eq_lem_2366, schemes_curves_eq_of_scheme_lem_418]
      · rw [scheme_eq_lem_70, mvpoly_poly_scheme_eq_lem_34, scheme_eq_of_mvpoly_poly_lem_2, mvpoly_poly_eq_lem_2030,
          schemes_curves_eq_of_scheme_lem_418]
  intro x
  refine ⟨(Scheme.ΓSpecIso (mvpolyPolyDef_684 k M n)).hom ((schemesCurvesDef_412 k M n).appTop x), ?_⟩
  have hx : (schemesCurvesDef_92 k M n).appTop ((schemesCurvesDef_412 k M n).appTop x) = x := by
    rw [← scheme_eq_lem_70, hcomp, schemes_curves_eq_of_scheme_lem_418]
  rw [← scheme_eq_of_mvpoly_poly_lem_2 k M n
    ((Scheme.ΓSpecIso (mvpolyPolyDef_684 k M n)).hom ((schemesCurvesDef_412 k M n).appTop x)),
    Iso.hom_inv_id_apply]
  exact hx

theorem mvpoly_poly_eq_lem_2594 (k : Type u) [Field k] (A : Scheme.{u}) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] (n q : ℕ)
    (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤)) (j : Fin q) :
    ∃ P : MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤),
      MvPolynomial.map (e.appTop).hom P = rel j := by
  obtain ⟨P, hP⟩ := MvPolynomial.map_surjective ((e.appTop).hom)
    (surj_prop_of_closed_scheme_lem e) (rel j)
  exact ⟨P, hP⟩

theorem schemes_curves_prop_of_mvpoly_poly_lem_10 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M)))
    [AlgebraicGeometry.IsClosedImmersion e] {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (he : e ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M)) = polynomial_rings_eq_lem_1446)
    (q : ℕ) (rel : Fin q → MvPolynomial (Fin n) Γ(A, ⊤))
    (hrel : RingHom.ker (MvPolynomial.eval₂Hom σ.hom b) = Ideal.span (Set.range rel))
    (lift : Fin q → MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤))
    (hlift : ∀ j, MvPolynomial.map (e.appTop).hom (lift j) = rel j) :
    RingHom.ker ((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop).hom =
      Ideal.map ((schemesCurvesDef_216 k M n).appTop).hom (RingHom.ker (e.appTop).hom)
        ⊔ Ideal.span (Set.range fun j : Fin q => mvpolyPolyDef_306 k M n (lift j)) := by
  have h_surj_hyp_2 : Function.Surjective ⇑((e.appTop).hom) :=
    surj_prop_of_closed_scheme_lem e
  have mvpoly_poly_coeff_eq_lem_106 : Function.Surjective ⇑(MvPolynomial.map ((e.appTop).hom) :
      MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) →+*
        MvPolynomial (Fin n) Γ(A, ⊤)) :=
    MvPolynomial.map_surjective _ h_surj_hyp_2
  have h_surj_hyp_56 : Function.Surjective ⇑(mvpolyPolyDef_306 k M n) := surj_prop_lem_80 k M n
  have hι : Function.Injective ⇑((Scheme.ΓSpecIso B').inv) := by
    intro x y hxy
    have h := congrArg (fun z => (Scheme.ΓSpecIso B').hom z) hxy
    simpa using h
  have key : ∀ p : MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤),
      ((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop).hom (mvpolyPolyDef_306 k M n p) =
        (Scheme.ΓSpecIso B').inv
          (MvPolynomial.eval₂ σ.hom b (MvPolynomial.map (e.appTop).hom p)) :=
    fun p => scheme_eq_of_mvpoly_poly_lem k A polynomial_rings_eq_lem_1446 M e σ n b he p
  have core_arithmetic_prop_lem_2390 : RingHom.ker (((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop).hom.comp
        (mvpolyPolyDef_306 k M n)) =
      Ideal.comap (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range rel)) := by
    rw [← hrel]
    ext p
    simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap]
    rw [key p]
    constructor
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        apply hι
        rw [h]
        simp
      simpa [RingHom.mem_ker] using h0
    · intro h
      have h0 : MvPolynomial.eval₂ σ.hom b (MvPolynomial.map ((e.appTop).hom) p) = 0 := by
        simpa [RingHom.mem_ker] using h
      rw [h0]
      simp
  have core_arithmetic_prop_lem_2588 : Ideal.span (Set.range rel) =
      Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift)) := by
    rw [Ideal.map_span]
    congr 1
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => (hlift j).symm)
  have step3 : Ideal.comap (MvPolynomial.map ((e.appTop).hom))
        (Ideal.map (MvPolynomial.map ((e.appTop).hom)) (Ideal.span (Set.range lift))) =
      Ideal.span (Set.range lift) ⊔
        RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
          MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(A, ⊤)) :=
    Ideal.comap_map_of_surjective _ mvpoly_poly_coeff_eq_lem_106 _
  have step4 : RingHom.ker (MvPolynomial.map ((e.appTop).hom) :
        MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(A, ⊤)) =
      Ideal.map
        (MvPolynomial.C :
          Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) →+*
            MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤))
        (RingHom.ker ((e.appTop).hom)) :=
    MvPolynomial.ker_map _
  have h_ideal_hyp_146 : Ideal.comap (mvpolyPolyDef_306 k M n)
        (RingHom.ker ((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop).hom) =
      RingHom.ker (((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop).hom.comp (mvpolyPolyDef_306 k M n)) := by
    ext p
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have hSC : (mvpolyPolyDef_306 k M n).comp
      (MvPolynomial.C :
        Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤) →+*
          MvPolynomial (Fin n) Γ(schemeDef_222 k (ULift.{u} (Fin M)), ⊤))
      = ((schemesCurvesDef_216 k M n).appTop).hom := by
    ext t
    exact mvpoly_poly_eq_lem_2144 k M n t
  have main := Ideal.map_comap_of_surjective (mvpolyPolyDef_306 k M n) h_surj_hyp_56
    (RingHom.ker ((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop).hom)
  rw [h_ideal_hyp_146, core_arithmetic_prop_lem_2390, core_arithmetic_prop_lem_2588, step3, step4] at main
  rw [← main, Ideal.map_sup, Ideal.map_span, Ideal.map_map, hSC]
  have hrange : (⇑(mvpolyPolyDef_306 k M n) '' Set.range lift)
      = Set.range (fun j : Fin q => mvpolyPolyDef_306 k M n (lift j)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, sup_comm]

theorem schemes_curves_prop_of_scheme_lem_270 (k : Type u) [Field k] (A : Scheme.{u})
    [AlgebraicGeometry.IsAffine A] (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) (M : ℕ)
    (e : A ⟶ schemeDef_222 k (ULift.{u} (Fin M))) {B' : CommRingCat.{u}}
    (σ : Γ(A, ⊤) ⟶ B') (n : ℕ) (b : Fin n → B')
    (f : Γ(schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n)), ⊤))
    (hf : IsUnit ((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop f)) :
    (Opens.map (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).base).obj
        ((schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) = ⊤ := by
  have h1 : (Opens.map (schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).base).obj
        ((schemeDef_222 k (ULift.{u} (Fin M ⊕ Fin n))).basicOpen f) =
      (Spec B').basicOpen ((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop f) :=
    Scheme.preimage_basicOpen ..
  have h2 : (Spec B').basicOpen ((schemeDef_176 k A polynomial_rings_eq_lem_1446 M e σ n b).appTop f) = ⊤ :=
    Scheme.basicOpen_of_isUnit (Spec B') hf
  rw [h1, h2]

end SchemesCurvesNs936

end
