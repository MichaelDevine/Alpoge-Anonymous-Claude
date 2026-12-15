import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme284
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def schemesCurvesDef_240 (k : Type u) [Field k] (m : ℕ) :
    Spec (CommRingCat.of k) ⟶ schemeDef_222 k (ULift.{u, 0} (Fin m)) :=
  AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k))) (fun _ => 0)

@[simp]
theorem schemes_curves_eq_lem_3392 (k : Type u) [Field k] (m : ℕ) :
    schemesCurvesDef_240 k m ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)) =
      𝟙 (Spec (CommRingCat.of k)) := by
  unfold schemesCurvesDef_240
  simp

@[simp]
theorem schemes_curves_eq_of_scheme_lem_916 (k : Type u) [Field k] (m : ℕ) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    schemesCurvesDef_240 k m ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)) ≫ g = g := by
  rw [← Category.assoc, schemes_curves_eq_lem_3392, Category.id_comp]

theorem schemes_curves_eq_zero_lem_46 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    schemeDef_82 (schemesCurvesDef_240 k m) i = 0 := by
  simp [schemes_curves_eq_of_scheme_lem_966, schemesCurvesDef_240]

@[simp]
theorem scheme_eq_zero_lem_6 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_240 k m)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) = 0 := by
  simp [schemesCurvesDef_240]

theorem schemes_curves_eq_lem_368 (k : Type u) [Field k] (m : ℕ)
    (f : Spec (CommRingCat.of k) ⟶ schemeDef_222 k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)) = 𝟙 (Spec (CommRingCat.of k)))
    (h_step_hyp_46074 : ∀ i : ULift.{u, 0} (Fin m), schemeDef_82 f i = 0) :
    f = schemesCurvesDef_240 k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · simpa only [schemesCurvesDef_240, AffineSpace.homOfVector_over] using hf
  · intro i
    simpa only [schemesCurvesDef_240, AffineSpace.homOfVector_appTop_coord, schemes_curves_eq_of_scheme_lem_966]
      using h_step_hyp_46074 i

theorem closed_prop_lem_4 (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (schemesCurvesDef_240 k m) := by
  have hsurj : Function.Surjective
      (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_240 k m))) := by
    intro x
    refine ⟨(ConcreteCategory.hom
        (Scheme.Hom.appTop (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m))))) x, ?_⟩
    have h1 : Scheme.Hom.appTop (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m))) ≫
        Scheme.Hom.appTop (schemesCurvesDef_240 k m) =
        Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k))) := by
      rw [← Scheme.Hom.comp_appTop, schemes_curves_eq_lem_3392]
    have h2 : (ConcreteCategory.hom (Scheme.Hom.appTop (schemesCurvesDef_240 k m)))
        ((ConcreteCategory.hom
          (Scheme.Hom.appTop (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m))))) x) =
        (ConcreteCategory.hom
          (Scheme.Hom.appTop (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m))) ≫
            Scheme.Hom.appTop (schemesCurvesDef_240 k m))) x := by
      simp
    rw [h2, h1]
    simp
  apply IsClosedImmersion.of_surjective_of_isAffine
  exact hsurj

instance h_step_hyp_19018 (k : Type u) [Field k] (m : ℕ) :
    IsClosedImmersion (schemesCurvesDef_240 k m) :=
  closed_prop_lem_4 k m

private theorem scheme_eq_lem_148 (X : Scheme.{u}) :
    Scheme.Hom.appTop (𝟙 X) = 𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
  simp [Scheme.Hom.appTop]

private theorem scheme_eq_lem_350 {X Y : Scheme.{u}} (e : X ≅ Y)
    (x : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    CommRingCat.Hom.hom (Scheme.Hom.appTop e.hom)
        (CommRingCat.Hom.hom (Scheme.Hom.appTop e.inv) x) = x := by
  have h : Scheme.Hom.appTop e.inv ≫ Scheme.Hom.appTop e.hom =
      𝟙 (X.presheaf.obj (Opposite.op ⊤)) := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id, scheme_eq_lem_148]
  have h2 := congrArg (fun φ => CommRingCat.Hom.hom φ x) h
  simpa using h2

private theorem schemes_curves_prop_lem_1306 (k : Type u) [Field k] :
    Nontrivial ↑((Spec (CommRingCat.of k)).presheaf.obj (Opposite.op ⊤)) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h3 := congrArg (fun z => CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of k)).hom z) h
  simp only [map_one, map_zero] at h3
  have h4 : (1 : k) = 0 := h3
  exact one_ne_zero h4

private def mvpolyPolyDef_802 (k : Type u) [Field k] (m : ℕ) :
    MvPolynomial (ULift.{u, 0} (Fin m)) k →+*
      ↑((schemeDef_222 k (ULift.{u, 0} (Fin m))).presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
      (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom))
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv)

private theorem mvpoly_poly_scheme_eq_lem_4 (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u, 0} (Fin m)) k) :
    mvpolyPolyDef_802 k m x =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).hom)
        (CommRingCat.Hom.hom (Scheme.ΓSpecIso
          (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv x) := rfl

private theorem mvpoly_poly_eq_lem_66 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u, 0} (Fin m)) :
    mvpolyPolyDef_802 k m (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have hX : CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv)
        (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv (MvPolynomial.X i) := by
    exact AffineSpace.SpecIso_inv_appTop_coord ..
  rw [mvpoly_poly_scheme_eq_lem_4, ← hX]
  exact scheme_eq_lem_350 _ _

private theorem surj_prop_lem_62 (k : Type u) [Field k] (m : ℕ) :
    Function.Surjective (mvpolyPolyDef_802 k m) := by
  intro x
  refine ⟨CommRingCat.Hom.hom (Scheme.ΓSpecIso
      (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x), ?_⟩
  have hinv : CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).inv
      (CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u, 0} (Fin m)) k))).hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop
          (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x)) =
      CommRingCat.Hom.hom (Scheme.Hom.appTop
        (AffineSpace.SpecIso (ULift.{u, 0} (Fin m)) (CommRingCat.of k)).inv) x := by
    exact CommRingCat.inv_hom_apply ..
  rw [mvpoly_poly_scheme_eq_lem_4, hinv, scheme_eq_lem_350]

private theorem mvpoly_poly_ideal_mem_lem_42 {σ : Type u} {A : Type u} [CommRing A]
    (p : MvPolynomial σ A) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A)) := by
  induction p using MvPolynomial.induction_on
  · rename_i a
    simp only [MvPolynomial.constantCoeff_C, sub_self]
    exact Ideal.zero_mem _
  · rename_i q r hq hr
    have matrix_linear_le_lem_250 : q + r - MvPolynomial.C (MvPolynomial.constantCoeff (q + r)) =
        (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) +
          (r - MvPolynomial.C (MvPolynomial.constantCoeff r)) := by
      simp only [map_add]
      ring
    rw [matrix_linear_le_lem_250]
    exact Ideal.add_mem _ hq hr
  · rename_i q i hq
    have hmul : q * MvPolynomial.X i -
        MvPolynomial.C (MvPolynomial.constantCoeff (q * MvPolynomial.X i)) =
        q * MvPolynomial.X i := by
      simp
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem mvpoly_poly_ideal_eq_lem_66 {σ : Type u} {K : Type u} [Field K] {T : Type u}
    [CommRing T] [Nontrivial T] (g : MvPolynomial σ K →+* T)
    (hg : ∀ i, g (MvPolynomial.X i) = 0) :
    RingHom.ker g = Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) := by
  have h_mem_hyp_2074 : Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ K)) ≤ RingHom.ker g := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simpa [RingHom.mem_ker] using hg i
  refine le_antisymm ?_ h_mem_hyp_2074
  intro p hp
  have hsub := mvpoly_poly_ideal_mem_lem_42 (σ := σ) (A := K) p
  have h1 : g (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 :=
    RingHom.mem_ker.mp (h_mem_hyp_2074 hsub)
  have hp0 : g p = 0 := RingHom.mem_ker.mp hp
  have h0 : g (MvPolynomial.C (MvPolynomial.constantCoeff p)) = 0 := by
    rw [map_sub, hp0, zero_sub, neg_eq_zero] at h1
    exact h1
  have hc : MvPolynomial.constantCoeff p = 0 := by
    have hinj : Function.Injective (g.comp (MvPolynomial.C : K →+* MvPolynomial σ K)) :=
      RingHom.injective _
    apply hinj
    simpa using h0
  have hpe : p = p - MvPolynomial.C (MvPolynomial.constantCoeff p) := by
    rw [hc, map_zero, sub_zero]
  rw [hpe]
  exact hsub

private theorem ideal_eq_of_surj_lem {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (ψ : A →+* B) (hsurj : Function.Surjective ψ) (g : B →+* C) (s : Set A)
    (h : RingHom.ker (g.comp ψ) = Ideal.span s) :
    RingHom.ker g = Ideal.span (ψ '' s) := by
  have h1 : Ideal.comap ψ (RingHom.ker g) = Ideal.span s := by
    rw [← h]
    ext x
    simp [RingHom.mem_ker, Ideal.mem_comap]
  have h2 : Ideal.map ψ (Ideal.comap ψ (RingHom.ker g)) = RingHom.ker g :=
    Ideal.map_comap_of_surjective ψ hsurj _
  rw [← h2, h1, Ideal.map_span]

private theorem ideal_scheme_eq_lem_20 (k : Type u) [Field k] (m : ℕ) :
    RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_240 k m))) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) := by
  have := schemes_curves_prop_lem_1306 k
  have hcomp : RingHom.ker
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_240 k m))).comp
        (mvpolyPolyDef_802 k m)) =
      Ideal.span (Set.range
        (MvPolynomial.X : ULift.{u, 0} (Fin m) → MvPolynomial (ULift.{u, 0} (Fin m)) k)) := by
    refine mvpoly_poly_ideal_eq_lem_66 _ ?_
    intro i
    rw [RingHom.comp_apply, mvpoly_poly_eq_lem_66 k m i]
    exact scheme_eq_zero_lem_6 k m i
  have main := ideal_eq_of_surj_lem (mvpolyPolyDef_802 k m)
    (surj_prop_lem_62 k m)
    (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemesCurvesDef_240 k m))) _ hcomp
  rw [main]
  congr 1
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, rfl⟩ := hp
    exact ⟨j.down, (mvpoly_poly_eq_lem_66 k m j).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MvPolynomial.X (ULift.up.{u, 0} i), Set.mem_range_self _,
      mvpoly_poly_eq_lem_66 k m (ULift.up.{u, 0} i)⟩

theorem scheme_eq_lem_218 (k : Type u) [Field k] (m : ℕ) :
    Scheme.Hom.ker (schemesCurvesDef_240 k m) = idealDef_246 k m Finset.univ := by
  have : QuasiCompact (schemesCurvesDef_240 k m) := inferInstance
  have det_exists_lem_30 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app (schemesCurvesDef_240 k m) ⊤)) =
      Ideal.span (Set.range fun i : Fin m =>
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)) :=
    ideal_scheme_eq_lem_20 k m
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [ideal_scheme_eq_lem_48]
  simpa using det_exists_lem_30

private theorem scheme_eq_lem_22 {k : Type u} [Field k]
    {Y Z : Scheme.{u}} {n : Type u} (f : Y ⟶ Z) (g : Z ⟶ schemeDef_222 k n) (i : n) :
    schemeDef_82 (f ≫ g) i =
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (schemeDef_82 g i) := by
  rw [schemes_curves_eq_of_scheme_lem_966, schemes_curves_eq_of_scheme_lem_966, Scheme.Hom.comp_appTop]
  rfl

@[simp]
theorem schemes_curves_eq_lem_2646 (k : Type u) [Field k] (n m : ℕ) :
    schemesCurvesDef_814 k n m ≫ schemesCurvesDef_216 k n m = 𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin n))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_lem_4108, schemes_curves_eq_lem_706, Category.id_comp]
  · rintro ⟨a⟩
    have h : schemeDef_82 (schemesCurvesDef_814 k n m ≫ schemesCurvesDef_216 k n m) (ULift.up.{u, 0} a) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) := by
      rw [scheme_eq_lem_22, schemes_curves_eq_of_scheme_lem_966 (schemesCurvesDef_216 k n m),
        schemes_curves_eq_lem_2366, ← schemes_curves_eq_of_scheme_lem_966, schemes_curves_eq_lem_3332]
    rw [← schemes_curves_eq_of_scheme_lem_966, h]
    simp

@[simp]
theorem schemes_curves_eq_of_scheme_lem_784 (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : schemeDef_222 k (ULift.{u, 0} (Fin n)) ⟶ Z) :
    schemesCurvesDef_814 k n m ≫ schemesCurvesDef_216 k n m ≫ g = g := by
  rw [← Category.assoc, schemes_curves_eq_lem_2646, Category.id_comp]

@[simp]
theorem schemes_curves_eq_lem_868 (k : Type u) [Field k] (n m : ℕ) :
    schemesCurvesDef_276 k n m ≫ schemesCurvesDef_436 k n m = 𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin m))) := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_lem_1302, schemes_curves_eq_lem_2390, Category.id_comp]
  · rintro ⟨b⟩
    have h : schemeDef_82 (schemesCurvesDef_276 k n m ≫ schemesCurvesDef_436 k n m) (ULift.up.{u, 0} b) =
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) := by
      rw [scheme_eq_lem_22, schemes_curves_eq_of_scheme_lem_966 (schemesCurvesDef_436 k n m),
        schemes_curves_eq_lem_3614, ← schemes_curves_eq_of_scheme_lem_966, schemes_curves_eq_lem_3928]
    rw [← schemes_curves_eq_of_scheme_lem_966, h]
    simp

@[simp]
theorem schemes_curves_eq_of_scheme_lem_976 (k : Type u) [Field k] (n m : ℕ) {Z : Scheme.{u}}
    (g : schemeDef_222 k (ULift.{u, 0} (Fin m)) ⟶ Z) :
    schemesCurvesDef_276 k n m ≫ schemesCurvesDef_436 k n m ≫ g = g := by
  rw [← Category.assoc, schemes_curves_eq_lem_868, Category.id_comp]

theorem schemes_curves_eq_lem_2604 (k : Type u) [Field k] (n m : ℕ) :
    schemesCurvesDef_814 k n m ≫ schemesCurvesDef_436 k n m =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)) ≫ schemesCurvesDef_240 k m := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_lem_1302, schemes_curves_eq_lem_706, Category.assoc,
      schemes_curves_eq_lem_3392, Category.comp_id]
  · rintro ⟨b⟩
    have h : schemeDef_82 (schemesCurvesDef_814 k n m ≫ schemesCurvesDef_436 k n m) (ULift.up.{u, 0} b) = 0 := by
      rw [scheme_eq_lem_22, schemes_curves_eq_of_scheme_lem_966 (schemesCurvesDef_436 k n m),
        schemes_curves_eq_lem_3614, ← schemes_curves_eq_of_scheme_lem_966, schemes_curves_eq_zero_lem_172]
    have h2 : schemeDef_82
        (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)) ≫ schemesCurvesDef_240 k m)
        (ULift.up.{u, 0} b) = 0 := by
      rw [scheme_eq_lem_22, schemes_curves_eq_zero_lem_46, map_zero]
    rw [← schemes_curves_eq_of_scheme_lem_966, ← schemes_curves_eq_of_scheme_lem_966, h, h2]

theorem schemes_curves_eq_lem_2150 (k : Type u) [Field k] (n m : ℕ) :
    schemesCurvesDef_276 k n m ≫ schemesCurvesDef_216 k n m =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)) ≫ schemesCurvesDef_240 k n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, schemes_curves_eq_lem_4108, schemes_curves_eq_lem_2390, Category.assoc,
      schemes_curves_eq_lem_3392, Category.comp_id]
  · rintro ⟨a⟩
    have h : schemeDef_82 (schemesCurvesDef_276 k n m ≫ schemesCurvesDef_216 k n m) (ULift.up.{u, 0} a) = 0 := by
      rw [scheme_eq_lem_22, schemes_curves_eq_of_scheme_lem_966 (schemesCurvesDef_216 k n m),
        schemes_curves_eq_lem_2366, ← schemes_curves_eq_of_scheme_lem_966, schemes_curves_eq_zero_lem_58]
    have h2 : schemeDef_82 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)) ≫
        schemesCurvesDef_240 k n) (ULift.up.{u, 0} a) = 0 := by
      rw [scheme_eq_lem_22, schemes_curves_eq_zero_lem_46]
      simp
    rw [← schemes_curves_eq_of_scheme_lem_966, ← schemes_curves_eq_of_scheme_lem_966, h, h2]

theorem scheme_eq_lem_100 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (schemesCurvesDef_814 k n m) =
      (Scheme.Hom.ker (schemesCurvesDef_240 k m)).comap (schemesCurvesDef_436 k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (schemesCurvesDef_436 k n m) := schemes_curves_prop_lem_770 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n m
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (schemesCurvesDef_436 k n m) := inferInstance
  have h_eq_hyp_6070 : IsPullback (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)))
      (schemesCurvesDef_814 k n m ≫ schemesCurvesDef_216 k n m)
      (schemesCurvesDef_240 k m ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n))) := by
    rw [schemes_curves_eq_lem_2646, schemes_curves_eq_lem_3392]
    exact IsPullback.id_vert _
  have hsq : IsPullback (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n))) (schemesCurvesDef_814 k n m)
      (schemesCurvesDef_240 k m) (schemesCurvesDef_436 k n m) :=
    IsPullback.of_bot h_eq_hyp_6070 (schemes_curves_eq_lem_2604 k n m).symm
      (schemes_curves_prop_lem_870 k n m).flip
  have : QuasiCompact (schemesCurvesDef_240 k m) := inferInstance
  have : QuasiCompact (schemesCurvesDef_814 k n m) := schemes_curves_prop_of_scheme_lem_746 hsq
  exact schemes_curves_eq_of_scheme_lem_1090 hsq

private theorem schemes_curves_prop_lem_1294 (k : Type u) [Field k] (n m : ℕ) :
    IsPullback (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m))) (schemesCurvesDef_276 k n m)
      (schemesCurvesDef_240 k n) (schemesCurvesDef_216 k n m) := by
  have h0 : IsPullback (𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin m))))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)))
      (𝟙 (Spec (CommRingCat.of k))) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have s : IsPullback (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)))
      (schemesCurvesDef_276 k n m ≫ schemesCurvesDef_436 k n m)
      (schemesCurvesDef_240 k n ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)))
      (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m))) := by
    rw [schemes_curves_eq_lem_868, schemes_curves_eq_lem_3392]
    exact h0.flip
  exact IsPullback.of_bot s (schemes_curves_eq_lem_2150 k n m).symm
    (schemes_curves_prop_lem_870 k n m)

theorem scheme_eq_lem_310 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] (n m : ℕ) :
    Scheme.Hom.ker (schemesCurvesDef_276 k n m) =
      (Scheme.Hom.ker (schemesCurvesDef_240 k n)).comap (schemesCurvesDef_216 k n m) := by
  have hsmooth : AlgebraicGeometry.Smooth (schemesCurvesDef_216 k n m) := schemes_curves_prop_lem_1550 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n m
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat (schemesCurvesDef_216 k n m) := inferInstance
  have polynomial_rings_eq_lem_774 : AlgebraicGeometry.QuasiCompact (schemesCurvesDef_240 k n) := inferInstance
  have norm_le_lem_540 : AlgebraicGeometry.QuasiCompact (schemesCurvesDef_276 k n m) := inferInstance
  exact schemes_curves_eq_of_scheme_lem_1090 (schemes_curves_prop_lem_1294 k n m)

theorem schemes_curves_prop_lem_544 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (schemesCurvesDef_814 k n m) m := by
  have mvpoly_poly_submodule_exists_lem_6 : AlgebraicGeometry.Smooth (schemesCurvesDef_436 k n m) := schemes_curves_prop_lem_770 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n m
  intro x
  refine ⟨⊤, ?_, (⊤ : (schemeDef_222 k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      schemesCurvesDef_436 k n m, ?_, ?_, ?_⟩
  · trivial
  · infer_instance
  · rw [Category.assoc, schemes_curves_eq_lem_1302]
  · rw [schemes_curves_eq_of_ideal_scheme_lem_962, scheme_eq_lem_100 polynomial_rings_eq_of_mvpoly_poly_lem_560, scheme_eq_lem_218,
      Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_prop_lem_1252 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k]
    (n m : ℕ) :
    SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin m)))
      (schemesCurvesDef_276 k n m) n := by
  have hsmooth : AlgebraicGeometry.Smooth (schemesCurvesDef_216 k n m) := schemes_curves_prop_lem_1550 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n m
  intro x
  refine ⟨⊤, by simp, (⊤ : (schemeDef_222 k (ULift.{u, 0} (Fin n ⊕ Fin m))).Opens).ι ≫
      schemesCurvesDef_216 k n m, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, schemes_curves_eq_lem_4108]
  · rw [schemes_curves_eq_of_ideal_scheme_lem_962, scheme_eq_lem_310 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n m, scheme_eq_lem_218 k n]
    simp [Scheme.IdealSheafData.comap_comp]

end SchemesCurvesNs936

end
