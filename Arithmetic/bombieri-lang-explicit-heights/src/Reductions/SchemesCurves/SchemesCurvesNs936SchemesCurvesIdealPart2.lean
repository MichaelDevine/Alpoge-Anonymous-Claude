import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10Part2
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeStruct72
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_prop_of_ideal_irred_lem_4 {X : Scheme.{u}} [IrreducibleSpace ↥X]
    (I : X.IdealSheafData) (h : (↑I.support : Set ↥X) ≠ Set.univ) :
    SchemesCurvesNs420 I := by
  intro T hT hsub
  have huniv : IsIrreducible (Set.univ : Set ↥X) := IrreducibleSpace.isIrreducible_univ ↥X
  have hle : (Set.univ : Set ↥X) ⊆ T := hT.2 huniv (Set.subset_univ T)
  exact h (Set.univ_subset_iff.mp (hle.trans hsub))

private theorem inj_prop_of_closed_scheme_lem {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : Function.Injective ⇑f.base :=
  (Scheme.Hom.isClosedEmbedding f).injective

private theorem closed_prop_of_scheme_lem_26 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] : IsClosed (Set.range ⇑f.base) :=
  (Scheme.Hom.isClosedEmbedding f).isClosed_range

private theorem supp_eq_of_closed_scheme_lem {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] :
    ((Scheme.Hom.ker f).support : Set ↥Y) = Set.range ⇑f.base := by
  have polynomial_rings_eq_lem_148 := (closed_prop_of_scheme_lem_26 f).closure_eq
  simp [Scheme.Hom.support_ker, polynomial_rings_eq_lem_148]

theorem scheme_prop_of_closed_irred_lem {Y A A' : Scheme.{u}} (j : Y ⟶ A) (i : A ⟶ A')
    [IsClosedImmersion j] [IsClosedImmersion i] [IrreducibleSpace ↥A']
    (h : SchemesCurvesNs420 (Scheme.Hom.ker j)) :
    SchemesCurvesNs420 (Scheme.Hom.ker (j ≫ i)) := by
  refine schemes_curves_prop_of_ideal_irred_lem_4 _ ?_
  rw [supp_eq_of_closed_scheme_lem (j ≫ i)]
  intro hrange
  have hsurj : ∀ z : ↥A', ∃ y : ↥Y, (j ≫ i).base y = z := by
    intro z
    have hz : z ∈ Set.range ⇑(j ≫ i).base := by
      rw [hrange]
      exact Set.mem_univ z
    exact Set.mem_range.mp hz
  obtain ⟨a'⟩ : Nonempty ↥A' := inferInstance
  obtain ⟨y, -⟩ := hsurj a'
  have h_step_hyp_12464 : ∀ b : ↥A, ∃ y' : ↥Y, j.base y' = b := by
    intro b
    obtain ⟨y', hy'⟩ := hsurj (i.base b)
    refine ⟨y', inj_prop_of_closed_scheme_lem i ?_⟩
    simpa using hy'
  refine h (irreducibleComponent (j.base y))
    (irreducibleComponent_mem_irreducibleComponents _) ?_
  rw [supp_eq_of_closed_scheme_lem j]
  intro b _
  exact Set.mem_range.mpr (h_step_hyp_12464 b)

private theorem scheme_eq_lem_70 {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (x : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (a ≫ b))) x
      = (ConcreteCategory.hom (Scheme.Hom.appTop a))
          ((ConcreteCategory.hom (Scheme.Hom.appTop b)) x) := by
  have h : Scheme.Hom.appTop (a ≫ b) = Scheme.Hom.appTop b ≫ Scheme.Hom.appTop a := by
    simp
  rw [h]
  rfl

theorem closed_prop_of_scheme_lem_20 {R : CommRingCat.{u}} {N M : Type u}
    (f : AffineSpace N (Spec R) ⟶ AffineSpace M (Spec R))
    (val_fld_1804 : f ≫ (AffineSpace M (Spec R) ↘ Spec R) = (AffineSpace N (Spec R) ↘ Spec R))
    (h_step_hyp_46074 : ∀ i : N, ∃ s : ↑((AffineSpace M (Spec R)).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) s = AffineSpace.coord (Spec R) i) :
    IsClosedImmersion f := by
  choose s hs using h_step_hyp_46074
  have h_step_hyp_23022 : ∀ i : N,
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s)))
        (AffineSpace.coord (Spec R) i) = s i := by
    intro i
    simp [AffineSpace.homOfVector_appTop_coord]
  have key : f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s
      = 𝟙 (AffineSpace N (Spec R)) := by
    apply AffineSpace.hom_ext
    · simp [val_fld_1804]
    · intro i
      rw [scheme_eq_lem_70, h_step_hyp_23022 i, hs i]
      simp
  have hsurj : Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) := by
    intro x
    refine ⟨(ConcreteCategory.hom (Scheme.Hom.appTop
      (AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x, ?_⟩
    have h : (ConcreteCategory.hom (Scheme.Hom.appTop
          (f ≫ AffineSpace.homOfVector (AffineSpace M (Spec R) ↘ Spec R) s))) x
        = (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (AffineSpace N (Spec R))))) x := by
      rw [key]
    rw [scheme_eq_lem_70] at h
    simpa using h
  exact IsClosedImmersion.of_surjective_of_isAffine f hsurj

def schemesCurvesDef_814 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_222 k (ULift.{u, 0} (Fin n)) ⟶ schemeDef_222 k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)))
    (schemeDef_86 n m (𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin n)))))

def schemesCurvesDef_276 (k : Type u) [Field k] (n m : ℕ) :
    schemeDef_222 k (ULift.{u, 0} (Fin m)) ⟶ schemeDef_222 k (ULift.{u, 0} (Fin n ⊕ Fin m)) :=
  AffineSpace.homOfVector (schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)))
    (schemeDef_6 n m (𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin m)))))

@[simp]
theorem schemes_curves_eq_lem_706 (k : Type u) [Field k] (n m : ℕ) :
    schemesCurvesDef_814 k n m ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)) := by
  simp [schemesCurvesDef_814]

@[simp]
theorem schemes_curves_eq_lem_2390 (k : Type u) [Field k] (n m : ℕ) :
    schemesCurvesDef_276 k n m ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin n ⊕ Fin m)) =
      schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)) := by
  simp [schemesCurvesDef_276]

private theorem schemes_curves_eq_lem_262 {k : Type u} [Field k] {N : Type u} (j : N) :
    schemeDef_82 (𝟙 (schemeDef_222 k N)) j
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  simp

theorem schemes_curves_eq_lem_1188 (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    schemeDef_82 (schemesCurvesDef_814 k n m) i =
      Sum.elim (fun a : Fin n =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        (fun _ : Fin m => 0) i.down := by
  have h : schemeDef_82 (schemesCurvesDef_814 k n m) i
      = schemeDef_86 n m (𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin n)))) i := by
    simp only [schemes_curves_eq_of_scheme_lem_966, schemesCurvesDef_814, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl a =>
      show schemeDef_82 (𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin n)))) (ULift.up.{u, 0} a)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)
      exact schemes_curves_eq_lem_262 _
  | inr _ => rfl

theorem schemes_curves_eq_lem_3332 (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    schemeDef_82 (schemesCurvesDef_814 k n m) (ULift.up.{u, 0} (Sum.inl a)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
  schemes_curves_eq_lem_1188 k n m (ULift.up.{u, 0} (Sum.inl a))

theorem schemes_curves_eq_zero_lem_172 (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    schemeDef_82 (schemesCurvesDef_814 k n m) (ULift.up.{u, 0} (Sum.inr b)) = 0 :=
  schemes_curves_eq_lem_1188 k n m (ULift.up.{u, 0} (Sum.inr b))

theorem schemes_curves_eq_lem_1608 (k : Type u) [Field k] (n m : ℕ)
    (i : ULift.{u, 0} (Fin n ⊕ Fin m)) :
    schemeDef_82 (schemesCurvesDef_276 k n m) i =
      Sum.elim (fun _ : Fin n => 0)
        (fun b : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)) i.down := by
  have h : schemeDef_82 (schemesCurvesDef_276 k n m) i
      = schemeDef_6 n m (𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin m)))) i := by
    simp only [schemes_curves_eq_of_scheme_lem_966, schemesCurvesDef_276, AffineSpace.homOfVector_appTop_coord]
  rw [h]
  obtain ⟨j⟩ := i
  cases j with
  | inl _ => rfl
  | inr b =>
      show schemeDef_82 (𝟙 (schemeDef_222 k (ULift.{u, 0} (Fin m)))) (ULift.up.{u, 0} b)
          = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b)
      exact schemes_curves_eq_lem_262 _

theorem schemes_curves_eq_zero_lem_58 (k : Type u) [Field k] (n m : ℕ) (a : Fin n) :
    schemeDef_82 (schemesCurvesDef_276 k n m) (ULift.up.{u, 0} (Sum.inl a)) = 0 :=
  schemes_curves_eq_lem_1608 k n m (ULift.up.{u, 0} (Sum.inl a))

theorem schemes_curves_eq_lem_3928 (k : Type u) [Field k] (n m : ℕ) (b : Fin m) :
    schemeDef_82 (schemesCurvesDef_276 k n m) (ULift.up.{u, 0} (Sum.inr b)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b) :=
  schemes_curves_eq_lem_1608 k n m (ULift.up.{u, 0} (Sum.inr b))

theorem closed_prop_lem_10 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (schemesCurvesDef_814 k n m) := by
  refine closed_prop_of_scheme_lem_20 (schemesCurvesDef_814 k n m)
    (schemes_curves_eq_lem_706 k n m) ?_
  rintro ⟨a⟩
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inl a)), ?_⟩
  have h : schemeDef_82 (schemesCurvesDef_814 k n m) (ULift.up.{u, 0} (Sum.inl a))
      = AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a) :=
    schemes_curves_eq_lem_3332 k n m a
  exact h

theorem closed_prop_lem_34 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (schemesCurvesDef_276 k n m) := by
  refine closed_prop_of_scheme_lem_20 (R := CommRingCat.of k)
    (N := ULift.{u, 0} (Fin m)) (M := ULift.{u, 0} (Fin n ⊕ Fin m))
    (schemesCurvesDef_276 k n m) (schemes_curves_eq_lem_2390 k n m) ?_
  intro i
  refine ⟨AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} (Sum.inr i.down)), ?_⟩
  exact schemes_curves_eq_lem_1608 k n m (ULift.up.{u, 0} (Sum.inr i.down))

instance h_step_hyp_37858 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (schemesCurvesDef_814 k n m) :=
  closed_prop_lem_10 k n m

instance h_step_hyp_18024 (k : Type u) [Field k] (n m : ℕ) :
    IsClosedImmersion (schemesCurvesDef_276 k n m) :=
  closed_prop_lem_34 k n m

theorem schemes_curves_eq_of_scheme_lem_834 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ schemeDef_222 k (ULift.{u, 0} (Fin n)))
    (hf : f ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)) = q) :
    f ≫ schemesCurvesDef_814 k n m = AffineSpace.homOfVector q (schemeDef_86 n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · intro i
    obtain ⟨j⟩ := i
    rw [scheme_eq_lem_70, AffineSpace.homOfVector_appTop_coord, ← schemes_curves_eq_of_scheme_lem_966,
      schemes_curves_eq_lem_1188]
    cases j with
    | inl _ => rfl
    | inr _ => exact map_zero _

theorem schemes_curves_eq_of_scheme_lem_734 {k : Type u} [Field k] {Y : Scheme.{u}} (n m : ℕ)
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ schemeDef_222 k (ULift.{u, 0} (Fin m)))
    (hf : f ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin m)) = q) :
    f ≫ schemesCurvesDef_276 k n m = AffineSpace.homOfVector q (schemeDef_6 n m f) := by
  apply AffineSpace.hom_ext
  · simp [hf]
  · rintro ⟨j⟩
    rw [scheme_eq_lem_70, AffineSpace.homOfVector_appTop_coord]
    cases j with
    | inl a =>
        have h := schemes_curves_eq_zero_lem_58 k n m a
        rw [schemes_curves_eq_of_scheme_lem_966] at h
        rw [h, map_zero, schemes_curves_eq_zero_of_scheme_lem_24]
    | inr b =>
        have h := schemes_curves_eq_lem_3928 k n m b
        rw [schemes_curves_eq_of_scheme_lem_966] at h
        rw [h, schemes_curves_eq_of_scheme_lem_1146, schemes_curves_eq_of_scheme_lem_966]

theorem SchemesCurvesNs138.polynomial_rings_eq_lem_6 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) :
    SchemesCurvesNs138 (𝟙 X) s s := by
  refine ⟨rfl, fun i _ => 𝟙 (s.IsAbsEqPred4 i), by simp, fun i _ => ?_, fun i _ => ?_⟩
  · exact IsPullback.of_id_fst
  · simp

theorem schemes_curves_prop_of_scheme_lem_620 {X : Scheme.{u}} (s t : SchemesCurvesNs174 X)
    (h : SchemesCurvesNs566 (𝟙 X) s t) (hc : ∀ i : ℕ, i < t.length → t.center i ≠ ⊤) :
    s.SchemesCurvesNs26 t := by
  have : AlgebraicGeometry.Surjective (𝟙 X) := inferInstance
  exact SchemesCurvesNs138.convex_measure_mem_lem_14 (h.schemes_curves_prop_of_surj_scheme_lem_10 hc)
    (SchemesCurvesNs138.polynomial_rings_eq_lem_6 t)

private theorem schemes_curves_prop_lem_738 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n))) :=
  polynomial_rings_eq_of_mvpoly_poly_lem_560 k n

private theorem schemes_curves_prop_lem_1520 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u)
    [Field k] (n : ℕ) :
    SchemesCurvesNs108 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n))) [] := by
  have : AlgebraicGeometry.Smooth (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n))) := polynomial_rings_eq_of_mvpoly_poly_lem_560 k n
  exact ideal_prop_of_scheme_lem_2 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)))

def SchemesCurvesNs736.closedSchemeDef_6 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ schemeDef_222 k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (det_exists_lem_30 : SchemesCurvesNs420 (Scheme.Hom.ker e))
    (hcomp : e ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)) = p) :
    SchemesCurvesNs736 k Y p where
  schemeDef_56 := schemeDef_222 k (ULift.{u, 0} (Fin n))
  idealSchemeDef_48 := schemesCurvesDef_584 k (ULift.{u, 0} (Fin n))
  emb := e
  val_fld_3576 := by unfold schemeDef_222; infer_instance
  val_fld_2460 := schemes_curves_prop_lem_738 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n
  val_fld_3324 := by unfold schemesCurvesDef_584; infer_instance
  val_fld_5944 := by unfold schemesCurvesDef_584; infer_instance
  closed_fld := inferInstance
  val_fld_4150 := det_exists_lem_30
  comp_eq := hcomp
  val_fld_760 := schemes_curves_prop_lem_1520 polynomial_rings_eq_of_mvpoly_poly_lem_560 k n

@[simp]
theorem SchemesCurvesNs736.schemes_curves_eq_of_closed_scheme_lem_22 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} {p : Y ⟶ Spec (CommRingCat.of k)} (n : ℕ)
    (e : Y ⟶ schemeDef_222 k (ULift.{u, 0} (Fin n))) [IsClosedImmersion e]
    (det_exists_lem_30 : SchemesCurvesNs420 (Scheme.Hom.ker e))
    (hcomp : e ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin n)) = p) :
    (SchemesCurvesNs736.closedSchemeDef_6 polynomial_rings_eq_of_mvpoly_poly_lem_560 n e det_exists_lem_30 hcomp).schemeDef_56 =
      schemeDef_222 k (ULift.{u, 0} (Fin n)) :=
  rfl

end SchemesCurvesNs936

end
