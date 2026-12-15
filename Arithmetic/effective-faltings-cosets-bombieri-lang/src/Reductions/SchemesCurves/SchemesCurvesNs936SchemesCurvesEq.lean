import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_lem_3544 (k : Type u) [Field k] (m : ℕ) :
    idealDef_246 k m (∅ : Finset (Fin m)) = ⊥ := by
  rw [ideal_scheme_eq_lem_48]
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  ext U
  simp [Ideal.map_bot]

theorem ideal_scheme_eq_lem_62 (k : Type u) [Field k] (m : ℕ) (j : Fin m) :
    idealDef_246 k m {j} =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)}) := by
  have h : ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
      (({j} : Finset (Fin m)) : Set (Fin m))) =
      {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)} := by
    rw [Finset.coe_singleton, Set.image_singleton]
  rw [ideal_scheme_eq_lem_48, h]

def schemesCurvesDef_616 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    schemeDef_144 k m ⟶ schemeDef_144 k m :=
  AffineSpace.homOfVector (schemesCurvesDef_378 k m)
    (fun i : ULift.{u} (Fin m) =>
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem schemes_curves_eq_lem_2800 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    schemesCurvesDef_616 k m S s ≫ schemesCurvesDef_378 k m = schemesCurvesDef_378 k m := by
  apply AffineSpace.homOfVector_over

@[simp]
theorem schemes_curves_ne_lem_12 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (i : ULift.{u} (Fin m)) :
    (schemesCurvesDef_616 k m S s).appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  exact AffineSpace.homOfVector_appTop_coord ..

theorem schemes_curves_eq_lem_4078 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (schemesCurvesDef_616 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) *
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : (ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s := ⟨hj, hjs⟩
  rw [schemes_curves_ne_lem_12 k m S s (ULift.up j : ULift.{u} (Fin m)), if_pos hc]

theorem schemes_curves_eq_lem_2066 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) :
    (schemesCurvesDef_616 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : ¬ ((ULift.up s : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up s : ULift.{u} (Fin m)).down ≠ s) := by
    rintro ⟨-, h⟩
    exact h rfl
  rw [schemes_curves_ne_lem_12 k m S s (ULift.up s : ULift.{u} (Fin m)), if_neg hc]

theorem schemes_curves_eq_lem_2130 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (schemesCurvesDef_616 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) := by
  have hc : ¬ ((ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s) := fun h => hj h.1
  rw [schemes_curves_ne_lem_12 k m S s (ULift.up j : ULift.{u} (Fin m)), if_neg hc]

theorem schemes_curves_eq_lem_3774 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (idealDef_246 k m {j}).comap (schemesCurvesDef_616 k m S s) =
      idealDef_246 k m {j} * idealDef_246 k m {s} := by
  rw [ideal_scheme_eq_lem_62, ideal_scheme_eq_lem_62,
    Scheme.IdealSheafData.ideal_eq_lem_30,
    ← Scheme.IdealSheafData.ideal_eq_lem_222, Ideal.map_span, Set.image_singleton,
    schemes_curves_eq_lem_4078 k m S s j hj hjs,
    Ideal.span_singleton_mul_span_singleton]

theorem schemes_curves_eq_lem_3200 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    (idealDef_246 k m {s}).comap (schemesCurvesDef_616 k m S s) = idealDef_246 k m {s} := by
  rw [ideal_scheme_eq_lem_62, Scheme.IdealSheafData.ideal_eq_lem_30,
    Ideal.map_span, Set.image_singleton, schemes_curves_eq_lem_2066 k m S s]

theorem schemes_curves_eq_lem_3282 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (idealDef_246 k m {j}).comap (schemesCurvesDef_616 k m S s) = idealDef_246 k m {j} := by
  rw [ideal_scheme_eq_lem_62, Scheme.IdealSheafData.ideal_eq_lem_30,
    Ideal.map_span, Set.image_singleton, schemes_curves_eq_lem_2130 k m S s j hj]

theorem schemes_curves_eq_lem_1734 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    (idealDef_246 k m S).comap (schemesCurvesDef_616 k m S s) = idealDef_246 k m {s} := by
  have key : Ideal.map ((schemesCurvesDef_616 k m S s).appTop.hom)
      (Ideal.span
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m)))) =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      have hiS : i ∈ S := Finset.mem_coe.mp hi
      show (schemesCurvesDef_616 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ∈
          Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)}
      by_cases h : i = s
      · have h2 : (schemesCurvesDef_616 k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
          rw [h]
          exact schemes_curves_eq_lem_2066 k m S s
        rw [h2]
        exact Ideal.mem_span_singleton_self _
      · rw [schemes_curves_eq_lem_4078 k m S s i hiS h]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : (schemesCurvesDef_616 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) ∈
          ((schemesCurvesDef_616 k m S s).appTop.hom ''
            ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
              (S : Set (Fin m)))) :=
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hs))
      rw [schemes_curves_eq_lem_2066 k m S s] at hmem
      exact Ideal.subset_span hmem
  rw [ideal_scheme_eq_lem_48, Scheme.IdealSheafData.ideal_eq_lem_30, key,
    ideal_scheme_eq_lem_62]

theorem schemes_curves_eq_of_scheme_lem_344 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : SchemesCurvesNs632 p U m) (c₁ : SchemesCurvesNs632 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemesCurvesDef_616 k m S s = g ≫ c.map) (T : Finset (Fin m)) :
    (c.mvpolyPolyIdealDef_54 T).comap g =
      ((idealDef_246 k m T).comap (schemesCurvesDef_616 k m S s)).comap c₁.map := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, ← Scheme.IdealSheafData.comap_comp, ← hg,
    Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_eq_of_scheme_lem_622 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : SchemesCurvesNs632 p U m) (c₁ : SchemesCurvesNs632 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemesCurvesDef_616 k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (c.mvpolyPolyIdealDef_54 {j}).comap g = c₁.mvpolyPolyIdealDef_54 {j} * c₁.mvpolyPolyIdealDef_54 {s} := by
  rw [schemes_curves_eq_of_scheme_lem_344 c c₁ g hg {j},
    schemes_curves_eq_lem_3774 k m S s j hj hjs,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
  rfl

theorem schemes_curves_eq_of_scheme_lem_808 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : SchemesCurvesNs632 p U m) (c₁ : SchemesCurvesNs632 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemesCurvesDef_616 k m S s = g ≫ c.map) :
    (c.mvpolyPolyIdealDef_54 {s}).comap g = c₁.mvpolyPolyIdealDef_54 {s} := by
  rw [schemes_curves_eq_of_scheme_lem_344 c c₁ g hg {s},
    schemes_curves_eq_lem_3200 k m S s]
  rfl

theorem schemes_curves_eq_of_scheme_lem_490 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : SchemesCurvesNs632 p U m) (c₁ : SchemesCurvesNs632 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemesCurvesDef_616 k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∉ S) :
    (c.mvpolyPolyIdealDef_54 {j}).comap g = c₁.mvpolyPolyIdealDef_54 {j} := by
  rw [schemes_curves_eq_of_scheme_lem_344 c c₁ g hg {j},
    schemes_curves_eq_lem_3282 k m S s j hj]
  rfl

theorem schemes_curves_eq_of_scheme_lem_62 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : SchemesCurvesNs632 p U m) (c₁ : SchemesCurvesNs632 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemesCurvesDef_616 k m S s = g ≫ c.map) (hs : s ∈ S) :
    (c.mvpolyPolyIdealDef_54 S).comap g = c₁.mvpolyPolyIdealDef_54 {s} := by
  rw [schemes_curves_eq_of_scheme_lem_344 c c₁ g hg S,
    schemes_curves_eq_lem_1734 k m S s hs]
  rfl

end SchemesCurvesNs936

end
