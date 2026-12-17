import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace AuxNs6572

theorem finset_eq_lem_152 (k : Type u) [Field k] (m : ℕ) :
    schemeSheafIdealDef k m (∅ : Finset (Fin m)) = ⊥ := by
  rw [scheme_sheaf_of_finset_lem]
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  ext U
  simp [Ideal.map_bot]

theorem scheme_sheaf_lem_19 (k : Type u) [Field k] (m : ℕ) (j : Fin m) :
    schemeSheafIdealDef k m {j} =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)}) := by
  have h : ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
      (({j} : Finset (Fin m)) : Set (Fin m))) =
      {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)} := by
    rw [Finset.coe_singleton, Set.image_singleton]
  rw [scheme_sheaf_of_finset_lem, h]

def schemeFinsetDef_3 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    schemeDef_157 k m ⟶ schemeDef_157 k m :=
  AffineSpace.homOfVector (schemeDef_107 k m)
    (fun i : ULift.{u} (Fin m) =>
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem eq_of_finset_lem_298 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    schemeFinsetDef_3 k m S s ≫ schemeDef_107 k m = schemeDef_107 k m := by
  apply AffineSpace.homOfVector_over

@[simp]
theorem scheme_ne_of_finset_lem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (i : ULift.{u} (Fin m)) :
    (schemeFinsetDef_3 k m S s).appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  exact AffineSpace.homOfVector_appTop_coord ..

theorem scheme_of_finset_lem_6 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (schemeFinsetDef_3 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) *
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : (ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s := ⟨hj, hjs⟩
  rw [scheme_ne_of_finset_lem k m S s (ULift.up j : ULift.{u} (Fin m)), if_pos hc]

theorem scheme_of_finset_lem_2 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) :
    (schemeFinsetDef_3 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : ¬ ((ULift.up s : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up s : ULift.{u} (Fin m)).down ≠ s) := by
    rintro ⟨-, h⟩
    exact h rfl
  rw [scheme_ne_of_finset_lem k m S s (ULift.up s : ULift.{u} (Fin m)), if_neg hc]

theorem scheme_of_finset_lem_3 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (schemeFinsetDef_3 k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) := by
  have hc : ¬ ((ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s) := fun h => hj h.1
  rw [scheme_ne_of_finset_lem k m S s (ULift.up j : ULift.{u} (Fin m)), if_neg hc]

theorem comap_of_finset_lem_3 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (schemeSheafIdealDef k m {j}).comap (schemeFinsetDef_3 k m S s) =
      schemeSheafIdealDef k m {j} * schemeSheafIdealDef k m {s} := by
  rw [scheme_sheaf_lem_19, scheme_sheaf_lem_19,
    Scheme.IdealSheafData.comap_eq_of_ideal_lem,
    ← Scheme.IdealSheafData.eq_of_ideal_lem_44, Ideal.map_span, Set.image_singleton,
    scheme_of_finset_lem_6 k m S s j hj hjs,
    Ideal.span_singleton_mul_span_singleton]

theorem comap_eq_of_finset_lem_7 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    (schemeSheafIdealDef k m {s}).comap (schemeFinsetDef_3 k m S s) = schemeSheafIdealDef k m {s} := by
  rw [scheme_sheaf_lem_19, Scheme.IdealSheafData.comap_eq_of_ideal_lem,
    Ideal.map_span, Set.image_singleton, scheme_of_finset_lem_2 k m S s]

theorem comap_eq_of_finset_lem_8 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (schemeSheafIdealDef k m {j}).comap (schemeFinsetDef_3 k m S s) = schemeSheafIdealDef k m {j} := by
  rw [scheme_sheaf_lem_19, Scheme.IdealSheafData.comap_eq_of_ideal_lem,
    Ideal.map_span, Set.image_singleton, scheme_of_finset_lem_3 k m S s j hj]

theorem comap_eq_of_finset_lem_5 (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    (schemeSheafIdealDef k m S).comap (schemeFinsetDef_3 k m S s) = schemeSheafIdealDef k m {s} := by
  have key : Ideal.map ((schemeFinsetDef_3 k m S s).appTop.hom)
      (Ideal.span
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m)))) =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      have hiS : i ∈ S := Finset.mem_coe.mp hi
      show (schemeFinsetDef_3 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ∈
          Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)}
      by_cases h : i = s
      · have h2 : (schemeFinsetDef_3 k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
          rw [h]
          exact scheme_of_finset_lem_2 k m S s
        rw [h2]
        exact Ideal.mem_span_singleton_self _
      · rw [scheme_of_finset_lem_6 k m S s i hiS h]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : (schemeFinsetDef_3 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) ∈
          ((schemeFinsetDef_3 k m S s).appTop.hom ''
            ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
              (S : Set (Fin m)))) :=
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hs))
      rw [scheme_of_finset_lem_2 k m S s] at hmem
      exact Ideal.subset_span hmem
  rw [scheme_sheaf_of_finset_lem, Scheme.IdealSheafData.comap_eq_of_ideal_lem, key,
    scheme_sheaf_lem_19]

theorem comap_of_scheme_finset_lem_2 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : AuxNs4495 p U m) (c₁ : AuxNs4495 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemeFinsetDef_3 k m S s = g ≫ c.map) (T : Finset (Fin m)) :
    (c.finsetDef_119 T).comap g =
      ((schemeSheafIdealDef k m T).comap (schemeFinsetDef_3 k m S s)).comap c₁.map := by
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, ← Scheme.IdealSheafData.comap_comp, ← hg,
    Scheme.IdealSheafData.comap_comp]

theorem comap_eq_of_scheme_finset_lem_6 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : AuxNs4495 p U m) (c₁ : AuxNs4495 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemeFinsetDef_3 k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (c.finsetDef_119 {j}).comap g = c₁.finsetDef_119 {j} * c₁.finsetDef_119 {s} := by
  rw [comap_of_scheme_finset_lem_2 c c₁ g hg {j},
    comap_of_finset_lem_3 k m S s j hj hjs,
    Scheme.IdealSheafData.aux_sym_10190]
  rfl

theorem comap_eq_of_scheme_finset_lem_7 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : AuxNs4495 p U m) (c₁ : AuxNs4495 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemeFinsetDef_3 k m S s = g ≫ c.map) :
    (c.finsetDef_119 {s}).comap g = c₁.finsetDef_119 {s} := by
  rw [comap_of_scheme_finset_lem_2 c c₁ g hg {s},
    comap_eq_of_finset_lem_7 k m S s]
  rfl

theorem comap_eq_of_scheme_finset_lem_4 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : AuxNs4495 p U m) (c₁ : AuxNs4495 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemeFinsetDef_3 k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∉ S) :
    (c.finsetDef_119 {j}).comap g = c₁.finsetDef_119 {j} := by
  rw [comap_of_scheme_finset_lem_2 c c₁ g hg {j},
    comap_eq_of_finset_lem_8 k m S s j hj]
  rfl

theorem comap_eq_of_scheme_finset_lem {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : AuxNs4495 p U m) (c₁ : AuxNs4495 p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ schemeFinsetDef_3 k m S s = g ≫ c.map) (hs : s ∈ S) :
    (c.finsetDef_119 S).comap g = c₁.finsetDef_119 {s} := by
  rw [comap_of_scheme_finset_lem_2 c c₁ g hg S,
    comap_eq_of_finset_lem_5 k m S s hs]
  rfl

end AuxNs6572

end
