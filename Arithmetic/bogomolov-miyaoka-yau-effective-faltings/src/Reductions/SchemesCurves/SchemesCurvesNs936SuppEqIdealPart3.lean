import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart7
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart61
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart4

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem supp_eq_of_ideal_scheme_lem_44 {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.range ⇑I.subschemeι.base = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]

private theorem schemes_curves_mem_of_ideal_supp_lem_10 {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2

private theorem ideal_scheme_eq_of_closed_lem_8 {A W : Scheme.{u}} (f : A ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsReduced A]
    (K : TopologicalSpace.Closeds ↥W)
    (hK : (K : Set ↥W) = closure (Set.range ⇑f.base))
    (hle : Scheme.Hom.ker f ≤ Scheme.IdealSheafData.vanishingIdeal K) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ≅ A,
      e.hom ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
  have hrange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base
      = (K : Set ↥W) := by
    rw [supp_eq_of_ideal_scheme_lem_44, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hle' : Scheme.Hom.ker f
      ≤ Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ⟶ A,
      ψ ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι :=
    ⟨IsClosedImmersion.lift f (Scheme.IdealSheafData.vanishingIdeal K).subschemeι hle',
      IsClosedImmersion.lift_fac _ _ hle'⟩
  have h_step_hyp_62152 : ∀ x, f.base (ψ.base x)
      = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x := by
    intro x
    show (ψ ≫ f).base x = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x
    rw [hψ]
  have hinj : Function.Injective ⇑f.base := f.isEmbedding.injective
  have hsurj : Function.Surjective ⇑ψ.base := by
    intro a
    have h1 : f.base a ∈ (K : Set ↥W) := by
      rw [hK]
      exact subset_closure (Set.mem_range_self a)
    rw [← hrange] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, hinj (by rw [h_step_hyp_62152 y]; exact hy)⟩
  have h_le_hyp_10134 : Set.range ⇑ψ.base = (Set.univ : Set ↥A) := hsurj.range_eq
  have : IsPreimmersion (ψ ≫ f) := by rw [hψ]; infer_instance
  have : IsPreimmersion ψ := IsPreimmersion.of_comp ψ f
  have : IsClosedImmersion ψ :=
    IsClosedImmersion.of_isPreimmersion ψ (by rw [h_le_hyp_10134]; exact isClosed_univ)
  have det_exists_lem_30 : Scheme.Hom.ker ψ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, h_le_hyp_10134, closure_univ]
    simp
  have : IsIso ψ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr det_exists_lem_30
  exact ⟨asIso ψ, hψ⟩

theorem schemes_curves_eq_of_closed_scheme_lem_24 {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (h : Set.range ⇑f.base = Set.range ⇑g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hA : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑f.base) :=
    Scheme.Hom.support_ker f
  have hB : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑g.base) := by
    rw [Scheme.Hom.support_ker f, h]
  have h_step_hyp_32 : (Scheme.Hom.ker g).support = (Scheme.Hom.ker f).support :=
    TopologicalSpace.Closeds.ext (by rw [Scheme.Hom.support_ker g, hB])
  obtain ⟨e₁, he₁⟩ := ideal_scheme_eq_of_closed_lem_8 f (Scheme.Hom.ker f).support hA
    (by rw [Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  obtain ⟨e₂, he₂⟩ := ideal_scheme_eq_of_closed_lem_8 g (Scheme.Hom.ker f).support hB
    (by rw [← h_step_hyp_32, Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hcomp : (e₁.symm ≪≫ e₂).hom = e₁.inv ≫ e₂.hom := rfl
  rw [hcomp, Category.assoc, he₂, ← he₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem schemes_curves_le_of_scheme_lem_110 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] :
    ∀ i ≤ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef,
      AlgebraicGeometry.IsNoetherian ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i) := by
  intro i hi
  have h := SchemesCurvesNs560.schemes_curves_prop_lem_1424
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 i hi
  rw [SchemesCurvesNs374.schemes_curves_eq_lem_1948] at h
  exact h

private theorem supp_mem_of_ideal_lem_22 {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (supp_iff_of_ideal_lem_2 I x).mp
    (schemes_curves_subset_of_ideal_lem_2 h 1 ((supp_iff_of_ideal_lem_2 J x).mpr hx))

private theorem supp_iff_of_ideal_scheme_lem_26 {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2

private theorem supp_mem_of_ideal_lem_30 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [supp_eq_of_ideal_scheme_lem_34] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [supp_eq_of_ideal_scheme_lem_34]
      exact hx
    exact h

private theorem closed_exists_of_irred_lem {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro polynomial_rings_eq_lem_148 hsub
      have h_step_hyp_7400 : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have h_step_hyp_24614 : IsClosed (g a) := polynomial_rings_eq_lem_148 a (List.mem_cons.mpr (Or.inl rfl))
      have h_closed_hyp_44 : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => polynomial_rings_eq_lem_148 t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ h_step_hyp_24614 h_closed_hyp_44 h_step_hyp_7400 with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, primeSpectrumIdealPrimeDef⟩ := ih (fun t ht => polynomial_rings_eq_lem_148 t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), primeSpectrumIdealPrimeDef⟩

private theorem schemes_curves_prop_of_ideal_scheme_lem_134 {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (schemeIdealSchemeDef_4 π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (schemeIdealSchemeDef_4 π Z J) := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_1100]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((schemeIdealSchemeDef_4 π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

private theorem supp_mem_of_ideal_lem_10 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (schemeIdealSchemeDef_4 π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (idealIdealSchemeDef_4 π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [supp_eq_of_ideal_scheme_lem_44]
    exact (supp_mem_of_ideal_lem_30 π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (supp_mem_of_ideal_lem_30 π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ idealSchemeDef_30 π Z J := by
    rw [supp_eq_of_ideal_scheme_lem_14]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(idealSchemeDef_30 π Z J).ι.base := by
    have h_eq_hyp_7306 : Set.range ⇑(idealSchemeDef_30 π Z J).ι.base
        = ((idealSchemeDef_30 π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (idealSchemeDef_30 π Z J).range_ι
    rw [h_eq_hyp_7306]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(schemeIdealSchemeDef_4 π Z J).base y' = x := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_1100]
    show ⇑(J.comap π).subschemeι.base (⇑(idealSchemeDef_30 π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((idealIdealSchemeDef_4 π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_282, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin

private def idealSchemeDef_56 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (j : ℕ) :
    (S.artinGaloisDef_40 j).IdealSheafData :=
  S.idealSchemeDef_8.ideal j

private theorem schemes_curves_eq_of_scheme_lem_70 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (j : ℕ)
    (hj : j < S.mvpolyPolySuppDef) :
    idealIdealSchemeDef_24 (S.idealDef_10 j) (S.idealDef_184 j) * idealSchemeDef_56 S (j + 1)
      = (idealSchemeDef_56 S j).comap (S.idealDef_10 j) :=
  S.idealSchemeDef_8.prop_fld_1732 j hj

private theorem schemes_curves_le_of_scheme_lem_98 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (j : ℕ)
    (hj : j < S.mvpolyPolySuppDef) : idealSchemeDef_56 S j ≤ S.idealDef_184 j :=
  (schemes_curves_iff_of_ideal_scheme_lem_12 _ _).mp (S.idealSchemeDef_8.val_fld_4044 j hj)

private theorem schemes_curves_eq_lem_3014 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (j : ℕ)
    (hj : j < S.mvpolyPolySuppDef) :
    S.boundary_2 (j + 1)
      = List.map (idealIdealSchemeDef_4 (S.idealDef_10 j) (S.idealDef_184 j)) (S.boundary_2 j)
        ++ [idealIdealSchemeDef_24 (S.idealDef_10 j) (S.idealDef_184 j)] :=
  S.idealSchemeDef_8.prop_fld_34 j hj

private theorem supp_iff_of_scheme_lem_2 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) (j : ℕ)
    (x : ↥(S.artinGaloisDef_40 j)) :
    x ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 j).base ↔ x ∈ (S.idealDef_222 j).support := by
  have h : Set.range ⇑(S.IsSchemesCurvesLePred14 j).base
      = (((S.idealDef_222 j).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 j))
          : Set ↥(S.artinGaloisDef_40 j)) := by
    rw [S.schemes_curves_eq_lem_3502 j]
    exact supp_eq_of_ideal_scheme_lem_44 _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.idealDef_222 j).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 j))
        : Set ↥(S.artinGaloisDef_40 j)) := hx
    rw [← h] at h2
    exact h2

private theorem supp_mem_of_scheme_lem {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (hbase : ∀ x : ↥(S.artinGaloisDef_40 0), x ∈ (idealSchemeDef_56 S 0).support →
      x ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 0).base) :
    ∀ j ≤ S.mvpolyPolySuppDef, ∀ x : ↥(S.artinGaloisDef_40 j), x ∈ (idealSchemeDef_56 S j).support →
      x ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 j).base ∨ ∃ E ∈ S.boundary_2 j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have h_lt_hyp_788 : j < S.mvpolyPolySuppDef := hj
      have h_supp_mem_hyp_60 : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 (j + 1)) := hN (j + 1) hj
      have h_step_hyp_17400 : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (j + 1)) := inferInstance
      have hxp : x ∈ (idealIdealSchemeDef_24 (S.idealDef_10 j) (S.idealDef_184 j)
          * idealSchemeDef_56 S (j + 1)).support :=
        (supp_iff_of_ideal_scheme_lem_26 (idealIdealSchemeDef_24 (S.idealDef_10 j) (S.idealDef_184 j))
          (idealSchemeDef_56 S (j + 1)) x).mpr (Or.inr hx)
      rw [schemes_curves_eq_of_scheme_lem_70 S j h_lt_hyp_788] at hxp
      have hx1 : ⇑(S.idealDef_10 j).base x ∈ (idealSchemeDef_56 S j).support :=
        (supp_mem_of_ideal_lem_30 (S.idealDef_10 j) (idealSchemeDef_56 S j) x).mp hxp
      by_cases h_step_hyp_41356 : x ∈ (idealIdealSchemeDef_24 (S.idealDef_10 j) (S.idealDef_184 j)).support
      · have h_mem_hyp_2744 : idealIdealSchemeDef_24 (S.idealDef_10 j) (S.idealDef_184 j) ∈ S.boundary_2 (j + 1) := by
          rw [schemes_curves_eq_lem_3014 S j h_lt_hyp_788]
          simp
        exact Or.inr ⟨_, h_mem_hyp_2744, h_step_hyp_41356⟩
      · have hnc : ⇑(S.idealDef_10 j).base x ∉ (S.idealDef_184 j).support := by
          intro hc
          apply h_step_hyp_41356
          have core_arithmetic_eq_lem_23628 : x ∈ ((S.idealDef_184 j).comap (S.idealDef_10 j)).support :=
            (supp_mem_of_ideal_lem_30 (S.idealDef_10 j) (S.idealDef_184 j) x).mpr hc
          rw [schemes_curves_eq_of_ideal_scheme_lem_404]
          exact core_arithmetic_eq_lem_23628
        rcases ih (le_of_lt h_lt_hyp_788) (⇑(S.idealDef_10 j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.idealDef_10 j).base x ∈ (S.idealDef_222 j).support :=
            (supp_iff_of_scheme_lem_2 S j _).mp hA
          have h2 := supp_mem_of_ideal_lem_10 (S.idealDef_10 j) (S.idealDef_184 j)
            (S.idealDef_222 j)
            (schemes_curves_prop_of_ideal_scheme_lem_134 (S.idealDef_10 j) (S.idealDef_184 j)
              (S.idealDef_222 j)) x h1 hnc
          refine (supp_iff_of_scheme_lem_2 S (j + 1) x).mpr ?_
          rw [S.schemes_curves_eq_lem_2458 j]
          exact h2
        · have h_mem_hyp_2744 : idealIdealSchemeDef_4 (S.idealDef_10 j) (S.idealDef_184 j) E
              ∈ S.boundary_2 (j + 1) := by
            rw [schemes_curves_eq_lem_3014 S j h_lt_hyp_788]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have h_mem_hyp_668 := supp_mem_of_ideal_lem_10 (S.idealDef_10 j) (S.idealDef_184 j) E
            (schemes_curves_prop_of_ideal_scheme_lem_134 (S.idealDef_10 j) (S.idealDef_184 j) E) x hxE hnc
          exact Or.inr ⟨_, h_mem_hyp_2744, h_mem_hyp_668⟩

private theorem schemes_curves_prop_of_supp_scheme_lem_4 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (hsupp : ∀ j ≤ S.mvpolyPolySuppDef, ∀ x : ↥(S.artinGaloisDef_40 j), x ∈ (idealSchemeDef_56 S j).support →
      x ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 j).base ∨ ∃ E ∈ S.boundary_2 j, x ∈ E.support)
    (artin_galois_eq_lem_782 : ∀ j ≤ S.mvpolyPolySuppDef, ∀ C ∈ irreducibleComponents ↥(S.schemeDef_268 j), ∀ E ∈ S.boundary_2 j,
      ¬ (⇑(S.IsSchemesCurvesLePred14 j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 j)) : Set ↥(S.artinGaloisDef_40 j)))) :
    S.IsClosedSchemeExistsPred4 := by
  intro i hi
  have h_step_hyp_28792 : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 i) := hN i hi.le
  have h_step_hyp_60560 : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 i) := inferInstance
  have h_mem_hyp_2742 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_1030 i h_step_hyp_60560
  have h_le_hyp_1310 : AlgebraicGeometry.Smooth
      ((S.idealDef_184 i).subschemeι ≫ S.schemesCurvesDef_80 i) := S.idealSchemeDef_8.schemes_curves_prop_lem_246 i hi
  have h_step_hyp_2266 : AlgebraicGeometry.IsReduced (S.idealDef_184 i).subscheme :=
    schemes_curves_prop_of_scheme_lem_508 ((S.idealDef_184 i).subschemeι ≫ S.schemesCurvesDef_80 i) h_le_hyp_1310
  have h_eq_hyp_4796 : TopologicalSpace.NoetherianSpace ↥(S.idealDef_184 i).subscheme := inferInstance
  have h_step_hyp_10996 : Set.range ⇑(S.IsSchemesCurvesLePred14 i).base
      = (((S.idealDef_222 i).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i))
          : Set ↥(S.artinGaloisDef_40 i)) := by
    rw [S.schemes_curves_eq_lem_3502 i]
    exact supp_eq_of_ideal_scheme_lem_44 _
  have h_step_hyp_16662 : Set.range ⇑((S.idealDef_184 i).subschemeι).base
      = (((S.idealDef_184 i).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i))
          : Set ↥(S.artinGaloisDef_40 i)) :=
    supp_eq_of_ideal_scheme_lem_44 _
  have hdom : ∀ x : ↥(S.idealDef_184 i).subscheme,
      IsDomain (((S.idealDef_184 i).subscheme).presheaf.stalk x) := fun x =>
    schemes_curves_prop_of_scheme_lem_610 ((S.idealDef_184 i).subschemeι ≫ S.schemesCurvesDef_80 i) h_le_hyp_1310 x
  have h_step_hyp_19000 : ⇑(S.IsSchemesCurvesLePred14 i).base '' S.schemesCurvesDef_544 i
      ⊆ Set.range ⇑((S.idealDef_184 i).subschemeι).base := by
    rw [h_step_hyp_16662]
    exact S.supp_subset_lem_36 i
  have h_closed_hyp_112 : IsClosed (Set.range ⇑(S.IsSchemesCurvesLePred14 i).base ∪
      ⋃ E ∈ S.boundary_2 i,
        ((E.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) : Set ↥(S.artinGaloisDef_40 i))) := by
    refine IsClosed.union ?_ ?_
    · rw [h_step_hyp_10996]
      exact ((S.idealDef_222 i).support).2
    · exact Set.Finite.isClosed_biUnion (S.boundary_2 i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.IsSuppAbsIffPred2 i,
      ⇑((S.idealDef_184 i).subschemeι).base ⁻¹' (⇑(S.IsSchemesCurvesLePred14 i).base '' C)
        ∈ irreducibleComponents ↥(S.idealDef_184 i).subscheme := by
    intro C hC
    obtain ⟨h_step_hyp_61598, h_subset_hyp_152⟩ := (S.supp_iff_lem_74 i C).mp hC
    have h_step_hyp_6472 : IsIrreducible (⇑(S.IsSchemesCurvesLePred14 i).base '' C) :=
      h_step_hyp_61598.1.image _ ((S.IsSchemesCurvesLePred14 i).continuous).continuousOn
    have h_step_hyp_58724 : ⇑(S.IsSchemesCurvesLePred14 i).base '' C
        ⊆ Set.range ⇑((S.idealDef_184 i).subschemeι).base := by
      rw [h_step_hyp_16662]
      exact h_subset_hyp_152
    refine ⟨irred_prop_lem_18
      ((S.idealDef_184 i).subschemeι.isEmbedding) h_step_hyp_6472 h_step_hyp_58724, ?_⟩
    intro s hs hKs
    have h_card_le_hyp_414 : ⇑((S.idealDef_184 i).subschemeι).base ''
        (⇑((S.idealDef_184 i).subschemeι).base ⁻¹' (⇑(S.IsSchemesCurvesLePred14 i).base '' C))
        = ⇑(S.IsSchemesCurvesLePred14 i).base '' C := Set.image_preimage_eq_of_subset h_step_hyp_58724
    have h_irred_hyp_84 : IsIrreducible (closure (⇑((S.idealDef_184 i).subschemeι).base '' s)) :=
      (hs.image _ (((S.idealDef_184 i).subschemeι).continuous).continuousOn).closure
    have h_step_hyp_11098 : ⇑(S.IsSchemesCurvesLePred14 i).base '' C
        ⊆ closure (⇑((S.idealDef_184 i).subschemeι).base '' s) := by
      rw [← h_card_le_hyp_414]
      exact (Set.image_mono hKs).trans subset_closure
    have h_step_hyp_10392 : ⇑((S.idealDef_184 i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.IsSchemesCurvesLePred14 i).base ∪
          ⋃ E ∈ S.boundary_2 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) : Set ↥(S.artinGaloisDef_40 i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.idealDef_184 i).subschemeι).base w ∈ (S.idealDef_184 i).support := by
        have h0 : ⇑((S.idealDef_184 i).subschemeι).base w
            ∈ (((S.idealDef_184 i).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i))
                : Set ↥(S.artinGaloisDef_40 i)) := by
          rw [← h_step_hyp_16662]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.idealDef_184 i).subschemeι).base w ∈ (idealSchemeDef_56 S i).support :=
        supp_mem_of_ideal_lem_22 (schemes_curves_le_of_scheme_lem_98 S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have h_step_hyp_11128 : closure (⇑((S.idealDef_184 i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.IsSchemesCurvesLePred14 i).base ∪
          ⋃ E ∈ S.boundary_2 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) : Set ↥(S.artinGaloisDef_40 i)) :=
      (IsClosed.closure_subset_iff h_closed_hyp_112).mpr h_step_hyp_10392
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp h_irred_hyp_84.2 _ _
        (by rw [h_step_hyp_10996]; exact ((S.idealDef_222 i).support).2)
        (Set.Finite.isClosed_biUnion (S.boundary_2 i).finite_toSet (fun E _ => (E.support).2))
        h_step_hyp_11128 with h_mem_hyp_3830 | h_mem_hyp_3830
    · have hG := h_step_hyp_61598.2
        (irred_prop_lem_18 ((S.IsSchemesCurvesLePred14 i).isEmbedding) h_irred_hyp_84 h_mem_hyp_3830)
        (fun z hz => h_step_hyp_11098 (Set.mem_image_of_mem _ hz))
      have h_step_hyp_51402 : closure (⇑((S.idealDef_184 i).subschemeι).base '' s)
          ⊆ ⇑(S.IsSchemesCurvesLePred14 i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset h_mem_hyp_3830]
        exact Set.image_mono hG
      intro z hz
      exact h_step_hyp_51402 (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFE⟩ := closed_exists_of_irred_lem h_irred_hyp_84
        (fun E : (S.artinGaloisDef_40 i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) : Set ↥(S.artinGaloisDef_40 i)))
        (S.boundary_2 i) (fun E _ => (E.support).2) h_mem_hyp_3830
      exact ((artin_galois_eq_lem_782 i hi.le C h_step_hyp_61598 E hE) (h_step_hyp_11098.trans hFE)).elim
  have h_step_hyp_40350 : ⇑((S.idealDef_184 i).subschemeι).base ⁻¹'
      (⇑(S.IsSchemesCurvesLePred14 i).base '' S.schemesCurvesDef_544 i)
      = ⋃₀ ((fun C : Set ↥(S.schemeDef_268 i) =>
          ⇑((S.idealDef_184 i).subschemeι).base ⁻¹' (⇑(S.IsSchemesCurvesLePred14 i).base '' C))
            '' S.IsSuppAbsIffPred2 i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.closed_eq_lem_30 i] at hw
      obtain ⟨C, hC, h_step_hyp_59352⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, h_step_hyp_59352, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, h_step_hyp_59352, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.closed_eq_lem_30 i]
      exact ⟨C, hC, h_step_hyp_59352⟩
  have h_step_hyp_16762 : IsOpen (⇑((S.idealDef_184 i).subschemeι).base ⁻¹'
      (⇑(S.IsSchemesCurvesLePred14 i).base '' S.schemesCurvesDef_544 i)) := by
    rw [h_step_hyp_40350]
    refine schemes_curves_prop_of_disjoint_lem _ ?_
    · intro PolynomialRingsNs988 h_le_hyp_12500 W hW h_step_hyp_51678
      obtain ⟨C, hC, rfl⟩ := h_le_hyp_12500
      rw [Set.disjoint_left]
      intro z matrix_linear_eq_lem_13028 hz2
      have h_eq_hyp_672 := schemes_curves_eq_of_scheme_lem_1096 _ hdom (hcomp C hC) hW matrix_linear_eq_lem_13028 hz2
      refine h_step_hyp_51678 ?_
      rw [← h_eq_hyp_672]
      exact ⟨C, hC, rfl⟩
  have h_closed_hyp_98 : Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 i).base := by
    refine ⟨(S.IsSchemesCurvesLePred14 i).isEmbedding, ?_⟩
    rw [h_step_hyp_10996]
    exact ((S.idealDef_222 i).support).2
  have h_closed_hyp_2 : IsClosed (⇑((S.idealDef_184 i).subschemeι).base ⁻¹'
      (⇑(S.IsSchemesCurvesLePred14 i).base '' S.schemesCurvesDef_544 i)) :=
    (h_closed_hyp_98.isClosedMap _ (S.closed_prop_lem_30 i)).preimage
      ((S.idealDef_184 i).subschemeι).continuous
  obtain ⟨U, h_step_hyp_46714⟩ : ∃ U : ((S.idealDef_184 i).subscheme).Opens,
      (U : Set ↥(S.idealDef_184 i).subscheme)
        = ⇑((S.idealDef_184 i).subschemeι).base ⁻¹'
          (⇑(S.IsSchemesCurvesLePred14 i).base '' S.schemesCurvesDef_544 i) :=
    ⟨⟨_, h_step_hyp_16762⟩, rfl⟩
  have h_closed_hyp_44 : IsClosed ((U : Set ↥(S.idealDef_184 i).subscheme)) := by
    rw [h_step_hyp_46714]
    exact h_closed_hyp_2
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.closed_prop_of_scheme_lem_38 U h_closed_hyp_44
  have : AlgebraicGeometry.IsReduced (S.idealSchemeDef_72 i).subscheme := by
    rw [S.ideal_scheme_eq_lem_64 i]
    exact Scheme.IdealSheafData.ideal_scheme_prop_lem _ _
  have h_step_hyp_44612 : Set.range ⇑(S.schemesCurvesDef_642 i).base = S.schemesCurvesDef_544 i := by
    have h1 : Set.range ⇑(S.schemesCurvesDef_642 i).base
        = (((S.idealSchemeDef_72 i).support : TopologicalSpace.Closeds ↥(S.schemeDef_268 i))
            : Set ↥(S.schemeDef_268 i)) := supp_eq_of_ideal_scheme_lem_44 _
    rw [h1, S.ideal_scheme_eq_lem_64 i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.schemes_curves_eq_lem_754 i]
  have hrf : Set.range ⇑(S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i).base
      = ⇑(S.IsSchemesCurvesLePred14 i).base '' S.schemesCurvesDef_544 i := by
    rw [Scheme.Hom.schemes_curves_eq_of_scheme_lem_816, h_step_hyp_44612]
  have h_poly_hyp_18 : Set.range ⇑U.ι.base = (U : Set ↥(S.idealDef_184 i).subscheme) := U.range_ι
  have h_step_hyp_53530 : Set.range ⇑(U.ι ≫ (S.idealDef_184 i).subschemeι).base
      = ⇑(S.IsSchemesCurvesLePred14 i).base '' S.schemesCurvesDef_544 i := by
    rw [Scheme.Hom.schemes_curves_eq_of_scheme_lem_816, h_poly_hyp_18, h_step_hyp_46714]
    exact Set.image_preimage_eq_of_subset h_step_hyp_19000
  obtain ⟨e, he⟩ := schemes_curves_eq_of_closed_scheme_lem_24 (S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i)
    (U.ι ≫ (S.idealDef_184 i).subschemeι) (hrf.trans h_step_hyp_53530.symm)
  exact ⟨U, h_closed_hyp_44, e, he⟩

private theorem schemes_curves_prop_of_scheme_lem_682 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] :
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsClosedSchemeExistsPred4 := by
  have hN := schemes_curves_le_of_scheme_lem_110 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492
  have h_lt_hyp_850 :
      IsClosed (Set.range ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 0).base) := by
    rw [(SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemes_curves_eq_lem_3502 0, supp_eq_of_ideal_scheme_lem_44]
    exact (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_222 0).support).2
  have heq : idealSchemeDef_56 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 0).base, h_lt_hyp_850⟩ :
          TopologicalSpace.Closeds ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 0)) :=
    SchemesCurvesNs368.ideal_scheme_eq_of_closed_lem_6
      (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) A h_lt_hyp_850
  have hbase : ∀ x : ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 0),
      x ∈ (idealSchemeDef_56 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) 0).support →
        x ∈ Set.range ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 0).base := by
    intro x hx
    rw [heq] at hx
    exact schemes_curves_mem_of_ideal_supp_lem_10 _ x hx
  refine schemes_curves_prop_of_supp_scheme_lem_4 _ hN (supp_mem_of_scheme_lem _ hN hbase) ?_
  intro j hj C hC E hE
  exact SchemesCurvesNs368.supp_subset_of_ideal_lem_6
    (schemeDef_188 h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) A j hj C hC E hE

theorem schemes_curves_prop_lem_1494 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred46 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _ i hi
  obtain ⟨T, h_closed_hyp_58, e, he⟩ := schemes_curves_prop_of_scheme_lem_682 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i hi
  have h_step_hyp_26332 : AlgebraicGeometry.Smooth
      (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealDef_184 i).subschemeι
        ≫ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_80 i) :=
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).idealSchemeDef_8.schemes_curves_prop_lem_246 i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.closed_prop_of_scheme_lem_38 T h_closed_hyp_58
  have key := congrArg
    (fun m => m ≫ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_80 i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance

theorem schemes_curves_prop_lem_386 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) :
    IsSchemesCurvesPropPred36 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  exact schemes_curves_prop_of_scheme_lem_682 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492

end SchemesCurvesNs936

end
