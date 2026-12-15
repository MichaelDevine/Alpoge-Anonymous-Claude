import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart61
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNonempty
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart4
import Reductions.SchemesCurves.SchemesCurvesNs936SuppLtPred2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves920
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_884 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem scheme_prop_lem_16 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f] (x : ↥A) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  infer_instance

namespace SchemesCurvesNs374

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492)

private theorem supp_scheme_mem_lem {W Z : Scheme.{u}} (g : W ⟶ Z) (q : ↥W) :
    g.base q ∈ ((AlgebraicGeometry.Scheme.Hom.ker g).support : Set ↥Z) := by
  have hle : AlgebraicGeometry.Scheme.Hom.ker
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι ≤
      AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _)
  have hfac : AlgebraicGeometry.IsClosedImmersion.lift
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle ≫
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι = g :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact ⟨(AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle).base q, by
    rw [← schemes_curves_eq_of_scheme_lem_884, hfac]⟩

theorem supp_mem_lem_16 (i : ℕ) (p : ↥(S.schemeDef_268 i))
    (hp : p ∈ ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)))
    (hmem : (S.IsSchemesCurvesLePred14 i).base p ∈ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) :
    p ∈ (((S.idealSchemeDef_58 i).support : TopologicalSpace.Closeds ↥(S.schemeDef_268 i)) :
      Set ↥(S.schemeDef_268 i)) := by
  have hU : p ∈ S.schemesCurvesDef_792 i := hp
  have htrace : p ∈ ((S.idealDef_92 i).support : Set ↥(S.schemeDef_268 i)) := by
    rw [S.schemes_curves_eq_lem_4096 i]
    exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hmem
  have polynomial_rings_eq_lem_1442 : (⟨p, hU⟩ : ↥(S.schemesCurvesDef_792 i)) ∈
      ((((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).support :
        TopologicalSpace.Closeds ↥(S.schemesCurvesDef_792 i).toScheme) :
        Set ↥(S.schemesCurvesDef_792 i).toScheme) :=
    Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr htrace
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at polynomial_rings_eq_lem_1442
  obtain ⟨q, hq⟩ := polynomial_rings_eq_lem_1442
  have h_eq_hyp_1326 := supp_scheme_mem_lem
    (((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι ≫ (S.schemesCurvesDef_792 i).ι) q
  rw [schemes_curves_eq_of_scheme_lem_884, hq] at h_eq_hyp_1326
  rw [S.scheme_eq_lem_4 i]
  exact h_eq_hyp_1326

private theorem schemes_curves_mem_lem_248
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (hopen : ∀ j < S.mvpolyPolySuppDef, IsOpen (S.schemesCurvesDef_544 j))
    (h_step_hyp_60468 : S.IsSuppLtPred2) :
    ∀ (i : ℕ), i ≤ S.mvpolyPolySuppDef → ∀ p : ↥(S.schemeDef_268 i),
      ¬ S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred i ((S.IsSchemesCurvesLePred14 i).base p) →
      (S.schemesCurvesDef_328 i ≫ S.schemesCurvesDef_364).base p ∈
        ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have h_eq_hyp_2344 : ∀ m, m ≤ S.mvpolyPolySuppDef → TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 m) := by
    intro m hm
    have := hN m hm
    infer_instance
  intro i
  induction i with
  | zero =>
      intro _ p hp
      exact absurd (S.schemesCurvesDef_384.supp_iff_lem_24 _) hp
  | succ j ih =>
      intro hj p hp
      have h_lt_hyp_788 : j < S.mvpolyPolySuppDef := Nat.lt_of_succ_le hj
      have h_le_hyp_950 : j ≤ S.mvpolyPolySuppDef := Nat.le_of_lt h_lt_hyp_788
      have hnj : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 j) := h_eq_hyp_2344 j h_le_hyp_950
      have h_step_hyp_62530 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 j) :=
        S.schemes_curves_prop_lem_114 j
      have h_step_hyp_34108 : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (j + 1)) := h_eq_hyp_2344 (j + 1) hj
      have key : (S.IsSchemesCurvesLePred14 j).base ((S.schemesCurvesDef_570 j).base p)
          = (S.idealDef_10 j).base ((S.IsSchemesCurvesLePred14 (j + 1)).base p) := by
        have h : (S.schemesCurvesDef_570 j ≫ S.IsSchemesCurvesLePred14 j).base p
            = (S.IsSchemesCurvesLePred14 (j + 1) ≫ S.idealDef_10 j).base p := by
          rw [S.schemes_curves_eq_lem_3074 j]
        simpa using h
      have h_step_hyp_8128 : (S.schemesCurvesDef_328 (j + 1) ≫ S.schemesCurvesDef_364).base p
          = (S.schemesCurvesDef_328 j ≫ S.schemesCurvesDef_364).base ((S.schemesCurvesDef_570 j).base p) := by
        simp
      rw [h_step_hyp_8128]
      by_cases hc : (S.idealDef_10 j).base ((S.IsSchemesCurvesLePred14 (j + 1)).base p) ∈
          ((S.idealDef_184 j).support : Set ↥(S.artinGaloisDef_40 j))
      · have hfc : (S.schemesCurvesDef_570 j).base p ∈
            ((S.schemesCurvesDef_792 j : (S.schemeDef_268 j).Opens) : Set ↥(S.schemeDef_268 j)) :=
          S.schemes_curves_subset_lem_6 j h_lt_hyp_788 h_step_hyp_62530 h_step_hyp_34108 (hopen j h_lt_hyp_788) ⟨p, rfl⟩
        have hmem : (S.IsSchemesCurvesLePred14 j).base ((S.schemesCurvesDef_570 j).base p) ∈
            ((S.idealDef_184 j).support : Set ↥(S.artinGaloisDef_40 j)) := by
          rw [key]
          exact hc
        exact h_step_hyp_60468 j h_lt_hyp_788 ((S.schemesCurvesDef_570 j).base p)
          (S.supp_mem_lem_16 j ((S.schemesCurvesDef_570 j).base p)
            hfc hmem)
      · refine ih h_le_hyp_950 ((S.schemesCurvesDef_570 j).base p) ?_
        intro polynomial_rings_eq_lem_148
        have h_step_hyp_48136 : S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred j ((S.idealDef_10 j).base ((S.IsSchemesCurvesLePred14 (j + 1)).base p)) := by
          rw [← key]
          exact polynomial_rings_eq_lem_148
        exact hp ((S.schemesCurvesDef_384.supp_iff_lem_76 j ((S.IsSchemesCurvesLePred14 (j + 1)).base p)).mpr ⟨hc, h_step_hyp_48136⟩)

theorem schemes_curves_mem_lem_382 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (hopen : ∀ j < S.mvpolyPolySuppDef, IsOpen (S.schemesCurvesDef_544 j))
    (h_step_hyp_60468 : S.IsSuppLtPred2)
    (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) (p : ↥(S.schemeDef_268 i))
    (hp : ¬ S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred i ((S.IsSchemesCurvesLePred14 i).base p)) :
    (S.schemesCurvesDef_328 i ≫ S.schemesCurvesDef_364).base p ∈
      ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) :=
  schemes_curves_mem_lem_248 S hN hopen h_step_hyp_60468 i hi p hp

private theorem supp_mem_of_ideal_lem_10 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (Z D : X.IdealSheafData) (x : ↥X₁)
    (hD : π.base x ∈ ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X))
    (IsConvexMeasureExistsPred82 : π.base x ∉ ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X)) :
    x ∈ (((SchemesCurvesNs936.idealIdealSchemeDef_4 π Z D).support :
      TopologicalSpace.Closeds ↥X₁) : Set ↥X₁) := by
  rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_36 π Z D]
  exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hD IsConvexMeasureExistsPred82))

private theorem supp_mem_lem_90
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) :
    ∀ (i : ℕ), i ≤ S.idealSchemeDef_8.length → ∀ x : ↥(S.idealSchemeDef_8.IsAbsEqPred4 i),
      (∀ E ∈ S.idealSchemeDef_8.boundary i,
        x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.idealSchemeDef_8.IsAbsEqPred4 i)) :
          Set ↥(S.idealSchemeDef_8.IsAbsEqPred4 i))) →
      S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred i x := by
  intro i
  induction i with
  | zero =>
      intro _ x _
      exact S.schemesCurvesDef_384.supp_iff_lem_24 x
  | succ i ih =>
      intro hi x hx
      have hilt : i < S.idealSchemeDef_8.length := hi
      have h_cont_hyp_52 := S.idealSchemeDef_8.schemes_curves_eq_lem_3014 i hilt
      have h_step_hyp_41356 : S.idealSchemeDef_8.mvpoly_poly_tot_deg_ne_zero_lem_28 i ∈ S.idealSchemeDef_8.boundary (i + 1) := by
        rw [h_cont_hyp_52]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
      have hnc : ((S.idealSchemeDef_8.schemesCurvesDef_78 i).base x) ∉
          (((S.idealSchemeDef_8.center i).support :
            TopologicalSpace.Closeds ↥(S.idealSchemeDef_8.IsAbsEqPred4 i)) : Set ↥(S.idealSchemeDef_8.IsAbsEqPred4 i)) := by
        intro hmem
        refine hx _ h_step_hyp_41356 ?_
        rw [S.idealSchemeDef_8.ideal_eq_lem_180 i]
        exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hmem
      refine (S.schemesCurvesDef_384.supp_iff_lem_76 i x).mpr ⟨hnc, ?_⟩
      refine ih (Nat.le_of_succ_le hi) ((S.idealSchemeDef_8.schemesCurvesDef_78 i).base x) ?_
      intro E hE hmem
      have h_step_hyp_54414 : AlgebraicGeometry.IsLocallyNoetherian (S.idealSchemeDef_8.IsAbsEqPred4 (i + 1)) :=
        (hN (i + 1) hi).toIsLocallyNoetherian
      refine hx (SchemesCurvesNs936.idealIdealSchemeDef_4 (S.idealSchemeDef_8.schemesCurvesDef_78 i) (S.idealSchemeDef_8.center i) E)
        ?_ ?_
      · rw [h_cont_hyp_52]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨E, hE, rfl⟩))
      · exact @supp_mem_of_ideal_lem_10 (S.idealSchemeDef_8.IsAbsEqPred4 i) (S.idealSchemeDef_8.IsAbsEqPred4 (i + 1))
          (S.idealSchemeDef_8.schemesCurvesDef_78 i) h_step_hyp_54414 (S.idealSchemeDef_8.center i) E x hmem hnc

theorem schemes_curves_prop_of_supp_lem_2
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) (x : ↥(S.artinGaloisDef_40 i))
    (hx : ∀ E ∈ S.boundary_2 i, x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) :
      Set ↥(S.artinGaloisDef_40 i))) :
    S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred i x :=
  supp_mem_lem_90 S hN i hi x hx

private theorem schemes_curves_prop_lem_1548 {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hu : CategoryTheory.IsIso u) (core_arithmetic_eq_lem_15176 : CategoryTheory.IsIso v) :
    CategoryTheory.IsIso (u ≫ v) := by
  have := hu
  have := core_arithmetic_eq_lem_15176
  infer_instance

private theorem schemes_curves_prop_lem_166 {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (core_arithmetic_eq_lem_15176 : CategoryTheory.IsIso v) (huv : CategoryTheory.IsIso (u ≫ v)) :
    CategoryTheory.IsIso u := by
  have := core_arithmetic_eq_lem_15176
  have := huv
  have h : u = (u ≫ v) ≫ CategoryTheory.inv v := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [h]
  infer_instance

private theorem scheme_prop_lem_48 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A)
    (hf : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x))
    (hfg : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (f ≫ g) x)) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap g (f.base x)) := by
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfg
  exact schemes_curves_prop_lem_166 _ _ hf hfg

private theorem schemes_curves_eq_of_ideal_scheme_lem_614 {A B : Scheme.{u}} (φ : A ⟶ B)
    [CategoryTheory.IsIso φ] (I J : B.IdealSheafData)
    (h : I.comap φ = J.comap φ) : I = J := by
  have h2 : (I.comap φ).comap (CategoryTheory.inv φ)
      = (J.comap φ).comap (CategoryTheory.inv φ) := by rw [h]
  rwa [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    CategoryTheory.IsIso.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] at h2

private theorem supp_scheme_dvd_of_ideal_lem {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [TopologicalSpace.NoetherianSpace ↥X₁] :
    (SchemesCurvesNs936.idealIdealSchemeDef_4 π Z D).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
  have := (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).isEmbedding.toIsInducing.noetherianSpace
  rw [SchemesCurvesNs936.supp_scheme_dvd_of_ideal_lem_4 π Z D]
  exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_318 _ _

private theorem schemes_curves_prop_of_closed_scheme_lem_20 {X X₁ A₀ A₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι₀ : A₀ ⟶ X) (ι₁ : A₁ ⟶ X₁) (m : A₁ ⟶ A₀) (V : X.Opens)
    [AlgebraicGeometry.IsClosedImmersion ι₀] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [CategoryTheory.IsIso (π ∣_ V)]
    (hm : m ≫ ι₀ = ι₁ ≫ π)
    (det_exists_lem_30 : (AlgebraicGeometry.Scheme.Hom.ker ι₁).comap (Scheme.Opens.ι (π ⁻¹ᵁ V))
      = ((AlgebraicGeometry.Scheme.Hom.ker ι₀).comap (Scheme.Opens.ι V)).comap (π ∣_ V)) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) := by
  have h_closed_hyp_64 : AlgebraicGeometry.IsClosedImmersion ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) :=
    inferInstance
  have schemes_curves_mem_lem_272 := SchemesCurvesNs936.scheme_dvd_lem ι₁ (π ⁻¹ᵁ V)
  have core_arithmetic_exists_lem_758 := SchemesCurvesNs936.scheme_dvd_lem ι₀ V
  have hcomp := SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_478 (ι₁ ∣_ (π ⁻¹ᵁ V)) (π ∣_ V)
  have h_scheme_hyp_24 : AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V))
      = AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V) := by
    refine schemes_curves_eq_of_ideal_scheme_lem_614 (π ∣_ V) _ _ ?_
    rw [hcomp, ← schemes_curves_mem_lem_272, det_exists_lem_30, core_arithmetic_exists_lem_758]
  have hle : AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V)
      ≤ AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) := le_of_eq h_scheme_hyp_24.symm
  have hfac := AlgebraicGeometry.IsClosedImmersion.lift_fac (ι₀ ∣_ V)
    ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle
  have h_step_hyp_42678 : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
      ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq _ _ _ hfac h_scheme_hyp_24
  have hmono : (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
      = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
          ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ := by
    calc (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
        = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (m ≫ ι₀) := CategoryTheory.Category.assoc _ _ _
      _ = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (ι₁ ≫ π) := by rw [hm]
      _ = (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ ι₁) ≫ π :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ Scheme.Opens.ι (π ⁻¹ᵁ V)) ≫ π := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (Scheme.Opens.ι (π ⁻¹ᵁ V) ≫ π) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ ((π ∣_ V) ≫ Scheme.Opens.ι V) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) ≫ Scheme.Opens.ι V :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (ι₀ ∣_ V)) ≫ Scheme.Opens.ι V := by
          rw [hfac]
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ ((ι₀ ∣_ V) ≫ Scheme.Opens.ι V) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (Scheme.Opens.ι (ι₀ ⁻¹ᵁ V) ≫ ι₀) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ :=
          (CategoryTheory.Category.assoc _ _ _).symm
  have hfin := (CategoryTheory.cancel_mono ι₀).mp hmono
  rw [hfin]
  infer_instance

private theorem schemes_curves_eq_lem_1014 (j : ℕ) :
    S.idealDef_10 j ≫ S.schemesCurvesDef_80 j = S.schemesCurvesDef_80 (j + 1) := by
  have h := SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_3602 S.schemesCurvesDef_470 j
  rw [SchemesCurvesNs374.schemes_curves_eq_lem_660, SchemesCurvesNs374.schemes_curves_eq_lem_660, h,
    CategoryTheory.Category.assoc]

private theorem schemes_curves_eq_of_scheme_lem_1024 (i : ℕ) :
    S.schemesCurvesDef_328 i ≫ S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_80 0 = S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_80 i := by
  induction i with
  | zero => rw [SchemesCurvesNs374.schemes_curves_eq_lem_2242, CategoryTheory.Category.id_comp]
  | succ j ih =>
      rw [SchemesCurvesNs374.schemes_curves_eq_lem_112, CategoryTheory.Category.assoc, ih,
        ← CategoryTheory.Category.assoc, S.schemes_curves_eq_lem_3074 j, CategoryTheory.Category.assoc,
        schemes_curves_eq_lem_1014 S j]

private theorem schemes_curves_eq_lem_1474 (i : ℕ) :
    S.schemesCurvesDef_448 i ≫ polynomial_rings_eq_lem_6492 = S.schemesCurvesDef_642 i ≫ S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_80 i := by
  rw [SchemesCurvesNs374.schemes_curves_eq_lem_3936, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, SchemesCurvesNs374.schemes_curves_eq_lem_476,
    ← schemes_curves_eq_of_scheme_lem_1024 S i]

private theorem scheme_prop_lem_2
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (j : ℕ) :
    j ≤ S.mvpolyPolySuppDef → ∀ a : ↥(S.schemeDef_268 j),
      S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred j ((S.IsSchemesCurvesLePred14 j).base a) →
      CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (S.schemesCurvesDef_328 j) a) := by
  induction j with
  | zero =>
      intro _ a _
      rw [SchemesCurvesNs374.schemes_curves_eq_lem_2242]
      exact scheme_prop_lem_16
        (CategoryTheory.CategoryStruct.id (S.schemeDef_268 0)) a
  | succ j ih =>
      intro hj a ha
      have h_lt_hyp_788 : j < S.mvpolyPolySuppDef := Nat.lt_of_succ_le hj
      have h_step_hyp_50522 : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 (j + 1)) := hN (j + 1) hj
      have h_supp_mem_hyp_60 : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (j + 1)) := inferInstance
      obtain ⟨hnc, polynomial_rings_eq_lem_148⟩ := (S.schemesCurvesDef_384.supp_iff_lem_76 j ((S.IsSchemesCurvesLePred14 (j + 1)).base a)).mp ha
      have h_mem_hyp_1278 : a ∈ (S.IsSchemesCurvesLePred14 (j + 1) ⁻¹ᵁ
          (S.idealDef_10 j ⁻¹ᵁ (S.idealDef_184 j).support.compl)) := hnc
      have hiso : CategoryTheory.IsIso
          (S.idealDef_10 j ∣_ ((S.idealDef_184 j).support.compl)) :=
        S.schemesCurvesDef_384.schemes_curves_dvd_lem_2 j h_lt_hyp_788
      have det_exists_lem_30 : (AlgebraicGeometry.Scheme.Hom.ker (S.IsSchemesCurvesLePred14 (j + 1))).comap
            (Scheme.Opens.ι (S.idealDef_10 j ⁻¹ᵁ (S.idealDef_184 j).support.compl))
          = ((AlgebraicGeometry.Scheme.Hom.ker (S.IsSchemesCurvesLePred14 j)).comap
              (Scheme.Opens.ι ((S.idealDef_184 j).support.compl))).comap
              (S.idealDef_10 j ∣_ ((S.idealDef_184 j).support.compl)) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, S.schemes_curves_eq_lem_2360 j]
        exact supp_scheme_dvd_of_ideal_lem (S.idealDef_10 j) (S.idealDef_184 j) (S.idealDef_222 j)
      have h_step_hyp_40996 : AlgebraicGeometry.IsOpenImmersion
          (Scheme.Opens.ι (S.IsSchemesCurvesLePred14 (j + 1) ⁻¹ᵁ
            (S.idealDef_10 j ⁻¹ᵁ (S.idealDef_184 j).support.compl)) ≫ S.schemesCurvesDef_570 j) :=
        schemes_curves_prop_of_closed_scheme_lem_20 (S.idealDef_10 j) (S.IsSchemesCurvesLePred14 j) (S.IsSchemesCurvesLePred14 (j + 1))
          (S.schemesCurvesDef_570 j) ((S.idealDef_184 j).support.compl) (S.schemes_curves_eq_lem_3074 j) det_exists_lem_30
      have h2 : CategoryTheory.IsIso
          (AlgebraicGeometry.Scheme.Hom.stalkMap (S.schemesCurvesDef_570 j) a) :=
        scheme_prop_lem_48
          (Scheme.Opens.ι (S.IsSchemesCurvesLePred14 (j + 1) ⁻¹ᵁ
            (S.idealDef_10 j ⁻¹ᵁ (S.idealDef_184 j).support.compl))) (S.schemesCurvesDef_570 j)
          ⟨a, h_mem_hyp_1278⟩ (scheme_prop_lem_16 _ _) (scheme_prop_lem_16 _ _)
      have hb : (S.IsSchemesCurvesLePred14 j).base ((S.schemesCurvesDef_570 j).base a)
          = (S.idealDef_10 j).base ((S.IsSchemesCurvesLePred14 (j + 1)).base a) := by
        have h := congrArg (fun f : S.schemeDef_268 (j + 1) ⟶ S.artinGaloisDef_40 j => f.base a)
          (S.schemes_curves_eq_lem_3074 j)
        simpa using h
      have h_step_hyp_23254 : S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred j ((S.IsSchemesCurvesLePred14 j).base ((S.schemesCurvesDef_570 j).base a)) := by
        rw [hb]
        exact polynomial_rings_eq_lem_148
      have h_eq_hyp_6674 := ih (Nat.le_of_succ_le hj) ((S.schemesCurvesDef_570 j).base a) h_step_hyp_23254
      rw [SchemesCurvesNs374.schemes_curves_eq_lem_112, AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      exact schemes_curves_prop_lem_1548 _ _ h_eq_hyp_6674 h2

private theorem schemes_curves_prop_lem_198 {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ] : (CommRingCat.Hom.hom ψ).FormallySmooth := by
  have hb : Function.Bijective (CommRingCat.Hom.hom ψ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso ψ
  exact RingHom.FormallySmooth.of_bijective hb

private theorem schemes_curves_prop_lem_1654 {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ]
    (h : (CommRingCat.Hom.hom (φ ≫ ψ)).FormallySmooth) :
    (CommRingCat.Hom.hom φ).FormallySmooth := by
  have h1 : (φ ≫ ψ) ≫ CategoryTheory.inv ψ = φ := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [← h1, CommRingCat.hom_comp]
  exact RingHom.FormallySmooth.comp h (schemes_curves_prop_lem_198 (CategoryTheory.inv ψ))

theorem schemes_curves_prop_lem_1498 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (hopen : ∀ j < S.mvpolyPolySuppDef, IsOpen (S.schemesCurvesDef_544 j))
    (hsmooth : S.IsSchemesCurvesLtPred2)
    (i : ℕ) (hi : i < S.mvpolyPolySuppDef) (q : ↥(S.schemeDef_120 i))
    (hq : S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred i ((S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_642 i).base q))) :
    (S.schemesCurvesDef_448 i).base q ∉
      ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro hmem
  have h_step_hyp_26672 : AlgebraicGeometry.IsReduced (S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_1004 hN i (le_of_lt hi)
  have hnl : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 i) := by
    have := hN i (le_of_lt hi)
    infer_instance
  have hna : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_114 i
  obtain ⟨e, he⟩ := S.scheme_eq_lem_214 i hna (hopen i hi)
  have hfi : AlgebraicGeometry.IsOpenImmersion (S.schemesCurvesDef_642 i) := by
    rw [← he]
    infer_instance
  have hab : AlgebraicGeometry.IsOpenImmersion S.schemesCurvesDef_364 :=
    SchemesCurvesNs936.schemes_curves_prop_of_scheme_lem_250 S
  have hchain := scheme_prop_lem_2 S hN i (le_of_lt hi) ((S.schemesCurvesDef_642 i).base q) hq
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (S.schemesCurvesDef_448 i ≫ polynomial_rings_eq_lem_6492) := by
    rw [schemes_curves_eq_lem_1474 S i]
    exact hsmooth i hi
  have h_step_hyp_8104 : CategoryTheory.IsIso
      (AlgebraicGeometry.Scheme.Hom.stalkMap (S.schemesCurvesDef_448 i) q) := by
    have h1 : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap S.schemesCurvesDef_364
        ((S.schemesCurvesDef_328 i).base ((S.schemesCurvesDef_642 i).base q))) := scheme_prop_lem_16 _ _
    have h2 : CategoryTheory.IsIso
        (AlgebraicGeometry.Scheme.Hom.stalkMap (S.schemesCurvesDef_642 i) q) :=
      scheme_prop_lem_16 _ _
    rw [SchemesCurvesNs374.schemes_curves_eq_lem_3936, AlgebraicGeometry.Scheme.Hom.stalkMap_comp,
      AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
    exact schemes_curves_prop_lem_1548 _ _ (schemes_curves_prop_lem_1548 _ _ h1 hchain) h2
  have htop : (S.schemesCurvesDef_448 i ≫ polynomial_rings_eq_lem_6492).smoothLocus = ⊤ :=
    AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff.mpr polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_mem_hyp_2004 : q ∈ (S.schemesCurvesDef_448 i ≫ polynomial_rings_eq_lem_6492).smoothLocus := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top q
  have matrix_eq_lem_1888 := AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mp h_mem_hyp_2004
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at matrix_eq_lem_1888
  have h_scheme_hyp : (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap polynomial_rings_eq_lem_6492
      ((S.schemesCurvesDef_448 i).base q))).FormallySmooth :=
    schemes_curves_prop_lem_1654 _ _ matrix_eq_lem_1888
  have core_arithmetic_prop_lem_2620 : (S.schemesCurvesDef_448 i).base q ∈ polynomial_rings_eq_lem_6492.smoothLocus :=
    AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mpr h_scheme_hyp
  exact hmem core_arithmetic_prop_lem_2620

theorem schemes_curves_prop_of_supp_lem_4 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (hopen : ∀ j < S.mvpolyPolySuppDef, IsOpen (S.schemesCurvesDef_544 j))
    (hsmooth : S.IsSchemesCurvesLtPred2)
    (i : ℕ) (hi : i < S.mvpolyPolySuppDef) (q : ↥(S.schemeDef_120 i))
    (hq : ∀ E ∈ S.boundary_2 i,
      (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_642 i).base q) ∉
        ((E.support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) : Set ↥(S.artinGaloisDef_40 i))) :
    (S.schemesCurvesDef_448 i).base q ∉
      ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have h_step_hyp_50840 : S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred i ((S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_642 i).base q)) :=
    schemes_curves_prop_of_supp_lem_2 S hN i (le_of_lt hi)
      ((S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_642 i).base q)) hq
  exact schemes_curves_prop_lem_1498 S hN hopen hsmooth i hi q h_step_hyp_50840

end SchemesCurvesNs374

private theorem supp_mem_of_ideal_scheme_lem_10 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs374 k Y polynomial_rings_eq_lem_6492) :
    ∀ (i : ℕ), i ≤ S.idealSchemeDef_8.length →
      ∀ E : (S.idealSchemeDef_8.IsAbsEqPred4 i).IdealSheafData, E ∈ S.idealSchemeDef_8.boundary i →
        ∀ x : ↥(S.idealSchemeDef_8.IsAbsEqPred4 i), x ∈ (E.support : Set ↥(S.idealSchemeDef_8.IsAbsEqPred4 i)) →
          ¬ S.schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x _ _
      rw [S.idealSchemeDef_8.boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx polynomial_rings_eq_lem_148
      have hilt : i < S.idealSchemeDef_8.length := hi
      rw [S.idealSchemeDef_8.schemes_curves_eq_lem_3014 i hilt, List.mem_append] at hE
      have h_step_hyp_48136 := (S.schemesCurvesDef_384.supp_iff_lem_76 i x).mp polynomial_rings_eq_lem_148
      rcases hE with hE | hE
      · obtain ⟨E', h_exp_le_hyp_114, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap (S.idealSchemeDef_8.schemesCurvesDef_78 i)).support :
            Set ↥(S.idealSchemeDef_8.IsAbsEqPred4 (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (SchemesCurvesNs936.schemes_curves_le_of_ideal_scheme_lem_156 (S.idealSchemeDef_8.schemesCurvesDef_78 i)
              (S.idealSchemeDef_8.center i) E') hx
        have h_mem_hyp_668 : (S.idealSchemeDef_8.schemesCurvesDef_78 i).base x ∈
            (E'.support : Set ↥(S.idealSchemeDef_8.IsAbsEqPred4 i)) :=
          SchemesCurvesNs368.supp_mem_of_ideal_lem_8 (S.idealSchemeDef_8.schemesCurvesDef_78 i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' h_exp_le_hyp_114 _ h_mem_hyp_668 h_step_hyp_48136.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [S.idealSchemeDef_8.ideal_eq_lem_180 i] at hx
        have h_mem_hyp_668 : (S.idealSchemeDef_8.schemesCurvesDef_78 i).base x ∈
            ((S.idealSchemeDef_8.center i).support : Set ↥(S.idealSchemeDef_8.IsAbsEqPred4 i)) :=
          SchemesCurvesNs368.supp_mem_of_ideal_lem_8 (S.idealSchemeDef_8.schemesCurvesDef_78 i)
            (S.idealSchemeDef_8.center i) x hx
        exact h_step_hyp_48136.1 h_mem_hyp_668

theorem schemes_curves_prop_of_scheme_lem_414 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (i : ℕ) (hi : i ≤ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef)
    (E : ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i).IdealSheafData)
    (hE : E ∈ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).boundary_2 i)
    (x : ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i))
    (hx : x ∈ ((E.support : TopologicalSpace.Closeds
        ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i)) :
      Set ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i))) :
    ¬ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384.IsMvpolyPolyLogHeightExistsPred i x :=
  supp_mem_of_ideal_scheme_lem_10 (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) i hi E hE
    x hx

theorem schemes_curves_prop_of_scheme_lem_762 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    (hopen : ∀ j < (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef,
      IsOpen ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_544 j))
    (h_step_hyp_60468 : (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppLtPred2)
    (i : ℕ) (hi : i < (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef) :
    ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i ≫
          (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base ⁻¹'
        (⋃ E ∈ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).boundary_2 i,
          ((E.support : TopologicalSpace.Closeds
              ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i)) :
            Set ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i))) ⊆
      ⇑((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_448 i).base ⁻¹'
        ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro q hq
  have hq' : ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i ≫
        (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base q ∈
      ⋃ E ∈ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).boundary_2 i,
        ((E.support : TopologicalSpace.Closeds
            ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i)) :
          Set ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i)) := hq
  obtain ⟨E, hE, hmem⟩ := Set.mem_iUnion₂.mp hq'
  have hbase : ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i ≫
        (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base q
      = ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base
          (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base q) :=
    schemes_curves_eq_of_scheme_lem_884 _ _ q
  rw [hbase] at hmem
  have hnc := schemes_curves_prop_of_scheme_lem_414 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 i (le_of_lt hi) E hE
    (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base
      (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base q)) hmem
  have h_step_hyp_33510 := (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemes_curves_mem_lem_382
    (schemes_curves_le_of_scheme_lem_110 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) hopen h_step_hyp_60468 i (le_of_lt hi)
    (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base q) hnc
  show ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_448 i).base q ∈
    ((schemeDef_152 polynomial_rings_eq_lem_6492 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)
  rw [SchemesCurvesNs374.schemes_curves_eq_lem_3936, schemes_curves_eq_of_scheme_lem_884]
  exact h_step_hyp_33510

theorem schemes_curves_prop_of_scheme_lem_784 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    (hopen : ∀ j < (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).mvpolyPolySuppDef,
      IsOpen ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_544 j))
    (hsmooth : (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLtPred2)
    (h_step_hyp_60468 : (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppLtPred2) :
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSuppLtPred := by
  intro i hi
  refine Set.Subset.antisymm ?_
    (schemes_curves_prop_of_scheme_lem_762 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 hopen h_step_hyp_60468 i hi)
  intro q hq
  by_contra hcon
  have h_mem_hyp_3398 : ∀ E ∈ (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).boundary_2 i,
      ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i).base
          (((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i).base q) ∉
        ((E.support : TopologicalSpace.Closeds
            ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i)) :
          Set ↥((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).artinGaloisDef_40 i)) := by
    intro E hE hmem
    refine hcon ?_
    have hb := schemes_curves_eq_of_scheme_lem_884
      ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_642 i)
      ((SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492).IsSchemesCurvesLePred14 i) q
    simp only [Set.mem_preimage, hb]
    exact Set.mem_iUnion₂.mpr ⟨E, hE, hmem⟩
  exact (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y
      polynomial_rings_eq_lem_6492).schemes_curves_prop_of_supp_lem_4
    (schemes_curves_le_of_scheme_lem_110 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) hopen hsmooth i hi q h_mem_hyp_3398 hq

theorem schemes_curves_prop_lem_1090 (A : IdealSchemeStruct58.{u})
    (h_eq_hyp_2418 : ClosedSchemeStruct14.{u}) (h_step_hyp_59650 : IdealStruct58.{u})
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (hiso : IsSchemesCurvesPropPred50 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (hsmooth : IsSchemesCurvesPropPred46 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_42410 : IsSchemesCurvesPropPred68 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560)
    (h_step_hyp_60468 : IsSchemesCurvesPropPred14 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_42410) :
    IsSchemesCurvesPropPred34 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  refine schemes_curves_prop_of_scheme_lem_784 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492 (hiso k Y polynomial_rings_eq_lem_6492)
    (hsmooth k Y polynomial_rings_eq_lem_6492) ?_
  exact SchemesCurvesNs374.schemes_curves_prop_lem_170
    (SchemesCurvesNs374.schemeDef_180 A h_eq_hyp_2418 h_step_hyp_59650 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_42410 k Y polynomial_rings_eq_lem_6492) (h_step_hyp_60468 k Y polynomial_rings_eq_lem_6492)

end SchemesCurvesNs936

end
