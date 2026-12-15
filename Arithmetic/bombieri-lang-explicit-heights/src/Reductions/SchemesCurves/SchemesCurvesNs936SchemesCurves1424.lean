import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart15
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.OpensClosedScheme38
import Reductions.SchemesCurves.OpensIndexedSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart25
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs560

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

variable (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)

theorem schemes_curves_prop_lem_1424 (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) :
    AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 i) := by
  have h_eq_hyp_6194 : IsNoetherianRing ↥(CommRingCat.of k) := by
    show IsNoetherianRing k
    infer_instance
  have hspec : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNoetherian_Spec.mpr h_eq_hyp_6194
  have h_eq_hyp_7552 : AlgebraicGeometry.IsNoetherian S.schemeDef_56 :=
    schemes_curves_prop_of_scheme_lem_724 S.idealSchemeDef_48
  have h0 : AlgebraicGeometry.IsNoetherian (S.schemesCurvesDef_470.IsAbsEqPred4 0) :=
    schemes_curves_prop_of_scheme_lem_420 S.schemesCurvesDef_470.isoZero.symm
  revert hi
  induction i with
  | zero =>
    intro _
    exact h0
  | succ n ih =>
    intro hi
    have hn : AlgebraicGeometry.IsNoetherian (S.schemesCurvesDef_470.IsAbsEqPred4 n) :=
      ih (Nat.le_of_succ_le hi)
    exact schemes_curves_prop_of_ideal_scheme_lem_56 (S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 n hi)

theorem schemes_curves_eq_lem_3502 (j : ℕ) :
    S.IsSchemesCurvesLePred14 j = (S.idealDef_222 j).subschemeι := rfl

private theorem schemes_curves_prop_of_closed_scheme_lem_78
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have polynomial_rings_eq_lem_148 := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact polynomial_rings_eq_lem_148.toIsEmbedding.toIsInducing.noetherianSpace

theorem schemes_curves_prop_lem_1030 (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 j)) :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 j) :=
  schemes_curves_prop_of_closed_scheme_lem_78 (S.idealDef_222 j).subschemeι h

theorem schemes_curves_prop_lem_980 (i : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (i + 1))) :
    AlgebraicGeometry.QuasiCompact
      (schemeIdealSchemeDef_16 (S.idealDef_10 i) (S.idealDef_184 i) (S.idealDef_222 i)) := by
  have := h
  exact schemes_curves_prop_of_ideal_scheme_lem_108 _ _ _

def schemesCurvesDef_212 (i : ℕ) (h : IsOpen (S.schemesCurvesDef_544 i)) : (S.schemeDef_268 i).Opens :=
  ⟨S.schemesCurvesDef_544 i, h⟩

theorem schemes_curves_eq_lem_1638 (i : ℕ) (h : IsOpen (S.schemesCurvesDef_544 i)) :
    ((S.schemesCurvesDef_212 i h : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) =
      S.schemesCurvesDef_544 i := rfl

theorem disjoint_prop_lem_14 (i : ℕ) (h : IsOpen (S.schemesCurvesDef_544 i))
    (_hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i)) :
    Disjoint ((S.schemesCurvesDef_212 i h : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))
      ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ S.schemesCurvesDef_544 i := hx
  have h2 : x ∈ closure (S.schemesCurvesDef_544 i) := subset_closure h1
  exact hx' h2

theorem schemes_curves_eq_lem_4088 (i : ℕ) (h : IsOpen (S.schemesCurvesDef_544 i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i)) :
    ((S.schemesCurvesDef_212 i h : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) ∪
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) = Set.univ := by
  have := hn
  rw [S.schemes_curves_eq_lem_1638 i h, S.schemes_curves_eq_lem_2500 i, S.schemes_curves_eq_lem_754 i]
  exact Set.union_compl_self _

theorem schemes_curves_prop_lem_478 (i : ℕ) (h : IsOpen (S.schemesCurvesDef_544 i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i)) :
    IsCompl (S.schemesCurvesDef_212 i h) (S.schemesCurvesDef_792 i) := by
  have hd := S.disjoint_prop_lem_14 i h hn
  have hu := S.schemes_curves_eq_lem_4088 i h hn
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hd
  · rw [codisjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
    exact hu

theorem schemes_curves_eq_lem_2946 (i : ℕ) :
    ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) =
      ((S.schemesCurvesDef_344 i : TopologicalSpace.Closeds ↥(S.schemeDef_268 i)) :
        Set ↥(S.schemeDef_268 i))ᶜ := rfl

theorem closed_prop_lem_40 (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i))
    (h : IsOpen (S.schemesCurvesDef_544 i)) :
    IsClosed ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
  have := hn
  have hc : ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))
      = (S.schemesCurvesDef_544 i)ᶜ := by
    rw [S.schemes_curves_eq_lem_2946 i, S.schemes_curves_eq_lem_754 i]
  rw [hc]
  exact isClosed_compl_iff.mpr h

theorem supp_subset_lem_36 (i : ℕ) :
    ⇑(S.IsSchemesCurvesLePred14 i).base '' (S.schemesCurvesDef_544 i) ⊆
      ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
  rintro x ⟨y, hy, rfl⟩
  rw [S.closed_eq_lem_30 i, Set.mem_sUnion] at hy
  obtain ⟨C, hC, h_step_hyp_36306⟩ := hy
  exact ((S.supp_iff_lem_74 i C).mp hC).2 ⟨y, h_step_hyp_36306, rfl⟩

theorem supp_subset_lem_60 (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i))
    (h : IsOpen (S.schemesCurvesDef_544 i)) :
    ((S.idealSchemeDef_58 i).support : Set ↥(S.schemeDef_268 i)) ⊆
      ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
  have := hn
  have matrix_linear_eq_lem_10524 : ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) =
      (S.schemesCurvesDef_544 i)ᶜ := by
    rw [S.schemes_curves_eq_lem_2500 i, S.schemes_curves_eq_lem_754 i]
  have h_step_hyp_26980 := (S.schemesCurvesDef_792 i).ι.isOpenEmbedding
  have h_ne_zero_hyp_902 := h_step_hyp_26980.toIsEmbedding.toIsInducing.noetherianSpace
  have h_step_hyp_54628 := schemes_curves_prop_of_closed_scheme_lem_78
    ((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι h_ne_zero_hyp_902
  have hqc : AlgebraicGeometry.QuasiCompact
      (((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι ≫
        (S.schemesCurvesDef_792 i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hr : Set.range ⇑(S.schemesCurvesDef_792 i).ι.base =
      ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) :=
    (S.schemesCurvesDef_792 i).range_ι
  rw [S.scheme_eq_lem_4 i, Scheme.Hom.support_ker, matrix_linear_eq_lem_10524]
  refine closure_minimal ?_ h.isClosed_compl
  rintro y ⟨z, rfl⟩
  rw [← matrix_linear_eq_lem_10524, ← hr]
  exact ⟨_, rfl⟩

theorem schemes_curves_prop_lem_1004 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) :
    AlgebraicGeometry.IsReduced (S.schemeDef_268 i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have hq : AlgebraicGeometry.QuasiCompact S.emb := inferInstance
    have norm_le_lem_540 : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) :=
      inferInstance
    exact scheme_prop_lem (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv)
  | succ n ih =>
    intro hi
    have h_step_hyp_26672 : AlgebraicGeometry.IsReduced (S.idealDef_222 n).subscheme :=
      ih (Nat.le_of_succ_le hi)
    have hno : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 (n + 1)) := hN (n + 1) hi
    have hqc : AlgebraicGeometry.QuasiCompact
        (schemeIdealSchemeDef_16 (S.idealDef_10 n) (S.idealDef_184 n) (S.idealDef_222 n)) :=
      SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_256
        (S.idealDef_10 n) (S.idealDef_184 n) (S.idealDef_222 n)
    exact schemes_curves_prop_of_ideal_scheme_lem_354 (S.idealDef_10 n) (S.idealDef_184 n)
      (S.idealDef_222 n) (S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 n hi)

private theorem schemes_curves_eq_of_disjoint_scheme_lem_2 {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra h_mem_hyp_3560
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [schemes_curves_eq_of_scheme_lem_150]
      exact h_mem_hyp_3560
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)

private theorem schemes_curves_eq_of_disjoint_scheme_lem {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [schemes_curves_eq_of_scheme_lem_150]
    intro h_log_height_finrank_le_hyp
    obtain ⟨x, rfl⟩ := h_log_height_finrank_le_hyp
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz

private theorem scheme_eq_of_ideal_closed_lem_8 {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (matrix_eq_zero_lem_168 : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst matrix_eq_zero_lem_168
  exact ideal_scheme_eq_of_closed_lem_2 C hC

private theorem schemes_curves_prop_of_ideal_closed_lem {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : SchemesCurvesNs742 π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (idealIdealSchemeDef_4 π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (idealIdealSchemeDef_4 π Z D).subschemeι ≫ π) :
    SchemesCurvesNs742 q (Z.comap j) := by
  subst hD
  have h2 := schemes_curves_eq_of_ideal_closed_lem_16 j π Z
  have h3 : q = idealClosedDef j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact schemes_curves_prop_of_ideal_closed_lem_46 j π Z hπ

private theorem schemes_curves_prop_of_ideal_disjoint_lem_8 {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (h_le_hyp_6852 : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (h_le_hyp_7218 : I.comap W.ι = ⊤)
    (h_step_hyp_49058 : A' ⟶ V.toScheme) (h_step_hyp_15664 : h_step_hyp_49058 ≫ V.ι = g)
    (val_fld_2040 : SchemesCurvesNs742 h_step_hyp_49058 (I.comap V.ι)) :
    SchemesCurvesNs742 (coprod.desc g j) I := by
  have h_sum_eq_hyp_28 : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact schemes_curves_eq_of_disjoint_scheme_lem_2 g j _ _ hdisj hgV h_le_hyp_6852
  have h_eq_hyp_2206 : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact schemes_curves_eq_of_disjoint_scheme_lem g j _ _ hdisj hgV h_le_hyp_6852
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_sum_eq_hyp_28, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_sum_eq_hyp_28⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_eq_hyp_2206, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_eq_hyp_2206⟩
  have artin_galois_eq_lem_6348 : δ.hom ≫ (coprod.desc g j ∣_ V) = h_step_hyp_49058 := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, h_step_hyp_15664]
  have core_arithmetic_eq_of_matrix_lem_356 : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : SchemesCurvesNs742 (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := val_fld_2040.schemes_curves_prop_of_scheme_lem_324 δ.symm
    rw [← artin_galois_eq_lem_6348, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have h_step_hyp_27460 : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← core_arithmetic_eq_of_matrix_lem_356, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : SchemesCurvesNs742 (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [h_le_hyp_7218]
    exact SchemesCurvesNs742.ideal_prop_of_scheme_lem _
  have h_step_hyp_40996 : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem_514 (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show SchemesCurvesNs742 (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.schemes_curves_prop_of_scheme_lem_324 (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show SchemesCurvesNs742 (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.schemes_curves_prop_of_scheme_lem_324 (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb

theorem schemes_curves_prop_lem_1352 [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (i : ℕ) (hi : i < S.mvpolyPolySuppDef)
    (h : IsOpen (S.schemesCurvesDef_544 i))
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) :
    SchemesCurvesNs742 (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i)) (S.idealSchemeDef_58 i) := by
  have core_arithmetic_le_lem_1142 : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 (i + 1)) := hN (i + 1) hi
  have h_step_hyp_2442 : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 i) := inferInstance
  have h_step_hyp_50650 : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (i + 1)) := inferInstance
  have h_step_hyp_23766 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_1030 i h_step_hyp_2442
  have h_step_hyp_50262 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 (i + 1)) :=
    S.schemes_curves_prop_lem_1030 (i + 1) h_step_hyp_50650
  have h_step_hyp_26672 : AlgebraicGeometry.IsReduced (S.schemeDef_268 i) :=
    S.schemes_curves_prop_lem_1004 hN i hi.le
  have h_step_hyp_5588 : AlgebraicGeometry.QuasiCompact
      (schemeIdealSchemeDef_16 (S.idealDef_10 i) (S.idealDef_184 i) (S.idealDef_222 i)) :=
    S.schemes_curves_prop_lem_980 i h_step_hyp_50650
  have hUc : IsClosed ((S.schemesCurvesDef_212 i h : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
    rw [S.schemes_curves_eq_lem_1638 i h]
    exact S.closed_prop_lem_30 i
  have hFI : S.idealSchemeDef_72 i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.schemesCurvesDef_212 i h : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.schemeDef_268 i)) := by
    rw [S.ideal_scheme_eq_lem_64 i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.schemesCurvesDef_344 i : TopologicalSpace.Closeds ↥(S.schemeDef_268 i)) :
        Set ↥(S.schemeDef_268 i)) =
      ((S.schemesCurvesDef_212 i h : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))
    rw [S.schemes_curves_eq_lem_754 i, S.schemes_curves_eq_lem_1638 i h]
  obtain ⟨e, he⟩ := scheme_eq_of_ideal_closed_lem_8 (S.schemesCurvesDef_212 i h) hUc
    (S.idealSchemeDef_72 i) hFI
  have h_step_hyp_17382 : SchemesCurvesNs742 (S.schemesCurvesDef_570 i) (S.idealDef_92 i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.artinGaloisDef_40 (i + 1)) := inferInstance
    have hmono : Mono (S.IsSchemesCurvesLePred14 i) := inferInstance
    exact schemes_curves_prop_of_ideal_closed_lem (S.IsSchemesCurvesLePred14 i) (S.idealDef_10 i) (S.idealDef_184 i)
      (S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 i hi) (S.idealDef_222 i) (by simp) (S.schemesCurvesDef_570 i)
      (S.schemes_curves_eq_lem_3074 i)
  have h_step_hyp_1986 : ∀ x : ↥(S.schemeDef_268 (i + 1)),
      (S.schemesCurvesDef_570 i).base x ∈
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
    have h_closed_hyp_96 : IsClosed ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) :=
      S.closed_prop_lem_40 i h_step_hyp_23766 h
    have h_closed_hyp_80 : IsClosed (⇑(S.IsSchemesCurvesLePred14 i).base ''
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.IsSchemesCurvesLePred14 i)).isClosedMap _ h_closed_hyp_96
    have hsub : (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
          ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)))
        ⊆ ⇑(S.IsSchemesCurvesLePred14 i).base ''
            ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.supp_subset_lem_36 i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.schemesCurvesDef_344 i : TopologicalSpace.Closeds ↥(S.schemeDef_268 i)) :
          Set ↥(S.schemeDef_268 i)) := by
        by_contra hz2
        exact hz (by rw [S.schemes_curves_eq_lem_2500 i]; exact hz2)
      rw [S.schemes_curves_eq_lem_754 i] at hz'
      exact hz'
    intro x
    have h1 : (S.IsSchemesCurvesLePred14 (i + 1)).base x ∈
        ((S.idealDef_222 (i + 1)).support : Set ↥(S.artinGaloisDef_40 (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.schemes_curves_eq_lem_2360 i,
      supp_eq_of_ideal_scheme_lem_36 (S.idealDef_10 i) (S.idealDef_184 i) (S.idealDef_222 i)] at h1
    have h2 : closure (⇑(S.idealDef_10 i).base ⁻¹'
          (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
            ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))))
        ⊆ ⇑(S.idealDef_10 i).base ⁻¹' (⇑(S.IsSchemesCurvesLePred14 i).base ''
            ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (h_closed_hyp_80.preimage (S.idealDef_10 i).base.hom.continuous)
    obtain ⟨v, core_arithmetic_eq_lem_15176, h_val_hyp_16⟩ := h2 h1
    have h3 : (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base x)
        = (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base x) := by
      have hc := congrArg (fun f : S.schemeDef_268 (i + 1) ⟶ S.artinGaloisDef_40 i => f.base x)
        (S.schemes_curves_eq_lem_3074 i)
      simpa using hc
    have h4 : (S.IsSchemesCurvesLePred14 i).base v = (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base x) := by
      rw [h3, h_val_hyp_16]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.IsSchemesCurvesLePred14 i)).injective h4
    rw [← h5]
    exact core_arithmetic_eq_lem_15176
  have h_step_hyp_28466 : Set.range ⇑(𝟙 (S.schemeDef_268 (i + 1))).base
      = Set.range ⇑(S.schemesCurvesDef_570 i ⁻¹ᵁ (S.schemesCurvesDef_792 i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.schemeDef_268 (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact h_step_hyp_1986 z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.schemeDef_268 (i + 1) ≅ (S.schemesCurvesDef_570 i ⁻¹ᵁ (S.schemesCurvesDef_792 i)).toScheme,
      ζ.hom ≫ (S.schemesCurvesDef_570 i ⁻¹ᵁ (S.schemesCurvesDef_792 i)).ι = 𝟙 (S.schemeDef_268 (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_step_hyp_28466, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_step_hyp_28466⟩
  have h_step_hyp_15664 : (ζ.hom ≫ (S.schemesCurvesDef_570 i ∣_ (S.schemesCurvesDef_792 i))) ≫ (S.schemesCurvesDef_792 i).ι
      = S.schemesCurvesDef_570 i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have h_ne_zero_hyp_902 : TopologicalSpace.NoetherianSpace ↥((S.schemesCurvesDef_792 i).toScheme) :=
    ((S.schemesCurvesDef_792 i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have h_step_hyp_54628 : TopologicalSpace.NoetherianSpace
      ↥(((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subscheme) :=
    schemes_curves_prop_of_closed_scheme_lem_78
      ((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι h_ne_zero_hyp_902
  have polynomial_rings_eq_lem_774 : AlgebraicGeometry.QuasiCompact
      (((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have norm_le_lem_540 : AlgebraicGeometry.QuasiCompact
      ((((S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι).subschemeι) ≫
        (S.schemesCurvesDef_792 i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have h_step_hyp_38784 : (S.idealSchemeDef_58 i).comap (S.schemesCurvesDef_792 i).ι
      = (S.idealDef_92 i).comap (S.schemesCurvesDef_792 i).ι := by
    rw [S.scheme_eq_lem_4 i]
    exact schemes_curves_eq_of_ideal_scheme_lem_318 _ _
  have h_step_hyp_4628 : SchemesCurvesNs742 (ζ.hom ≫ (S.schemesCurvesDef_570 i ∣_ (S.schemesCurvesDef_792 i)))
      ((S.idealSchemeDef_58 i).comap (S.schemesCurvesDef_792 i).ι) := by
    rw [h_step_hyp_38784]
    exact (h_step_hyp_17382.core_arithmetic_prop_of_inj_lem (S.schemesCurvesDef_792 i)).schemes_curves_prop_of_scheme_lem_324 ζ
  have h_le_hyp_7218 : (S.idealSchemeDef_58 i).comap (S.schemesCurvesDef_212 i h).ι = ⊤ := by
    refine schemes_curves_eq_of_ideal_supp_lem_40 _ _ ?_
    intro x hx
    have h1 : (S.schemesCurvesDef_212 i h).ι.base x ∈
        ((S.schemesCurvesDef_792 i : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) :=
      S.supp_subset_lem_60 i h_step_hyp_23766 h hx
    have h2 : (S.schemesCurvesDef_212 i h).ι.base x ∈
        ((S.schemesCurvesDef_212 i h : (S.schemeDef_268 i).Opens) : Set ↥(S.schemeDef_268 i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.disjoint_prop_lem_14 i h h_step_hyp_23766) h2 h1
  refine schemes_curves_prop_of_ideal_disjoint_lem_8 (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i) (S.idealSchemeDef_58 i)
      (S.schemesCurvesDef_792 i) (S.schemesCurvesDef_212 i h) ((S.disjoint_prop_lem_14 i h h_step_hyp_23766).symm)
      ?_ h_step_hyp_1986 ?_ e he h_le_hyp_7218 (ζ.hom ≫ (S.schemesCurvesDef_570 i ∣_ (S.schemesCurvesDef_792 i))) h_step_hyp_15664 h_step_hyp_4628
  · rw [Set.union_comm]
    exact S.schemes_curves_eq_lem_4088 i h h_step_hyp_23766
  · intro y
    have hy : (S.schemesCurvesDef_642 i).base y ∈ Set.range ⇑(S.schemesCurvesDef_212 i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.idealSchemeDef_72 i).subscheme ⟶ S.schemeDef_268 i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy

private def schemeSchemeDef (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ⟶ (A ⨿ F) ⨿ T :=
  coprod.desc ((coprod.inl : A ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T))
    (coprod.desc (coprod.inr : T ⟶ (A ⨿ F) ⨿ T)
      ((coprod.inr : F ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T)))

private def schemeSchemeDef_28 (A F T : Scheme.{u}) : (A ⨿ F) ⨿ T ⟶ A ⨿ (T ⨿ F) :=
  coprod.desc
    (coprod.desc (coprod.inl : A ⟶ A ⨿ (T ⨿ F))
      ((coprod.inr : F ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F))))
    ((coprod.inl : T ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F)))

private def schemeDef_104 (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ≅ (A ⨿ F) ⨿ T where
  hom := schemeSchemeDef A F T
  inv := schemeSchemeDef_28 A F T
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · simp [schemeSchemeDef, schemeSchemeDef_28, coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [schemeSchemeDef, schemeSchemeDef_28, coprod.inl_desc, coprod.inr_desc]
  inv_hom_id := by
    refine coprod.hom_ext ?_ ?_
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [schemeSchemeDef, schemeSchemeDef_28, coprod.inl_desc, coprod.inr_desc]
    · simp [schemeSchemeDef, schemeSchemeDef_28, coprod.inl_desc, coprod.inr_desc]

private theorem schemes_curves_eq_of_scheme_lem_944 (A F T : Scheme.{u}) :
    (schemeDef_104 A F T).hom = schemeSchemeDef A F T := rfl

theorem schemes_curves_prop_lem_1692 (i : ℕ)
    (h : SchemesCurvesNs742 (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i)) (S.idealSchemeDef_58 i)) :
    SchemesCurvesNs742 (S.schemesCurvesDef_22 i) (S.idealSchemeDef_50 i) := by
  have polynomial_rings_eq_lem_774 : AlgebraicGeometry.QuasiCompact (S.idealSchemeDef_58 i).subschemeι := inferInstance
  have norm_le_lem_540 : AlgebraicGeometry.QuasiCompact
      ((S.idealSchemeDef_58 i).subschemeι ≫
        (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) := inferInstance
  have det_exists_lem_30 : Scheme.Hom.ker (S.idealSchemeDef_58 i).subschemeι = S.idealSchemeDef_58 i := by simp
  have hl : (S.idealSchemeDef_50 i).comap (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)
      = S.idealSchemeDef_58 i := by
    rw [S.scheme_eq_lem_206 i,
      schemes_curves_eq_of_scheme_lem_694 (Y := S.schemeDef_40 i) (S.idealSchemeDef_58 i).subschemeι, det_exists_lem_30]
  have hr : (S.idealSchemeDef_50 i).comap (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i) = ⊤ := by
    rw [S.scheme_eq_lem_206 i,
      schemes_curves_eq_of_scheme_lem_236 (Y := S.schemeDef_40 i) (S.idealSchemeDef_58 i).subschemeι]
  have h₁ : SchemesCurvesNs742 (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i))
      ((S.idealSchemeDef_50 i).comap (coprod.inl : S.schemeDef_268 i ⟶ S.schemeDef_206 i)) := by
    rw [hl]; exact h
  have h₂ : SchemesCurvesNs742 (𝟙 (S.schemeDef_40 i))
      ((S.idealSchemeDef_50 i).comap (coprod.inr : S.schemeDef_40 i ⟶ S.schemeDef_206 i)) := by
    rw [hr]; exact ideal_scheme_eq_lem_68 _
  have mvpoly_poly_coeff_eq_lem_106 := SchemesCurvesNs742.schemes_curves_prop_of_ideal_scheme_lem h₁ h₂
  have hcomp :
      (schemeDef_104 (S.schemeDef_268 (i + 1)) (S.schemeDef_120 i) (S.schemeDef_40 i)).hom ≫
          coprod.map (coprod.desc (S.schemesCurvesDef_570 i) (S.schemesCurvesDef_642 i)) (𝟙 (S.schemeDef_40 i)) =
        S.schemesCurvesDef_22 i := by
    refine coprod.hom_ext ?_ ?_
    · simp [schemes_curves_eq_of_scheme_lem_944, schemeSchemeDef, SchemesCurvesNs560.schemesCurvesDef_22,
        coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [schemes_curves_eq_of_scheme_lem_944, schemeSchemeDef, SchemesCurvesNs560.schemesCurvesDef_22,
          coprod.inl_desc, coprod.inr_desc]
  have hfin := mvpoly_poly_coeff_eq_lem_106.schemes_curves_prop_of_scheme_lem_324
    (schemeDef_104 (S.schemeDef_268 (i + 1)) (S.schemeDef_120 i) (S.schemeDef_40 i))
  rw [hcomp] at hfin
  exact hfin

end SchemesCurvesNs560

def SchemesCurvesNs560.IsSchemePropPred26 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) : Prop :=
  ∀ i < S.mvpolyPolySuppDef, IsOpen (S.schemesCurvesDef_544 i)

def SchemesCurvesNs560.IsSchemePropPred4 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) : Prop :=
  ∀ i ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 i)

theorem schemes_curves_prop_of_scheme_lem_644 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)
    (hiso : SchemesCurvesNs560.IsSchemePropPred26 S) (h_step_hyp_18930 : SchemesCurvesNs560.IsSchemePropPred4 S) :
    S.IsSchemesCurvesLtPred8 := by
  intro i hi
  rw [S.schemes_curves_eq_lem_1852 i]
  exact SchemesCurvesNs560.schemes_curves_prop_lem_1692 S i
    (SchemesCurvesNs560.schemes_curves_prop_lem_1352 S i hi (hiso i hi) h_step_hyp_18930)

def SchemeStruct18 (A : IdealSchemeStruct58.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492),
    SchemesCurvesNs560.IsSchemePropPred26 (D.schemesCurvesDef_384 A)

theorem schemes_curves_prop_of_scheme_lem_518 (A : IdealSchemeStruct58.{u}) (k : Type u) [Field k] [CharZero k]
    (Y : Scheme.{u}) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) :
    SchemesCurvesNs560.IsSchemePropPred4 (D.schemesCurvesDef_384 A) := by
  intro i hi
  exact SchemesCurvesNs560.schemes_curves_prop_lem_1424 (D.schemesCurvesDef_384 A) i hi

theorem schemes_curves_prop_lem_354 (A : IdealSchemeStruct58.{u}) (h : SchemeStruct18 A) :
    SchemeStruct58 A := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _ D
  exact schemes_curves_prop_of_scheme_lem_644 (D.schemesCurvesDef_384 A) (h k Y polynomial_rings_eq_lem_6492 D)
    (schemes_curves_prop_of_scheme_lem_518 A k Y polynomial_rings_eq_lem_6492 D)

def idealSchemeSchemeDef {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem ideal_scheme_eq_lem_4 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    idealSchemeSchemeDef f C =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X) := rfl

theorem supp_eq_of_scheme_lem_2 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    ((idealSchemeSchemeDef f C).support : Set ↥X) = closure (⇑f.base '' C) := by
  rw [ideal_scheme_eq_lem_4]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem supp_eq_of_closed_scheme_lem_2 {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z)
    (hC : IsClosed (⇑f.base '' C)) :
    ((idealSchemeSchemeDef f C).support : Set ↥X) = ⇑f.base '' C := by
  rw [supp_eq_of_scheme_lem_2 f C, hC.closure_eq]

theorem schemes_curves_prop_of_scheme_lem_198 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X)
    (hC : C ∈ irreducibleComponents ↥X) : IsClopen C :=
  schemes_curves_prop_of_scheme_lem_170 p inferInstance hC

theorem ideal_scheme_prop_lem_8 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X) (hC : IsClopen C) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds ↥X)).subschemeι ≫ p) := by
  have h_step_hyp_49262 : AlgebraicGeometry.IsReduced X := schemes_curves_prop_of_scheme_lem_194 p
  obtain ⟨e, he⟩ := ideal_scheme_eq_of_closed_lem_2
    (⟨C, hC.isOpen⟩ : X.Opens) hC.isClosed
  have key : AlgebraicGeometry.Smooth
      ((e.hom ≫ Scheme.Opens.ι (⟨C, hC.isOpen⟩ : X.Opens)) ≫ p) := inferInstance
  rw [he] at key
  exact key

namespace SchemesCurvesNs560

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

variable (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)

def schemesCurvesDef_80 (i : ℕ) : S.artinGaloisDef_40 i ⟶ Spec (CommRingCat.of k) :=
  S.schemesCurvesDef_470.schemesCurvesDef_52 i ≫ S.idealSchemeDef_48

theorem schemes_curves_eq_lem_660 (i : ℕ) :
    S.schemesCurvesDef_80 i = S.schemesCurvesDef_470.schemesCurvesDef_52 i ≫ S.idealSchemeDef_48 := rfl

def schemesCurvesDef_152 (i : ℕ) : S.schemeDef_268 i ⟶ Spec (CommRingCat.of k) :=
  S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_80 i

theorem schemes_curves_eq_lem_1262 (i : ℕ) :
    S.schemesCurvesDef_152 i = S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_80 i := rfl

theorem schemes_curves_finite_lem_38 (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) :
    AlgebraicGeometry.LocallyOfFiniteType (S.schemesCurvesDef_80 i) := by
  have key : ∀ j : ℕ, j ≤ S.mvpolyPolySuppDef →
      AlgebraicGeometry.LocallyOfFiniteType (S.schemesCurvesDef_470.schemesCurvesDef_52 j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_120]
      infer_instance
    | succ n ih =>
      intro hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (S.schemesCurvesDef_470.schemesCurvesDef_52 n) :=
        ih (Nat.le_of_succ_le hn)
      have hno : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 n) :=
        S.schemes_curves_prop_lem_1424 n (Nat.le_of_succ_le hn)
      have h_step_hyp_2004 : AlgebraicGeometry.IsProper (S.schemesCurvesDef_470.schemesCurvesDef_78 n) :=
        schemes_curves_eq_lem_3982 (S.artinGaloisDef_40 n) (S.artinGaloisDef_40 (n + 1)) (S.schemesCurvesDef_470.schemesCurvesDef_78 n)
          (S.idealDef_184 n) (S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 n hn)
      have h_finite_hyp_126 : AlgebraicGeometry.LocallyOfFiniteType (S.schemesCurvesDef_470.schemesCurvesDef_78 n) :=
        inferInstance
      rw [SchemesCurvesNs174.schemes_curves_eq_lem_3602]
      infer_instance
  have := key i hi
  rw [S.schemes_curves_eq_lem_660 i]
  infer_instance

theorem schemes_curves_finite_lem_8 (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) :
    AlgebraicGeometry.LocallyOfFiniteType (S.schemesCurvesDef_152 i) := by
  have h_step_hyp_24042 : AlgebraicGeometry.LocallyOfFiniteType (S.schemesCurvesDef_80 i) :=
    S.schemes_curves_finite_lem_38 i hi
  have hι : AlgebraicGeometry.LocallyOfFiniteType (S.IsSchemesCurvesLePred14 i) := inferInstance
  rw [S.schemes_curves_eq_lem_1262 i]
  infer_instance

end SchemesCurvesNs560

end SchemesCurvesNs936

end
