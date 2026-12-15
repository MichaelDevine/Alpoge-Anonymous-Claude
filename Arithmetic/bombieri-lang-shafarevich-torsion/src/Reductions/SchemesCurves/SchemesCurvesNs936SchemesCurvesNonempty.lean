import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_nonempty_lem_6
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    {V : Set X} (hV : Dense V) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    (C ∩ V).Nonempty := by
  classical
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have h_prod_hyp_16 : (irreducibleComponents X \ {C}).Finite := hfin.subset (fun _ h => h.1)
  have h_step_hyp_45642 : IsIrreducible C := hC.1
  have h_closed_hyp_82 : IsClosed (⋃₀ (irreducibleComponents X \ {C})) := by
    rw [Set.sUnion_eq_biUnion]
    exact h_prod_hyp_16.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents _ hC'.1
  have h_subset_hyp_76 : ¬ C ⊆ ⋃₀ (irreducibleComponents X \ {C}) := by
    intro hsub
    have h_step_hyp_7400 : C ⊆ ⋃₀ (↑h_prod_hyp_16.toFinset : Set (Set X)) := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨z, hz, h_eq_hyp_5310⟩ := isIrreducible_iff_sUnion_isClosed.mp h_step_hyp_45642 h_prod_hyp_16.toFinset
      (fun z hz => isClosed_of_mem_irreducibleComponents _ (h_prod_hyp_16.mem_toFinset.mp hz).1) h_step_hyp_7400
    have hz' : z ∈ irreducibleComponents X \ {C} := h_prod_hyp_16.mem_toFinset.mp hz
    have h_irred_hyp_94 : IsIrreducible z := hz'.1.1
    have hzC : z ⊆ C := hC.2 h_irred_hyp_94 h_eq_hyp_5310
    exact hz'.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hzC h_eq_hyp_5310))
  obtain ⟨x, hxC, hxF⟩ := Set.not_subset.mp h_subset_hyp_76
  have h_step_hyp_29072 : (⋃₀ (irreducibleComponents X \ {C}))ᶜ ⊆ C := by
    intro y hy
    by_contra h_step_hyp_36306
    have coeff_ne_zero_of_val_lem : irreducibleComponent y ≠ C := by
      intro h
      apply h_step_hyp_36306
      rw [← h]
      exact mem_irreducibleComponent
    have hmem : irreducibleComponent y ∈ irreducibleComponents X \ {C} :=
      ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hmm => coeff_ne_zero_of_val_lem (Set.mem_singleton_iff.mp hmm)⟩
    exact hy (Set.mem_sUnion.mpr ⟨irreducibleComponent y, hmem, mem_irreducibleComponent⟩)
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hV x) _ h_closed_hyp_82.isOpen_compl hxF
  exact ⟨y, h_step_hyp_29072 hyU, hyV⟩

namespace SchemesCurvesNs560

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

variable (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)

theorem closed_prop_lem_32 (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 i).base := by
  have hrange : Set.range ⇑(S.IsSchemesCurvesLePred14 i).base
      = ((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  refine ⟨(S.IsSchemesCurvesLePred14 i).isEmbedding, ?_⟩
  rw [hrange]
  exact (S.idealDef_222 i).support.2

theorem schemes_curves_prop_lem_696
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef) :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i) := by
  have := hN i hi
  exact S.schemes_curves_prop_lem_1030 i inferInstance

theorem supp_prop_lem_8 (i : ℕ) (C : Set ↥(S.schemeDef_268 i))
    (hC : C ∈ irreducibleComponents ↥(S.schemeDef_268 i)) (hfr : C ∉ S.IsSuppAbsIffPred2 i)
    (η : ↥(S.schemeDef_268 i)) (hη : IsGenericPoint η C) :
    (S.IsSchemesCurvesLePred14 i).base η ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
  intro hmem
  have h_step_hyp_21680 : closure ({η} : Set ↥(S.schemeDef_268 i)) = C := hη
  have hclosed : IsClosed
      (⇑(S.IsSchemesCurvesLePred14 i).base ⁻¹' ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) :=
    IsClosed.preimage (S.IsSchemesCurvesLePred14 i).base.hom.continuous ((S.idealDef_184 i).support).2
  have h_mem_hyp_2002 : η ∈ ⇑(S.IsSchemesCurvesLePred14 i).base ⁻¹' ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) :=
    hmem
  have hsub : C ⊆ ⇑(S.IsSchemesCurvesLePred14 i).base ⁻¹' ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
    rw [← h_step_hyp_21680]
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h_mem_hyp_2002)
  exact hfr ((S.supp_iff_lem_74 i C).mpr ⟨hC, Set.image_subset_iff.mpr hsub⟩)

theorem supp_eq_lem_48 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (i : ℕ) (hi : i < S.mvpolyPolySuppDef) :
    Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base =
      closure (⇑(S.idealDef_10 i).base ⁻¹'
        (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
          ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)))) := by
  have h_step_hyp_28792 : AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 (i + 1)) := hN (i + 1) hi
  have hns : TopologicalSpace.NoetherianSpace ↥(S.artinGaloisDef_40 (i + 1)) := inferInstance
  have hqc := S.schemes_curves_prop_lem_980 i hns
  have h1 : Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base
      = ((S.idealDef_222 (i + 1)).support : Set ↥(S.artinGaloisDef_40 (i + 1))) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  rw [h1]
  exact supp_eq_of_ideal_scheme_lem_36 (S.idealDef_10 i) (S.idealDef_184 i) (S.idealDef_222 i)

abbrev IsSuppIffPred6 (i : ℕ) : (S.artinGaloisDef_40 i).Opens := (S.idealDef_184 i).support.compl

@[simp] theorem supp_iff_lem_62 (i : ℕ) (x : ↥(S.artinGaloisDef_40 i)) :
    x ∈ S.IsSuppIffPred6 i ↔ x ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := Iff.rfl

theorem schemes_curves_dvd_lem_2 (i : ℕ) (hi : i < S.mvpolyPolySuppDef) :
    CategoryTheory.IsIso (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) := by
  have h : SchemesCurvesNs742 (S.idealDef_10 i) (S.idealDef_184 i) :=
    S.schemesCurvesDef_470.schemes_curves_prop_lem_1402 i hi
  have h1 := h.core_arithmetic_prop_of_inj_lem (S.idealDef_184 i).support.compl
  rw [supp_scheme_eq_of_ideal_lem (S.idealDef_184 i)] at h1
  exact h1.schemes_curves_prop_of_ideal_scheme_lem_276

def IsSuppIffPred4 (i : ℕ) : (S.schemeDef_268 i).Opens :=
  (TopologicalSpace.Opens.map (S.IsSchemesCurvesLePred14 i).base).obj (S.IsSuppIffPred6 i)

@[simp] theorem supp_iff_lem_36 (i : ℕ) (x : ↥(S.schemeDef_268 i)) :
    x ∈ S.IsSuppIffPred4 i ↔
      (S.IsSchemesCurvesLePred14 i).base x ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := Iff.rfl

theorem schemes_curves_eq_of_supp_lem_2 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (i : ℕ) (hi : i < S.mvpolyPolySuppDef)
    (x : ↥(S.schemeDef_268 (i + 1)))
    (hx : (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base x) ∉
      ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)))
    (ξ : ↥(S.schemeDef_268 i)) (hξ : ξ ⤳ (S.schemesCurvesDef_570 i).base x) :
    ∃ z : ↥(S.schemeDef_268 (i + 1)), z ⤳ x ∧ (S.schemesCurvesDef_570 i).base z = ξ := by
  classical
  have h_step_hyp_3586 : CategoryTheory.IsIso (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) :=
    S.schemes_curves_dvd_lem_2 i hi
  have h_cont_hyp_144 : Continuous ⇑(S.IsSchemesCurvesLePred14 i).base := (S.IsSchemesCurvesLePred14 i).base.hom.continuous
  have h_cont_hyp_8 : Continuous ⇑(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base :=
    (Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base.hom.continuous
  have h_cont_hyp_208 : Continuous ⇑(CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base :=
    (CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base.hom.continuous
  have hcomm : ∀ w : ↥(S.schemeDef_268 (i + 1)),
      (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base w)
        = (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base w) := by
    intro w
    have h2 : (S.schemesCurvesDef_570 i ≫ S.IsSchemesCurvesLePred14 i).base w
        = (S.IsSchemesCurvesLePred14 (i + 1) ≫ S.idealDef_10 i).base w := by
      rw [S.schemes_curves_eq_lem_3074 i]
    exact h2
  have h_step_hyp_35548 : Set.range ⇑(S.IsSchemesCurvesLePred14 i).base
      = ((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have h_step_hyp_23710 : Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base
      = closure (⇑(S.idealDef_10 i).base ⁻¹'
        (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
          ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)))) :=
    S.supp_eq_lem_48 hN i hi
  have h_closed_hyp_84 : Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base :=
    S.closed_prop_lem_32 (i + 1)
  have h_step_hyp_32018 : Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 i).base := S.closed_prop_lem_32 i
  have h_poly_hyp_18 : Set.range ⇑(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base
      = ((S.IsSuppIffPred6 i : (S.artinGaloisDef_40 i).Opens) : Set ↥(S.artinGaloisDef_40 i)) := by
    rw [Scheme.Opens.range_ι]
  have h_le_hyp_8202 : Set.range ⇑(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base
      = ((S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i : (S.artinGaloisDef_40 (i + 1)).Opens) :
          Set ↥(S.artinGaloisDef_40 (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have h_inj_hyp_116 : Function.Injective ⇑(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base :=
    (Scheme.Opens.ι (S.IsSuppIffPred6 i)).isEmbedding.injective
  have h_step_hyp_14792 : IsOpenMap ⇑(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base := by
    refine (Scheme.Opens.ι (S.IsSuppIffPred6 i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [h_poly_hyp_18]
    exact (S.IsSuppIffPred6 i).2
  have h_step_hyp_53328 : ∀ w : ↥((S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i).toScheme),
      (Scheme.Opens.ι (S.IsSuppIffPred6 i)).base
          ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base w)
        = (S.idealDef_10 i).base
          ((Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base w) := by
    intro w
    have h2 : ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) ≫
          Scheme.Opens.ι (S.IsSuppIffPred6 i)).base w
        = (Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i) ≫ S.idealDef_10 i).base w := by
      rw [morphismRestrict_ι]
    exact h2
  have h_step_hyp_57372 : ∀ y : ↥((S.IsSuppIffPred6 i).toScheme),
      (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base
          ((CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) ≫
        (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have h_step_hyp_33390 : ∀ w : ↥((S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i).toScheme),
      (CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base
          ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base w) = w := by
    intro w
    have h2 : ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) ≫
        CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base w = w := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.artinGaloisDef_40 i),
      c ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) →
      ∃ c' : ↥(S.artinGaloisDef_40 (i + 1)), (S.idealDef_10 i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base := by
      rw [h_poly_hyp_18]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base
      ((CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base y), ?_⟩
    rw [← h_step_hyp_53328, h_step_hyp_57372, hy]
  have hK2 : ∀ c' e' : ↥(S.artinGaloisDef_40 (i + 1)),
      (S.idealDef_10 i).base c' ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) →
      (S.idealDef_10 i).base e' ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) →
      (S.idealDef_10 i).base e'
          ∈ closure ({(S.idealDef_10 i).base c'} : Set ↥(S.artinGaloisDef_40 i)) →
      e' ∈ closure ({c'} : Set ↥(S.artinGaloisDef_40 (i + 1))) := by
    intro c' e' hc' matrix_linear_eq_zero_lem_1192 mvpoly_poly_submodule_exists_lem_6
    have prop_fld_290 : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base := by
      rw [h_le_hyp_8202]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base := by
      rw [h_le_hyp_8202]
      exact matrix_linear_eq_zero_lem_1192
    obtain ⟨w₁, hw₁⟩ := prop_fld_290
    obtain ⟨w₂, hw₂⟩ := he''
    have h_scheme_hyp_12 : (Scheme.Opens.ι (S.IsSuppIffPred6 i)).base
          ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base w₂)
        ∈ closure ({(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base
          ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base w₁)} : Set ↥(S.artinGaloisDef_40 i)) := by
      rw [h_step_hyp_53328 w₂, h_step_hyp_53328 w₁, hw₁, hw₂]
      exact mvpoly_poly_submodule_exists_lem_6
    have h_eq_hyp_4080 := IsOpenMap.schemes_curves_mem_of_inj_lem h_step_hyp_14792 h_inj_hyp_116 h_scheme_hyp_12
    have h_eq_hyp_3278 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_eq_hyp_4080).map h_cont_hyp_208)
    rw [h_step_hyp_33390 w₂, h_step_hyp_33390 w₁] at h_eq_hyp_3278
    have h_eq_hyp_9080 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_eq_hyp_3278).map h_cont_hyp_8)
    rw [hw₁, hw₂] at h_eq_hyp_9080
    exact h_eq_hyp_9080
  have h_mem_hyp_2404 : (S.schemesCurvesDef_570 i).base x ∈ closure ({ξ} : Set ↥(S.schemeDef_268 i)) :=
    specializes_iff_mem_closure.mp hξ
  have h1 : (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base x)
      ∈ closure ({(S.IsSchemesCurvesLePred14 i).base ξ} : Set ↥(S.artinGaloisDef_40 i)) :=
    specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h_mem_hyp_2404).map h_cont_hyp_144)
  have h_mem_hyp_1574 : (S.IsSchemesCurvesLePred14 i).base ξ ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
    obtain ⟨t, htc, primeSpectrumIdealPrimeDef⟩ := (mem_closure_iff.mp h1)
      (((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))ᶜ)
      ((S.idealDef_184 i).support.2).isOpen_compl hx
    rw [Set.mem_singleton_iff] at primeSpectrumIdealPrimeDef
    rwa [primeSpectrumIdealPrimeDef] at htc
  obtain ⟨c', hc'⟩ := hK1 ((S.IsSchemesCurvesLePred14 i).base ξ) h_mem_hyp_1574
  have h_mem_hyp_952 : c' ∈ ⇑(S.idealDef_10 i).base ⁻¹'
      (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
        ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) := by
    have h5 : (S.idealDef_10 i).base c' ∈ (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
        ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) := by
      rw [hc']
      refine ⟨?_, h_mem_hyp_1574⟩
      rw [← h_step_hyp_35548]
      exact Set.mem_range_self ξ
    exact h5
  have h_mem_hyp_2964 : c' ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base := by
    rw [h_step_hyp_23710]
    exact subset_closure h_mem_hyp_952
  obtain ⟨z, hz⟩ := h_mem_hyp_2964
  have hfz : (S.schemesCurvesDef_570 i).base z = ξ := by
    apply h_step_hyp_32018.injective
    rw [hcomm z, hz, hc']
  refine ⟨z, ?_, hfz⟩
  have hspec : (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base x)
      ∈ closure ({(S.idealDef_10 i).base c'} : Set ↥(S.artinGaloisDef_40 i)) := by
    rw [hc', ← hcomm x]
    exact h1
  have core_arithmetic_exists_lem_630 := hK2 c' ((S.IsSchemesCurvesLePred14 (i + 1)).base x) (by rw [hc']; exact h_mem_hyp_1574)
    (by rw [← hcomm x]; exact hx) hspec
  rw [← hz] at core_arithmetic_exists_lem_630
  exact h_closed_hyp_84.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr core_arithmetic_exists_lem_630)

abbrev IsSuppIffPred2 (i : ℕ) : (S.schemeDef_268 (i + 1)).Opens :=
  (TopologicalSpace.Opens.map (S.schemesCurvesDef_570 i).base).obj (S.IsSuppIffPred4 i)

theorem supp_iff_lem_70 (i : ℕ) (x : ↥(S.schemeDef_268 (i + 1))) :
    x ∈ S.IsSuppIffPred2 i ↔
      (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base x) ∉
        ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := Iff.rfl

theorem schemes_curves_mem_lem_230 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (i : ℕ) (hi : i < S.mvpolyPolySuppDef)
    (C : Set ↥(S.schemeDef_268 (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.schemeDef_268 (i + 1)))
    (η : ↥(S.schemeDef_268 (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.schemeDef_268 i), C' ∈ irreducibleComponents ↥(S.schemeDef_268 i) ∧
      IsGenericPoint ((S.schemesCurvesDef_570 i).base η) C' ∧ C' ∉ S.IsSuppAbsIffPred2 i := by
  classical
  have h_step_hyp_50650 : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 (i + 1)) :=
    S.schemes_curves_prop_lem_696 hN (i + 1) hi
  have h_step_hyp_3586 : CategoryTheory.IsIso (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) :=
    S.schemes_curves_dvd_lem_2 i hi
  have h_cont_hyp_144 : Continuous ⇑(S.IsSchemesCurvesLePred14 i).base := (S.IsSchemesCurvesLePred14 i).base.hom.continuous
  have h_cont_hyp_148 : Continuous ⇑(S.schemesCurvesDef_570 i).base := (S.schemesCurvesDef_570 i).base.hom.continuous
  have h_cont_hyp_8 : Continuous ⇑(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base :=
    (Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base.hom.continuous
  have h_cont_hyp_208 : Continuous ⇑(CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base :=
    (CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.schemeDef_268 (i + 1)),
      (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base x)
        = (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base x) := by
    intro x
    have h2 : (S.schemesCurvesDef_570 i ≫ S.IsSchemesCurvesLePred14 i).base x
        = (S.IsSchemesCurvesLePred14 (i + 1) ≫ S.idealDef_10 i).base x := by
      rw [S.schemes_curves_eq_lem_3074 i]
    exact h2
  have h_step_hyp_35548 : Set.range ⇑(S.IsSchemesCurvesLePred14 i).base
      = ((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have h_step_hyp_23710 : Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base
      = closure (⇑(S.idealDef_10 i).base ⁻¹'
        (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
          ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)))) :=
    S.supp_eq_lem_48 hN i hi
  have h_closed_hyp_84 : Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base :=
    S.closed_prop_lem_32 (i + 1)
  have h_step_hyp_32018 : Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 i).base := S.closed_prop_lem_32 i
  have h_poly_hyp_18 : Set.range ⇑(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base
      = ((S.IsSuppIffPred6 i : (S.artinGaloisDef_40 i).Opens) : Set ↥(S.artinGaloisDef_40 i)) := by
    rw [Scheme.Opens.range_ι]
  have h_le_hyp_8202 : Set.range ⇑(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base
      = ((S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i : (S.artinGaloisDef_40 (i + 1)).Opens) :
          Set ↥(S.artinGaloisDef_40 (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have h_inj_hyp_116 : Function.Injective ⇑(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base :=
    (Scheme.Opens.ι (S.IsSuppIffPred6 i)).isEmbedding.injective
  have h_step_hyp_14792 : IsOpenMap ⇑(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base := by
    refine (Scheme.Opens.ι (S.IsSuppIffPred6 i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [h_poly_hyp_18]
    exact (S.IsSuppIffPred6 i).2
  have h_step_hyp_53328 : ∀ x : ↥((S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i).toScheme),
      (Scheme.Opens.ι (S.IsSuppIffPred6 i)).base
          ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base x)
        = (S.idealDef_10 i).base
          ((Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base x) := by
    intro x
    have h2 : ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) ≫
          Scheme.Opens.ι (S.IsSuppIffPred6 i)).base x
        = (Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i) ≫ S.idealDef_10 i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have h_step_hyp_57372 : ∀ y : ↥((S.IsSuppIffPred6 i).toScheme),
      (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base
          ((CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) ≫
        (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have h_step_hyp_33390 : ∀ x : ↥((S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i).toScheme),
      (CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base
          ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base x) = x := by
    intro x
    have h2 : ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) ≫
        CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.artinGaloisDef_40 i),
      c ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) →
      ∃ c' : ↥(S.artinGaloisDef_40 (i + 1)), (S.idealDef_10 i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base := by
      rw [h_poly_hyp_18]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base
      ((CategoryTheory.inv (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i)).base y), ?_⟩
    rw [← h_step_hyp_53328, h_step_hyp_57372, hy]
  have hK2 : ∀ c' e' : ↥(S.artinGaloisDef_40 (i + 1)),
      (S.idealDef_10 i).base c' ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) →
      (S.idealDef_10 i).base e' ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) →
      (S.idealDef_10 i).base e'
          ∈ closure ({(S.idealDef_10 i).base c'} : Set ↥(S.artinGaloisDef_40 i)) →
      e' ∈ closure ({c'} : Set ↥(S.artinGaloisDef_40 (i + 1))) := by
    intro c' e' hc' matrix_linear_eq_zero_lem_1192 mvpoly_poly_submodule_exists_lem_6
    have prop_fld_290 : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base := by
      rw [h_le_hyp_8202]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.idealDef_10 i ⁻¹ᵁ S.IsSuppIffPred6 i)).base := by
      rw [h_le_hyp_8202]
      exact matrix_linear_eq_zero_lem_1192
    obtain ⟨x, hx⟩ := prop_fld_290
    obtain ⟨w, hw⟩ := he''
    have h_scheme_hyp_12 : (Scheme.Opens.ι (S.IsSuppIffPred6 i)).base
          ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.IsSuppIffPred6 i)).base
          ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i).base x)} : Set ↥(S.artinGaloisDef_40 i)) := by
      rw [h_step_hyp_53328 w, h_step_hyp_53328 x, hx, hw]
      exact mvpoly_poly_submodule_exists_lem_6
    have h_eq_hyp_4080 := IsOpenMap.schemes_curves_mem_of_inj_lem h_step_hyp_14792 h_inj_hyp_116 h_scheme_hyp_12
    have h_eq_hyp_3278 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_eq_hyp_4080).map h_cont_hyp_208)
    rw [h_step_hyp_33390 w, h_step_hyp_33390 x] at h_eq_hyp_3278
    have h_eq_hyp_9080 := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr h_eq_hyp_3278).map h_cont_hyp_8)
    rw [hx, hw] at h_eq_hyp_9080
    exact h_eq_hyp_9080
  have h_step_hyp_38166 : (⇑(S.idealDef_10 i).base ⁻¹'
        (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
          ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))))
      ⊆ ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base ''
        (↑(S.IsSuppIffPred2 i) : Set ↥(S.schemeDef_268 (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base := by
      rw [h_step_hyp_23710]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.supp_iff_lem_70 i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have h_step_hyp_63350 : Dense (↑(S.IsSuppIffPred2 i) : Set ↥(S.schemeDef_268 (i + 1))) := by
    intro x
    have h2 := closure_mono h_step_hyp_38166
    rw [← h_step_hyp_23710] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [h_closed_hyp_84.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [h_closed_hyp_84.injective hyx] at hy
  have h_mem_hyp_58 : (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base η)
      ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
    obtain ⟨y, h_step_hyp_36306, hyV⟩ :=
      schemes_curves_nonempty_lem_6 h_step_hyp_63350 hC
    have hyc : y ∈ closure ({η} : Set ↥(S.schemeDef_268 (i + 1))) := by
      rw [hη]
      exact h_step_hyp_36306
    obtain ⟨z, hzV, h_step_hyp_4886⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.IsSuppIffPred2 i) : Set ↥(S.schemeDef_268 (i + 1)))
        (S.IsSuppIffPred2 i).2 hyV
    rw [Set.mem_singleton_iff] at h_step_hyp_4886
    rw [h_step_hyp_4886] at hzV
    exact (S.supp_iff_lem_70 i η).mp hzV
  have val_fld_4034 : ∀ ξ : ↥(S.schemeDef_268 i),
      (S.schemesCurvesDef_570 i).base η ∈ closure ({ξ} : Set ↥(S.schemeDef_268 i)) →
      ∃ z : ↥(S.schemeDef_268 (i + 1)), (S.schemesCurvesDef_570 i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.schemeDef_268 (i + 1))) := by
    intro ξ hmem
    have h1 : (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base η)
        ∈ closure ({(S.IsSchemesCurvesLePred14 i).base ξ} : Set ↥(S.artinGaloisDef_40 i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map h_cont_hyp_144)
    have h_mem_hyp_1574 : (S.IsSchemesCurvesLePred14 i).base ξ ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
      obtain ⟨t, htc, primeSpectrumIdealPrimeDef⟩ := (mem_closure_iff.mp h1)
        (((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))ᶜ)
        ((S.idealDef_184 i).support.2).isOpen_compl h_mem_hyp_58
      rw [Set.mem_singleton_iff] at primeSpectrumIdealPrimeDef
      rwa [primeSpectrumIdealPrimeDef] at htc
    obtain ⟨c', hc'⟩ := hK1 ((S.IsSchemesCurvesLePred14 i).base ξ) h_mem_hyp_1574
    have h_mem_hyp_952 : c' ∈ ⇑(S.idealDef_10 i).base ⁻¹'
        (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
          ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) := by
      have h5 : (S.idealDef_10 i).base c' ∈ (((S.idealDef_222 i).support : Set ↥(S.artinGaloisDef_40 i)) \
          ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) := by
        rw [hc']
        refine ⟨?_, h_mem_hyp_1574⟩
        rw [← h_step_hyp_35548]
        exact Set.mem_range_self ξ
      exact h5
    have h_mem_hyp_2964 : c' ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base := by
      rw [h_step_hyp_23710]
      exact subset_closure h_mem_hyp_952
    obtain ⟨z, hz⟩ := h_mem_hyp_2964
    have hfz : (S.schemesCurvesDef_570 i).base z = ξ := by
      apply h_step_hyp_32018.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base η)
        ∈ closure ({(S.idealDef_10 i).base c'} : Set ↥(S.artinGaloisDef_40 i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have core_arithmetic_exists_lem_630 := hK2 c' ((S.IsSchemesCurvesLePred14 (i + 1)).base η) (by rw [hc']; exact h_mem_hyp_1574)
      (by rw [← hcomm η]; exact h_mem_hyp_58) hspec
    rw [← hz] at core_arithmetic_exists_lem_630
    exact specializes_iff_mem_closure.mp
      (h_closed_hyp_84.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr core_arithmetic_exists_lem_630))
  have h_step_hyp_62862 : closure ({(S.schemesCurvesDef_570 i).base η} : Set ↥(S.schemeDef_268 i))
      ∈ irreducibleComponents ↥(S.schemeDef_268 i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have h_ne_zero_hyp_416 : (S.schemesCurvesDef_570 i).base η ∈ closure ({ξ} : Set ↥(S.schemeDef_268 i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, h_ne_zero_hyp_1520⟩ := val_fld_4034 ξ h_ne_zero_hyp_416
    have h_eq_hyp_5310 : C ⊆ closure ({z} : Set ↥(S.schemeDef_268 (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_ne_zero_hyp_1520) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.schemeDef_268 (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure h_eq_hyp_5310
    have h_step_hyp_4886 : z ∈ closure ({η} : Set ↥(S.schemeDef_268 (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have h_mem_hyp_1266 : ξ ∈ closure ({(S.schemesCurvesDef_570 i).base η} : Set ↥(S.schemeDef_268 i)) := by
      have mvpoly_poly_coeff_eq_lem_106 := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr h_step_hyp_4886).map h_cont_hyp_148)
      rwa [hfz] at mvpoly_poly_coeff_eq_lem_106
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.schemeDef_268 i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr h_mem_hyp_1266) isClosed_closure hd'
  have h_step_hyp_20660 : closure ({(S.schemesCurvesDef_570 i).base η} : Set ↥(S.schemeDef_268 i))
      ∉ S.IsSuppAbsIffPred2 i := by
    intro hfr
    have h2 := ((S.supp_iff_lem_74 i _).mp hfr).2
    exact h_mem_hyp_58 (h2 ⟨(S.schemesCurvesDef_570 i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.schemesCurvesDef_570 i).base η} : Set ↥(S.schemeDef_268 i)), h_step_hyp_62862, rfl, h_step_hyp_20660⟩

def absDef_332 (j : ℕ) : (n : ℕ) → (S.artinGaloisDef_40 (j + n) ⟶ S.artinGaloisDef_40 j)
  | 0 => 𝟙 _
  | (n + 1) => S.idealDef_10 (j + n) ≫ absDef_332 j n

@[simp] theorem schemes_curves_eq_lem_3648 (j : ℕ) : S.absDef_332 j 0 = 𝟙 _ := rfl

@[simp] theorem schemes_curves_eq_lem_2090 (j n : ℕ) :
    S.absDef_332 j (n + 1) = S.idealDef_10 (j + n) ≫ S.absDef_332 j n := rfl

def absDef_168 (j : ℕ) : (n : ℕ) → (S.schemeDef_268 (j + n + 1) ⟶ S.schemeDef_268 j)
  | 0 => S.schemesCurvesDef_570 j
  | (n + 1) => S.schemesCurvesDef_570 (j + n + 1) ≫ absDef_168 j n

@[simp] theorem schemes_curves_eq_lem_1838 (j : ℕ) : S.absDef_168 j 0 = S.schemesCurvesDef_570 j := rfl

@[simp] theorem schemes_curves_eq_lem_1686 (j n : ℕ) :
    S.absDef_168 j (n + 1) = S.schemesCurvesDef_570 (j + n + 1) ≫ S.absDef_168 j n := rfl

private def IsSuppMemPred2 (i j : ℕ) (f : S.artinGaloisDef_40 i ⟶ S.artinGaloisDef_40 j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.schemeDef_268 i), C ∉ S.IsSuppAbsIffPred2 i →
    ∀ η : ↥(S.schemeDef_268 i), IsGenericPoint η C →
      f.base ((S.IsSchemesCurvesLePred14 i).base η) ∉ ((S.idealDef_184 j).support : Set ↥(S.artinGaloisDef_40 j))

private def IsSuppMemPred4 (i j : ℕ) (f : S.artinGaloisDef_40 i ⟶ S.artinGaloisDef_40 j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.schemeDef_268 i),
    ∀ η : ↥(S.schemeDef_268 i), IsGenericPoint η C →
      f.base ((S.IsSchemesCurvesLePred14 i).base η) ∉ ((S.idealDef_184 j).support : Set ↥(S.artinGaloisDef_40 j))

private theorem schemes_curves_prop_lem_1472 (i j : ℕ)
    (f : S.artinGaloisDef_40 i ⟶ S.artinGaloisDef_40 j) (h : IsSuppMemPred4 S i j f) :
    IsSuppMemPred2 S i j f := by
  intro C hC _ η hη
  exact h C hC η hη

private theorem schemes_curves_prop_lem_958 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ l ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 l)) (i j : ℕ) (hi : i < S.mvpolyPolySuppDef)
    (f : S.artinGaloisDef_40 i ⟶ S.artinGaloisDef_40 j) (hf : IsSuppMemPred2 S i j f) :
    IsSuppMemPred4 S (i + 1) j (S.idealDef_10 i ≫ f) := by
  intro C hC η hη
  obtain ⟨C', hC', hgen, hfr⟩ := S.schemes_curves_mem_lem_230 hN i hi C hC η hη
  have hnot := hf C' hC' hfr ((S.schemesCurvesDef_570 i).base η) hgen
  have abelian_heights_eq_lem_1782 : (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base η)
      = (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base η) := by
    have h2 : (S.schemesCurvesDef_570 i ≫ S.IsSchemesCurvesLePred14 i).base η
        = (S.IsSchemesCurvesLePred14 (i + 1) ≫ S.idealDef_10 i).base η := by
      rw [S.schemes_curves_eq_lem_3074 i]
    exact h2
  rw [abelian_heights_eq_lem_1782] at hnot
  exact hnot

theorem supp_prop_lem [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (j n : ℕ)
    (hjn : j + n + 1 ≤ S.mvpolyPolySuppDef) (C : Set ↥(S.schemeDef_268 (j + n + 1)))
    (hC : C ∈ irreducibleComponents ↥(S.schemeDef_268 (j + n + 1)))
    (η : ↥(S.schemeDef_268 (j + n + 1))) (hη : IsGenericPoint η C) :
    (S.absDef_332 j (n + 1)).base ((S.IsSchemesCurvesLePred14 (j + n + 1)).base η) ∉
      ((S.idealDef_184 j).support : Set ↥(S.artinGaloisDef_40 j)) := by
  have key : ∀ m : ℕ, j + m + 1 ≤ S.mvpolyPolySuppDef →
      IsSuppMemPred4 S (j + m + 1) j (S.absDef_332 j (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm C₀ hC₀ h_eq_hyp_66 val_fld_4128
      obtain ⟨C', hC', hgen, hfr⟩ :=
        S.schemes_curves_mem_lem_230 hN (j + 0) (by omega) C₀ hC₀ h_eq_hyp_66 val_fld_4128
      have hnot := S.supp_prop_lem_8 (j + 0) C' hC' hfr
        ((S.schemesCurvesDef_570 (j + 0)).base h_eq_hyp_66) hgen
      have abelian_heights_eq_lem_1782 : (S.IsSchemesCurvesLePred14 (j + 0)).base ((S.schemesCurvesDef_570 (j + 0)).base h_eq_hyp_66)
          = (S.idealDef_10 (j + 0)).base ((S.IsSchemesCurvesLePred14 (j + 0 + 1)).base h_eq_hyp_66) := by
        have h2 : (S.schemesCurvesDef_570 (j + 0) ≫ S.IsSchemesCurvesLePred14 (j + 0)).base h_eq_hyp_66
            = (S.IsSchemesCurvesLePred14 (j + 0 + 1) ≫ S.idealDef_10 (j + 0)).base h_eq_hyp_66 := by
          rw [S.schemes_curves_eq_lem_3074 (j + 0)]
        exact h2
      rw [S.schemes_curves_eq_lem_2090 j 0, S.schemes_curves_eq_lem_3648, Category.comp_id, ← abelian_heights_eq_lem_1782]
      exact hnot
    | succ p ih =>
      intro hm
      have hw : IsSuppMemPred2 S (j + (p + 1)) j (S.absDef_332 j (p + 1)) :=
        schemes_curves_prop_lem_1472 S (j + p + 1) j
          (S.absDef_332 j (p + 1)) (ih (by omega))
      exact schemes_curves_prop_lem_958 S hN (j + (p + 1)) j (by omega)
        (S.absDef_332 j (p + 1)) hw
  exact key n hjn C hC η hη

end SchemesCurvesNs560

end SchemesCurvesNs936

end
