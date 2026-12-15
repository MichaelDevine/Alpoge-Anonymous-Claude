import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemesCurvesNs936

universe u

private def schemeDef_158 {X' X : Scheme.{u}} (φ : X' ⟶ X) {ι : Type u}
    (U : ι → X.Opens) : Set X'.Opens :=
  {W : X'.Opens | IsAffineOpen W ∧ ∃ i, W ≤ φ ⁻¹ᵁ (U i)}

private theorem schemes_curves_iff_of_scheme_lem_6 {X' X : Scheme.{u}} (φ : X' ⟶ X) {ι : Type u}
    (U : ι → X.Opens) {W : X'.Opens} :
    W ∈ schemeDef_158 φ U ↔ IsAffineOpen W ∧ ∃ i, W ≤ φ ⁻¹ᵁ (U i) :=
  Iff.rfl

theorem SchemeStruct14 {X' X : Scheme.{u}} [CompactSpace X']
    (φ : X' ⟶ X) {ι : Type u} (U : ι → X.Opens) (hU : iSup U = ⊤) :
    ∃ (κ : Type u) (_ : Finite κ) (V : κ → X'.Opens) (β : κ → ι),
      (∀ a, IsAffineOpen (V a)) ∧ (∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) ∧ iSup V = ⊤ := by
  classical
  have h_mem_hyp_2668 : ∀ W : schemeDef_158 φ U,
      IsAffineOpen (W : X'.Opens) ∧ ∃ i, (W : X'.Opens) ≤ φ ⁻¹ᵁ (U i) :=
    fun W => (schemes_curves_iff_of_scheme_lem_6 φ U).mp W.2
  have hcov : ∀ x : X', ∃ W : schemeDef_158 φ U, x ∈ ((W : X'.Opens) : Set X') := by
    intro x
    obtain ⟨i, hi⟩ : ∃ i, x ∈ (φ ⁻¹ᵁ (U i) : X'.Opens) := by
      have hx : φ.base x ∈ (⊤ : X.Opens) := by simp
      rw [← hU] at hx
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact ⟨i, hi⟩
    obtain ⟨W, hW, hxW, h_le_hyp_9018⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X') hi
    have hW' : IsAffineOpen W := hW
    exact ⟨⟨W, (schemes_curves_iff_of_scheme_lem_6 φ U).mpr ⟨hW', i, h_le_hyp_9018⟩⟩, hxW⟩
  have hcomp : IsCompact (Set.univ : Set X') := isCompact_univ
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
      (fun W : schemeDef_158 φ U => ((W : X'.Opens) : Set X'))
      (fun W => (W : X'.Opens).isOpen) (fun x _ => Set.mem_iUnion.mpr (hcov x))
  refine ⟨{W : schemeDef_158 φ U // W ∈ t}, inferInstance, fun a => (a.1 : X'.Opens),
    fun a => (h_mem_hyp_2668 a.1).2.choose, fun a => (h_mem_hyp_2668 a.1).1,
    fun a => (h_mem_hyp_2668 a.1).2.choose_spec, ?_⟩
  refine SetLike.coe_injective ?_
  rw [TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_forall fun x => ?_
  have hx := ht (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨W, h_prod_eq_hyp_8, hxW⟩ := hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, h_prod_eq_hyp_8⟩, hxW⟩

noncomputable def schemeDef_220 {X' X : Scheme.{u}} (φ : X' ⟶ X) {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    schemeSchemeDef_48 X' V ⟶ schemeSchemeDef_48 X U :=
  Sigma.desc fun a =>
    φ.resLE (U (β a)) (V a) (hβ a) ≫ Sigma.ι (fun i => (U i).toScheme) (β a)

@[simp]
theorem scheme_eq_lem_318 {X' X : Scheme.{u}} (φ : X' ⟶ X) {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) (a : κ) :
    Sigma.ι (fun a => (V a).toScheme) a ≫ schemeDef_220 φ U V β hβ =
      φ.resLE (U (β a)) (V a) (hβ a) ≫ Sigma.ι (fun i => (U i).toScheme) (β a) := by
  simp [schemeDef_220]

theorem schemes_curves_eq_of_scheme_lem_18 {X' X : Scheme.{u}} (φ : X' ⟶ X) {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    schemeDef_220 φ U V β hβ ≫ schemeDef_148 X U = schemeDef_148 X' V ≫ φ := by
  refine Limits.Sigma.hom_ext _ _ fun a => ?_
  rw [← Category.assoc, scheme_eq_lem_318, Category.assoc, scheme_eq_lem_96,
    scheme_eq_lem_342]
  simp

private theorem schemes_curves_dvd_of_scheme_lem {X' X : Scheme.{u}} (φ : X' ⟶ X)
    (U : X.Opens) (V : X'.Opens) (e : V ≤ φ ⁻¹ᵁ U) :
    φ.resLE U V e = X'.homOfLE e ≫ φ ∣_ U := by
  rw [← cancel_mono U.ι]
  simp

private theorem schemes_curves_prop_of_scheme_lem_348 {X' X : Scheme.{u}} (φ : X' ⟶ X) [Smooth φ]
    (U : X.Opens) (V : X'.Opens) (e : V ≤ φ ⁻¹ᵁ U) :
    Smooth (φ.resLE U V e) := by
  rw [schemes_curves_dvd_of_scheme_lem]
  infer_instance

theorem schemes_curves_prop_of_scheme_lem_382 {X' X : Scheme.{u}} (φ : X' ⟶ X) [Smooth φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    Smooth (schemeDef_220 φ U V β hβ) := by
  show Smooth (Sigma.desc fun a => φ.resLE (U (β a)) (V a) (hβ a) ≫
      Sigma.ι (fun i => (U i).toScheme) (β a))
  refine schemes_curves_prop_of_scheme_lem_30 _ fun a => ?_
  have := schemes_curves_prop_of_scheme_lem_348 φ (U (β a)) (V a) (hβ a)
  infer_instance

instance h_step_hyp_54294 {X' X : Scheme.{u}} (φ : X' ⟶ X) [Smooth φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    Smooth (schemeDef_220 φ U V β hβ) :=
  schemes_curves_prop_of_scheme_lem_382 φ U V β hβ

theorem SchemeStruct54 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    [LocallyOfFiniteType φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    LocallyOfFiniteType (schemeDef_220 φ U V β hβ) := by
  have h1 : LocallyOfFiniteType (schemeDef_148 X' V ≫ φ) := inferInstance
  have h2 : LocallyOfFiniteType (schemeDef_220 φ U V β hβ ≫ schemeDef_148 X U) := by
    rw [schemes_curves_eq_of_scheme_lem_18]
    exact h1
  exact locallyOfFiniteType_of_comp _ (schemeDef_148 X U)

instance h_step_hyp_44070 {X' X : Scheme.{u}} (φ : X' ⟶ X)
    [LocallyOfFiniteType φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    LocallyOfFiniteType (schemeDef_220 φ U V β hβ) :=
  SchemeStruct54 φ U V β hβ

end SchemesCurvesNs936
