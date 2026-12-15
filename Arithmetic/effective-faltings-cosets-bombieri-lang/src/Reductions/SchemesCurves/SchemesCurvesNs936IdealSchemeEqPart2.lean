import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def IsIdealSchemeEqPred10 : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), SchemesCurvesNs742 π Z → AlgebraicGeometry.IsNoetherian X'

structure ClosedClosedSchemeStruct {S : Scheme.{u}} (s : SchemesCurvesNs430 S) (n : ℕ) : Type (u + 1) where
  matrix_linear_exists_of_lin_indep_matrix_lem : Scheme.{u}
  emb : s.obj n ⟶ matrix_linear_exists_of_lin_indep_matrix_lem
  closed_fld_8 : AlgebraicGeometry.IsClosedImmersion emb
  prop_fld_1850 : n ≤ s.length → AlgebraicGeometry.IsNoetherian matrix_linear_exists_of_lin_indep_matrix_lem

private theorem closed_prop_of_scheme_lem_30 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (s : SchemesCurvesNs430 S) :
    AlgebraicGeometry.IsClosedImmersion (s.isoZero.hom ≫ ι) := by
  have : AlgebraicGeometry.IsClosedImmersion s.isoZero.hom := inferInstance
  infer_instance

private theorem schemes_curves_prop_of_ideal_scheme_lem_576 (hno : IsIdealSchemeEqPred10.{u})
    {A : Scheme.{u}} (hA : AlgebraicGeometry.IsNoetherian A) (Z : A.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (SchemesCurvesNs690 Z) := by
  have := hA
  exact hno A (SchemesCurvesNs690 Z) (SchemesCurvesNs690.proj Z) Z (SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 Z)

private theorem schemes_curves_eq_of_ideal_closed_lem_12 {S' A : Scheme.{u}} (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) :
    (idealSchemeIdealDef_14 σ J).comap σ = J := by
  have h : idealSchemeIdealDef_14 σ J = J.map σ := rfl
  rw [h]
  exact schemes_curves_eq_of_ideal_closed_lem_22 σ J

private theorem supp_subset_of_ideal_scheme_lem_18 {S' A : Scheme.{u}} (σ : S' ⟶ A) (Z : A.IdealSheafData) :
    σ.base ⁻¹' (Z.support : Set ↥A) ⊆ ((Z.comap σ).support : Set ↥S') := by
  simp [Scheme.IdealSheafData.support_comap]

private theorem closed_eq_of_ideal_lem (hres : SchemesCurvesNs810.{u})
    {S' A : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian A] (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) {S'' : Scheme.{u}}
    (f : S'' ⟶ S') (hf : SchemesCurvesNs742 f J)
    (hc : ∀ T ∈ irreducibleComponents ↥S', ¬ T ⊆ (J.support : Set ↥S')) :
    ∃ τ : S'' ⟶ SchemesCurvesNs690 (idealSchemeIdealDef_14 σ J),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ J) = f ≫ σ ∧
      τ.ker = idealIdealSchemeDef_4 (SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ J)) (idealSchemeIdealDef_14 σ J) σ.ker := by
  have hπ : SchemesCurvesNs742 (SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ J)) (idealSchemeIdealDef_14 σ J) :=
    SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 _
  have hcomap : (idealSchemeIdealDef_14 σ J).comap σ = J := schemes_curves_eq_of_ideal_closed_lem_12 σ J
  have hsupp : ∀ T ∈ irreducibleComponents ↥S',
      ¬ (σ.base '' T) ⊆ ((idealSchemeIdealDef_14 σ J).support : Set ↥A) := by
    intro T hT hsub
    refine hc T hT ?_
    have h2 := (Set.image_subset_iff.mp hsub).trans (supp_subset_of_ideal_scheme_lem_18 σ (idealSchemeIdealDef_14 σ J))
    rwa [hcomap] at h2
  obtain ⟨ψ, h_step_hyp_23498, h_step_hyp_6334⟩ := hres A (SchemesCurvesNs690 (idealSchemeIdealDef_14 σ J)) S' σ
    (SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ J)) (idealSchemeIdealDef_14 σ J) hπ hsupp
  rw [hcomap] at h_step_hyp_6334
  have hab : h_step_hyp_6334.lift f hf.1 ≫ ψ = f := h_step_hyp_6334.closed_eq_of_scheme_lem f hf.1
  have hba : hf.lift ψ h_step_hyp_6334.1 ≫ f = ψ := hf.closed_eq_of_scheme_lem ψ h_step_hyp_6334.1
  have h_step_hyp_41728 : h_step_hyp_6334.lift f hf.1 ≫ hf.lift ψ h_step_hyp_6334.1 = 𝟙 S'' := by
    refine hf.convex_measure_eq_lem_44 hf.1 ?_ (Category.id_comp f)
    rw [Category.assoc, hba, hab]
  have h_step_hyp_60098 : hf.lift ψ h_step_hyp_6334.1 ≫ h_step_hyp_6334.lift f hf.1 = 𝟙 _ := by
    refine h_step_hyp_6334.convex_measure_eq_lem_44 h_step_hyp_6334.1 ?_ (Category.id_comp ψ)
    rw [Category.assoc, hab, hba]
  have : IsIso (h_step_hyp_6334.lift f hf.1) := ⟨⟨hf.lift ψ h_step_hyp_6334.1, h_step_hyp_41728, h_step_hyp_60098⟩⟩
  refine ⟨h_step_hyp_6334.lift f hf.1 ≫
      (idealIdealSchemeDef_4 (SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ J)) (idealSchemeIdealDef_14 σ J) σ.ker).subschemeι,
    inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← h_step_hyp_23498, ← Category.assoc, hab]
  · rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _

private theorem closed_prop_of_supp_lem_6 (hres : SchemesCurvesNs810.{u})
    (h_step_hyp_26778 : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ∃ τ : s.obj (n + 1) ⟶ SchemesCurvesNs690 (idealSchemeIdealDef_14 σ (s.center n)),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ (s.center n)) = s.map n ≫ σ ∧
      τ.ker = idealIdealSchemeDef_4 (SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ (s.center n)))
          (idealSchemeIdealDef_14 σ (s.center n)) σ.ker := by
  have := hσ
  have := hA
  have : AlgebraicGeometry.IsLocallyNoetherian A := inferInstance
  exact closed_eq_of_ideal_lem hres σ (s.center n) (s.map n) (s.prop_fld_1030 n hn) hc

private def closedSuppDef_4 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    s.obj (n + 1) ⟶ SchemesCurvesNs690 (idealSchemeIdealDef_14 σ (s.center n)) :=
  (closed_prop_of_supp_lem_6 hres hno s n hn A σ hσ hA hc).choose

private theorem closed_prop_of_supp_lem_2 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    AlgebraicGeometry.IsClosedImmersion (closedSuppDef_4 hres hno s n hn A σ hσ hA hc) :=
  (closed_prop_of_supp_lem_6 hres hno s n hn A σ hσ hA hc).choose_spec.1

private theorem schemes_curves_eq_of_closed_supp_lem_6 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    closedSuppDef_4 hres hno s n hn A σ hσ hA hc ≫ SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ (s.center n)) =
      s.map n ≫ σ :=
  (closed_prop_of_supp_lem_6 hres hno s n hn A σ hσ hA hc).choose_spec.2.1

private theorem schemes_curves_eq_of_closed_supp_lem_8 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    (closedSuppDef_4 hres hno s n hn A σ hσ hA hc).ker =
      idealIdealSchemeDef_4 (SchemesCurvesNs690.proj (idealSchemeIdealDef_14 σ (s.center n)))
        (idealSchemeIdealDef_14 σ (s.center n)) σ.ker :=
  (closed_prop_of_supp_lem_6 hres hno s n hn A σ hσ hA hc).choose_spec.2.2

private def closedSchemeDef_4 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) : ClosedClosedSchemeStruct s 0 where
  matrix_linear_exists_of_lin_indep_matrix_lem := X
  emb := s.isoZero.hom ≫ ι
  closed_fld_8 := closed_prop_of_scheme_lem_30 ι s
  prop_fld_1850 := fun _ => inferInstance

private def suppSchemeDef (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : ClosedClosedSchemeStruct s n) :
    Σ t : ClosedClosedSchemeStruct s (n + 1), (t.matrix_linear_exists_of_lin_indep_matrix_lem ⟶ st.matrix_linear_exists_of_lin_indep_matrix_lem) :=
  if h : n < s.length then
    ⟨{ matrix_linear_exists_of_lin_indep_matrix_lem := SchemesCurvesNs690 (idealSchemeIdealDef_14 st.emb (s.center n))
       emb := closedSuppDef_4 hres hno s n h st.matrix_linear_exists_of_lin_indep_matrix_lem st.emb st.closed_fld_8
         (st.prop_fld_1850 (Nat.le_of_lt h)) (prop_fld_860 n h)
       closed_fld_8 := closed_prop_of_supp_lem_2 hres hno s n h st.matrix_linear_exists_of_lin_indep_matrix_lem st.emb
         st.closed_fld_8 (st.prop_fld_1850 (Nat.le_of_lt h)) (prop_fld_860 n h)
       prop_fld_1850 := fun _ =>
         schemes_curves_prop_of_ideal_scheme_lem_576 hno (st.prop_fld_1850 (Nat.le_of_lt h))
           (idealSchemeIdealDef_14 st.emb (s.center n)) },
     SchemesCurvesNs690.proj (idealSchemeIdealDef_14 st.emb (s.center n))⟩
  else
    ⟨{ matrix_linear_exists_of_lin_indep_matrix_lem := s.obj (n + 1)
       emb := 𝟙 (s.obj (n + 1))
       closed_fld_8 := inferInstance
       prop_fld_1850 := fun hle => absurd (Nat.lt_of_succ_le hle) h },
     s.map n ≫ st.emb⟩

private theorem schemes_curves_prop_of_supp_scheme_lem_6 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : ClosedClosedSchemeStruct s n) (h : n < s.length) :
    SchemesCurvesNs742 (suppSchemeDef hres hno s prop_fld_860 n st).2 (idealSchemeIdealDef_14 st.emb (s.center n)) := by
  unfold suppSchemeDef
  rw [dif_pos h]
  exact SchemesCurvesNs690.schemes_curves_prop_of_ideal_scheme_lem_118 _

private theorem schemes_curves_eq_of_supp_scheme_lem_2 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : ClosedClosedSchemeStruct s n) :
    (suppSchemeDef hres hno s prop_fld_860 n st).1.emb ≫ (suppSchemeDef hres hno s prop_fld_860 n st).2 =
      s.map n ≫ st.emb := by
  unfold suppSchemeDef
  by_cases h : n < s.length
  · rw [dif_pos h]
    exact schemes_curves_eq_of_closed_supp_lem_6 hres hno s n h st.matrix_linear_exists_of_lin_indep_matrix_lem st.emb st.closed_fld_8
      (st.prop_fld_1850 (Nat.le_of_lt h)) (prop_fld_860 n h)
  · rw [dif_neg h]
    exact Category.id_comp _

private theorem schemes_curves_eq_of_supp_scheme_lem_4 (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u}) {S : Scheme.{u}} (s : SchemesCurvesNs430 S)
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : ClosedClosedSchemeStruct s n) (h : n < s.length) :
    (suppSchemeDef hres hno s prop_fld_860 n st).1.emb.ker =
      idealIdealSchemeDef_4 (suppSchemeDef hres hno s prop_fld_860 n st).2
        (idealSchemeIdealDef_14 st.emb (s.center n)) st.emb.ker := by
  unfold suppSchemeDef
  rw [dif_pos h]
  exact schemes_curves_eq_of_closed_supp_lem_8 hres hno s n h st.matrix_linear_exists_of_lin_indep_matrix_lem st.emb st.closed_fld_8
    (st.prop_fld_1850 (Nat.le_of_lt h)) (prop_fld_860 n h)

private def closedSuppDef_8 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ∀ n : ℕ, ClosedClosedSchemeStruct s n := fun n =>
  Nat.rec (motive := fun n => ClosedClosedSchemeStruct s n) (closedSchemeDef_4 ι s)
    (fun m st => (suppSchemeDef hres hno s prop_fld_860 m st).1) n

private def closedSuppDef_6 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (closedSuppDef_8 ι s hres hno prop_fld_860 (n + 1)).matrix_linear_exists_of_lin_indep_matrix_lem ⟶ (closedSuppDef_8 ι s hres hno prop_fld_860 n).matrix_linear_exists_of_lin_indep_matrix_lem :=
  (suppSchemeDef hres hno s prop_fld_860 n (closedSuppDef_8 ι s hres hno prop_fld_860 n)).2

private theorem schemes_curves_prop_of_closed_supp_lem {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    SchemesCurvesNs742 (closedSuppDef_6 ι s hres hno prop_fld_860 n)
      (idealSchemeIdealDef_14 (closedSuppDef_8 ι s hres hno prop_fld_860 n).emb (s.center n)) :=
  schemes_curves_prop_of_supp_scheme_lem_6 hres hno s prop_fld_860 n (closedSuppDef_8 ι s hres hno prop_fld_860 n) hn

def closedSuppDef {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) : SchemesCurvesNs430 X where
  length := s.length
  obj := fun n => (closedSuppDef_8 ι s hres hno prop_fld_860 n).matrix_linear_exists_of_lin_indep_matrix_lem
  map := fun n => closedSuppDef_6 ι s hres hno prop_fld_860 n
  isoZero := Iso.refl X
  center := fun n => idealSchemeIdealDef_14 (closedSuppDef_8 ι s hres hno prop_fld_860 n).emb (s.center n)
  prop_fld_1030 := fun n hn => schemes_curves_prop_of_closed_supp_lem ι s hres hno prop_fld_860 n hn

def closedSuppDef_2 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    s.obj n ⟶ (closedSuppDef ι s hres hno prop_fld_860).obj n :=
  (closedSuppDef_8 ι s hres hno prop_fld_860 n).emb

@[simp]
theorem schemes_curves_eq_of_closed_supp_lem_20 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (closedSuppDef ι s hres hno prop_fld_860).length = s.length := rfl

theorem schemes_curves_eq_of_closed_supp_lem_16 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (closedSuppDef ι s hres hno prop_fld_860).obj 0 = X := rfl

theorem schemes_curves_eq_of_closed_supp_lem_10 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (closedSuppDef ι s hres hno prop_fld_860).isoZero = Iso.refl X := rfl

@[simp]
theorem schemes_curves_eq_of_closed_supp_lem_12 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (closedSuppDef ι s hres hno prop_fld_860).center n =
      idealSchemeIdealDef_14 (closedSuppDef_2 ι s hres hno prop_fld_860 n) (s.center n) := rfl

theorem schemes_curves_prop_of_closed_supp_lem_2 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((closedSuppDef ι s hres hno prop_fld_860).obj n) :=
  (closedSuppDef_8 ι s hres hno prop_fld_860 n).prop_fld_1850 hn

theorem closed_prop_of_supp_lem {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (closedSuppDef_2 ι s hres hno prop_fld_860 n) :=
  (closedSuppDef_8 ι s hres hno prop_fld_860 n).closed_fld_8

theorem schemes_curves_eq_of_closed_supp_lem_18 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    closedSuppDef_2 ι s hres hno prop_fld_860 0 = s.isoZero.hom ≫ ι := rfl

theorem schemes_curves_eq_of_closed_supp_lem_2 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    closedSuppDef_2 ι s hres hno prop_fld_860 (n + 1) ≫ (closedSuppDef ι s hres hno prop_fld_860).map n =
      s.map n ≫ closedSuppDef_2 ι s hres hno prop_fld_860 n :=
  schemes_curves_eq_of_supp_scheme_lem_2 hres hno s prop_fld_860 n (closedSuppDef_8 ι s hres hno prop_fld_860 n)

theorem schemes_curves_eq_of_closed_supp_lem {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    (closedSuppDef_2 ι s hres hno prop_fld_860 (n + 1)).ker =
      idealIdealSchemeDef_4 ((closedSuppDef ι s hres hno prop_fld_860).map n)
        ((closedSuppDef ι s hres hno prop_fld_860).center n)
        (closedSuppDef_2 ι s hres hno prop_fld_860 n).ker :=
  schemes_curves_eq_of_supp_scheme_lem_4 hres hno s prop_fld_860 n (closedSuppDef_8 ι s hres hno prop_fld_860 n) hn

theorem schemes_curves_prop_of_closed_supp_lem_4 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : SchemesCurvesNs430 S) (hres : SchemesCurvesNs810.{u})
    (hno : IsIdealSchemeEqPred10.{u})
    (prop_fld_860 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    SchemesCurvesNs960 ι s.schemesCurvesDef_28 (closedSuppDef ι s hres hno prop_fld_860).schemesCurvesDef_28 := by
  refine ⟨rfl, ⟨fun i _ => closedSuppDef_2 ι s hres hno prop_fld_860 i,
    fun i _ => closed_prop_of_supp_lem ι s hres hno prop_fld_860 i, ?_, ?_, ?_, ?_⟩⟩
  · show (s.isoZero.hom ≫ ι) ≫ 𝟙 X = s.isoZero.hom ≫ ι
    exact Category.comp_id _
  · intro i hi
    show closedSuppDef_2 ι s hres hno prop_fld_860 (i + 1) ≫
        (closedSuppDef ι s hres hno prop_fld_860).schemesCurvesDef_28.schemesCurvesDef_78 i =
      s.schemesCurvesDef_28.schemesCurvesDef_78 i ≫ closedSuppDef_2 ι s hres hno prop_fld_860 i
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_3706, SchemesCurvesNs430.schemes_curves_eq_lem_3706]
    exact schemes_curves_eq_of_closed_supp_lem_2 ι s hres hno prop_fld_860 i
  · intro i _
    rfl
  · intro i hi
    show (closedSuppDef_2 ι s hres hno prop_fld_860 (i + 1)).ker =
      idealIdealSchemeDef_4 ((closedSuppDef ι s hres hno prop_fld_860).schemesCurvesDef_28.schemesCurvesDef_78 i)
        ((closedSuppDef ι s hres hno prop_fld_860).schemesCurvesDef_28.center i)
        (closedSuppDef_2 ι s hres hno prop_fld_860 i).ker
    rw [SchemesCurvesNs430.schemes_curves_eq_lem_3706]
    exact schemes_curves_eq_of_closed_supp_lem ι s hres hno prop_fld_860 i hi

end SchemesCurvesNs936
