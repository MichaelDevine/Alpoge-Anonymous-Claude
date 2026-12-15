import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs48
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

section h_step_hyp_43144

variable {X : Scheme.{u}}

theorem SchemesCurvesNs174.schemes_curves_eq_lem_886 (s : SchemesCurvesNs174 X) (i : ℕ) :
    s.ideal_prime_eq_zero_lem (le_refl i) = 𝟙 (s.IsAbsEqPred4 i) := by
  rw [s.schemes_curves_eq_lem_2892]
  simp

def SchemesCurvesNs174.schemesCurvesDef_14 (s : SchemesCurvesNs174 X) {i j : ℕ} (h : i = j) : s.IsAbsEqPred4 i ≅ s.IsAbsEqPred4 j :=
  eqToIso (congrArg s.IsAbsEqPred4 h)

theorem SchemesCurvesNs174.schemes_curves_eq_lem_3910 (s : SchemesCurvesNs174 X) {i j : ℕ} (h : i = j) :
    (s.schemesCurvesDef_14 h).hom ≫ s.schemesCurvesDef_52 j = s.schemesCurvesDef_52 i := by
  subst h
  simp [SchemesCurvesNs174.schemesCurvesDef_14]

end h_step_hyp_43144

structure SchemeStruct16 {S T : Scheme.{u}} (φ : T ⟶ S) (s' : SchemesCurvesNs174 T)
    (s : SchemesCurvesNs174 S) where
  reindex : ℕ → ℕ
  iso : ∀ i : ℕ, i ≤ s'.length →
    (s'.IsAbsEqPred4 i ≅ (pullback φ (s.schemesCurvesDef_52 (reindex i)) : Scheme.{u}))
  schemes_curves_eq_lem_3592 : reindex s'.length = s.length
  prop_fld_686 : ∀ i : ℕ, i < s.length →
    ((∃ j : ℕ, ∃ _ : j < s'.length, reindex j = i) ↔
      ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))).support)
  iso_hom_fst : ∀ (i : ℕ) (h : i ≤ s'.length),
    (iso i h).hom ≫ pullback.fst φ (s.schemesCurvesDef_52 (reindex i)) = s'.schemesCurvesDef_52 i
  center_eq : ∀ (i : ℕ) (h : i < s'.length),
    s'.center i =
      (s.center (reindex i)).comap
        ((iso i h.le).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (reindex i)))

theorem schemes_curves_nonempty_of_scheme_lem_4 {S T : Scheme.{u}} (φ : T ⟶ S) (s' : SchemesCurvesNs174 T)
    (s : SchemesCurvesNs174 S) (h : SchemesCurvesNs566 φ s' s) : Nonempty (SchemeStruct16 φ s' s) := by
  unfold SchemesCurvesNs566 at h
  obtain ⟨r, e, hlt, hmono, hlen, h_step_hyp_38038, hfst, val_fld_2040, prop_fld_860⟩ := h
  have h_step_hyp_10570 : ∀ i : ℕ, i < s.length →
      ((∃ j : ℕ, ∃ _ : j < s'.length, r j = i) ↔
        ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))).support) := by
    intro i hi
    refine ⟨fun hj => (h_step_hyp_38038 i hi).2 ?_, fun hx => ?_⟩
    · obtain ⟨j, hj1, hj2⟩ := hj
      exact ⟨j, hj1, hj2⟩
    · obtain ⟨j, hj1, hj2⟩ := (h_step_hyp_38038 i hi).1 hx
      exact ⟨j, hj1, hj2⟩
  exact ⟨⟨r, e, hlen, h_step_hyp_10570, hfst, prop_fld_860⟩⟩

structure SchemesCurvesNs564 (k : Type u) [h_step_hyp_20080 : Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (s : SchemesCurvesNs174 X) where
  cover : Scheme.OpenCover.{u, u} X
  seq : ∀ i : cover.I₀, SchemesCurvesNs174 (cover.X i)
  isPullback : ∀ i : cover.I₀, SchemesCurvesNs566 (cover.f i) (seq i) s
  finiteType : ∀ i : cover.I₀, LocallyOfFiniteType (cover.f i ≫ f)
  prop_fld_546 : ∀ i : cover.I₀,
    @SchemesCurvesNs48 k h_step_hyp_20080 (cover.X i) (cover.f i ≫ f) (finiteType i) (seq i)

attribute [instance] SchemesCurvesNs564.finiteType

namespace SchemesCurvesNs564

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : SchemesCurvesNs174 X}

def schemesCurvesDef_8 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    SchemeStruct16 (d.cover.f i) (d.seq i) s :=
  (schemes_curves_nonempty_of_scheme_lem_4 (d.cover.f i) (d.seq i) s (d.isPullback i)).some

def tensor_liouville_eq_of_matrix_lem (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) : ℕ → ℕ := (d.schemesCurvesDef_8 i).reindex

def schemeDef_134 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) (j : ℕ) (hj : j ≤ (d.seq i).length) :
    ((d.seq i).IsAbsEqPred4 j ≅ (pullback (d.cover.f i) (s.schemesCurvesDef_52 (d.tensor_liouville_eq_of_matrix_lem i j)) : Scheme.{u})) :=
  (d.schemesCurvesDef_8 i).iso j hj

theorem schemes_curves_eq_lem_3592 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    d.tensor_liouville_eq_of_matrix_lem i (d.seq i).length = s.length :=
  (d.schemesCurvesDef_8 i).schemes_curves_eq_lem_3592

theorem schemes_curves_eq_lem_2052 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j ≤ (d.seq i).length) :
    (d.schemeDef_134 i j hj).hom ≫ pullback.fst (d.cover.f i) (s.schemesCurvesDef_52 (d.tensor_liouville_eq_of_matrix_lem i j))
      = (d.seq i).schemesCurvesDef_52 j :=
  (d.schemesCurvesDef_8 i).iso_hom_fst j hj

theorem schemes_curves_eq_lem_3182 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j < (d.seq i).length) :
    (d.seq i).center j =
      (s.center (d.tensor_liouville_eq_of_matrix_lem i j)).comap
        ((d.schemeDef_134 i j hj.le).hom ≫
          pullback.snd (d.cover.f i) (s.schemesCurvesDef_52 (d.tensor_liouville_eq_of_matrix_lem i j))) :=
  (d.schemesCurvesDef_8 i).center_eq j hj

theorem supp_iff_lem_38 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) (j : ℕ) (hj : j < s.length) :
    ((∃ l : ℕ, ∃ _ : l < (d.seq i).length, d.tensor_liouville_eq_of_matrix_lem i l = j) ↔
      ∃ x, x ∈ ((s.center j).comap (pullback.snd (d.cover.f i) (s.schemesCurvesDef_52 j))).support) :=
  (d.schemesCurvesDef_8 i).prop_fld_686 j hj

theorem scheme_eq_lem_314 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    (pullback (d.cover.f i) (s.schemesCurvesDef_52 (d.tensor_liouville_eq_of_matrix_lem i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) s.schemesCurvesDef_12 : Scheme.{u}) := by
  have h1 : (pullback (d.cover.f i) (s.schemesCurvesDef_52 (d.tensor_liouville_eq_of_matrix_lem i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) (s.schemesCurvesDef_52 s.length) : Scheme.{u}) :=
    congrArg (fun n : ℕ => (pullback (d.cover.f i) (s.schemesCurvesDef_52 n) : Scheme.{u}))
      (d.schemes_curves_eq_lem_3592 i)
  have h2 : (pullback (d.cover.f i) (s.schemesCurvesDef_52 s.length) : Scheme.{u})
      = (pullback (d.cover.f i) s.schemesCurvesDef_12 : Scheme.{u}) :=
    congrArg (fun g : s.top ⟶ X => (pullback (d.cover.f i) g : Scheme.{u}))
      s.scheme_le_lem_6.symm
  exact h1.trans h2

def schemeDef (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    ((d.seq i).top ≅ (pullback (d.cover.f i) s.schemesCurvesDef_12 : Scheme.{u})) :=
  (d.schemeDef_134 i (d.seq i).length le_rfl).trans (eqToIso (d.scheme_eq_lem_314 i))

private theorem schemes_curves_eq_of_scheme_lem_942 {X₀ X₁ Y₀ Y₁ : Scheme.{u}} (φ : X₁ ⟶ X₀)
    {g : Y₀ ⟶ X₀} {g' : Y₁ ⟶ X₀} (hY : Y₀ = Y₁) (hg : eqToHom hY ≫ g' = g)
    (e : (pullback φ g : Scheme.{u}) = (pullback φ g' : Scheme.{u})) :
    eqToHom e ≫ pullback.fst φ g' = pullback.fst φ g := by
  subst hY
  simp only [eqToHom_refl, Category.id_comp] at hg
  subst hg
  simp

private theorem schemes_curves_eq_of_scheme_lem_884 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (t : ↥A) :
    (a ≫ b).base t = b.base (a.base t) := by
  simp

theorem schemes_curves_eq_lem_996 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    (d.schemeDef i).hom ≫ pullback.fst (d.cover.f i) s.schemesCurvesDef_12 = (d.seq i).schemesCurvesDef_12 := by
  have hg : eqToHom (congrArg s.IsAbsEqPred4 (d.schemes_curves_eq_lem_3592 i)) ≫ s.schemesCurvesDef_12
      = s.schemesCurvesDef_52 (d.tensor_liouville_eq_of_matrix_lem i (d.seq i).length) := by
    rw [s.scheme_le_lem_6]
    exact s.schemes_curves_eq_lem_3910 (d.schemes_curves_eq_lem_3592 i)
  have key := schemes_curves_eq_of_scheme_lem_942 (d.cover.f i)
    (congrArg s.IsAbsEqPred4 (d.schemes_curves_eq_lem_3592 i)) hg (d.scheme_eq_lem_314 i)
  have e1 : (d.schemeDef i).hom
      = (d.schemeDef_134 i (d.seq i).length le_rfl).hom ≫ eqToHom (d.scheme_eq_lem_314 i) := rfl
  rw [e1, Category.assoc, key, d.schemes_curves_eq_lem_2052 i (d.seq i).length le_rfl,
    (d.seq i).scheme_le_lem_6]

def schemesCurvesDef_186 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) : (d.seq i).top ⟶ s.top :=
  (d.schemeDef i).hom ≫ pullback.snd (d.cover.f i) s.schemesCurvesDef_12

theorem schemes_curves_eq_lem_3698 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    d.schemesCurvesDef_186 i = (d.schemeDef i).hom ≫ pullback.snd (d.cover.f i) s.schemesCurvesDef_12 :=
  rfl

theorem schemes_curves_prop_lem_1440 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.schemesCurvesDef_186 i) := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  rw [d.schemes_curves_eq_lem_3698 i]
  infer_instance

instance h_step_hyp_14896 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.schemesCurvesDef_186 i) :=
  d.schemes_curves_prop_lem_1440 i

theorem schemes_curves_eq_lem_678 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀) :
    d.schemesCurvesDef_186 i ≫ s.schemesCurvesDef_12 = (d.seq i).schemesCurvesDef_12 ≫ d.cover.f i := by
  rw [d.schemes_curves_eq_lem_3698 i, Category.assoc, ← pullback.condition, ← Category.assoc,
    d.schemes_curves_eq_lem_996 i]

theorem schemes_curves_exists_lem_124 (d : SchemesCurvesNs564 k f s) (x : ↥(s.top)) :
    ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.schemesCurvesDef_186 i).base y = x := by
  obtain ⟨w, hw⟩ := d.cover.covers (s.schemesCurvesDef_12.base x)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
  refine ⟨d.cover.idx (s.schemesCurvesDef_12.base x), (d.schemeDef _).inv.base p, ?_⟩
  have h2 : (d.schemeDef (d.cover.idx (s.schemesCurvesDef_12.base x))).inv ≫
      d.schemesCurvesDef_186 (d.cover.idx (s.schemesCurvesDef_12.base x))
      = pullback.snd (d.cover.f (d.cover.idx (s.schemesCurvesDef_12.base x))) s.schemesCurvesDef_12 := by
    rw [d.schemes_curves_eq_lem_3698, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 := congrArg
    (fun m : (pullback (d.cover.f (d.cover.idx (s.schemesCurvesDef_12.base x))) s.schemesCurvesDef_12 : Scheme.{u}) ⟶ s.top
      => m.base p) h2
  simp only [schemes_curves_eq_of_scheme_lem_884] at h3
  exact h3.trans hp2

private theorem schemes_curves_exists_lem_74 (d : SchemesCurvesNs564 k f s) :
    ∀ x : ↥(s.top), ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.schemesCurvesDef_186 i) y = x :=
  fun x => d.schemes_curves_exists_lem_124 x

def schemeDef_90 (d : SchemesCurvesNs564 k f s) : Scheme.OpenCover.{u, u} s.top :=
  Scheme.Cover.mkOfCovers d.cover.I₀ (fun i => (d.seq i).top)
    (fun i => d.schemesCurvesDef_186 i) d.schemes_curves_exists_lem_74
    (fun i => d.schemes_curves_prop_lem_1440 i)

theorem schemes_curves_eq_lem_1162 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i) ⁻¹ᵁ f.smoothLocus = (d.cover.f i ≫ f).smoothLocus := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  exact Scheme.Hom.preimage_smoothLocus_eq _ _

theorem schemes_curves_eq_lem_2230 (d : SchemesCurvesNs564 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i).base ⁻¹' ((schemeDef_152 f : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((schemeDef_152 (d.cover.f i ≫ f) :
          TopologicalSpace.Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have h : ((d.cover.f i).base ⁻¹' (f.smoothLocus : Set ↥X))
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i)) :=
    congrArg (fun U : TopologicalSpace.Opens ↥(d.cover.X i) => (U : Set ↥(d.cover.X i)))
      (d.schemes_curves_eq_lem_1162 i)
  show (d.cover.f i).base ⁻¹' ((f.smoothLocus : Set ↥X))ᶜ
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i))ᶜ
  rw [Set.preimage_compl, h]

end SchemesCurvesNs564

end SchemesCurvesNs936

end
