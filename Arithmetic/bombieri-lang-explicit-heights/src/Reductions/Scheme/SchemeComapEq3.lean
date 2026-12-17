import Mathlib
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeMod15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

section h_step_38098

variable {X : Scheme.{u}}

theorem AuxStruct71.aux_eq_lem_3760 (s : AuxStruct71 X) (i : ℕ) :
    s.aux_decl_44 (le_refl i) = 𝟙 (s.auxDef_136 i) := by
  rw [s.aux_eq_lem_11837]
  simp

def AuxStruct71.auxDef_112 (s : AuxStruct71 X) {i j : ℕ} (h : i = j) : s.auxDef_136 i ≅ s.auxDef_136 j :=
  eqToIso (congrArg s.auxDef_136 h)

theorem AuxStruct71.aux_eq_lem_15938 (s : AuxStruct71 X) {i j : ℕ} (h : i = j) :
    (s.auxDef_112 h).hom ≫ s.aux_sym_535 j = s.aux_sym_535 i := by
  subst h
  simp [AuxStruct71.auxDef_112]

end h_step_38098

structure SchemeComapStruct2 {S T : Scheme.{u}} (φ : T ⟶ S) (s' : AuxStruct71 T)
    (s : AuxStruct71 S) where
  reindex : ℕ → ℕ
  iso : ∀ i : ℕ, i ≤ s'.length →
    (s'.auxDef_136 i ≅ (pullback φ (s.aux_sym_535 (reindex i)) : Scheme.{u}))
  aux_sym_9737 : reindex s'.length = s.length
  fld_921 : ∀ i : ℕ, i < s.length →
    ((∃ j : ℕ, ∃ _ : j < s'.length, reindex j = i) ↔
      ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))).support)
  iso_hom_fst : ∀ (i : ℕ) (h : i ≤ s'.length),
    (iso i h).hom ≫ pullback.fst φ (s.aux_sym_535 (reindex i)) = s'.aux_sym_535 i
  center_eq : ∀ (i : ℕ) (h : i < s'.length),
    s'.center i =
      (s.center (reindex i)).comap
        ((iso i h.le).hom ≫ pullback.snd φ (s.aux_sym_535 (reindex i)))

theorem nonempty_of_scheme_lem_3 {S T : Scheme.{u}} (φ : T ⟶ S) (s' : AuxStruct71 T)
    (s : AuxStruct71 S) (h : AuxNs3978 φ s' s) : Nonempty (SchemeComapStruct2 φ s' s) := by
  unfold AuxNs3978 at h
  obtain ⟨r, e, hlt, hmono, hlen, h_step_33586, hfst, aux_sym_3522, aux_sym_4296⟩ := h
  have h_step_9287 : ∀ i : ℕ, i < s.length →
      ((∃ j : ℕ, ∃ _ : j < s'.length, r j = i) ↔
        ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))).support) := by
    intro i hi
    refine ⟨fun hj => (h_step_33586 i hi).2 ?_, fun hx => ?_⟩
    · obtain ⟨j, hj1, hj2⟩ := hj
      exact ⟨j, hj1, hj2⟩
    · obtain ⟨j, hj1, hj2⟩ := (h_step_33586 i hi).1 hx
      exact ⟨j, hj1, hj2⟩
  exact ⟨⟨r, e, hlen, h_step_9287, hfst, aux_sym_4296⟩⟩

structure AuxNs3964 (k : Type u) [h_step_17766 : Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (s : AuxStruct71 X) where
  cover : Scheme.OpenCover.{u, u} X
  seq : ∀ i : cover.I₀, AuxStruct71 (cover.X i)
  isPullback : ∀ i : cover.I₀, AuxNs3978 (cover.f i) (seq i) s
  finiteType : ∀ i : cover.I₀, LocallyOfFiniteType (cover.f i ≫ f)
  fld_765 : ∀ i : cover.I₀,
    @AuxNs491 k h_step_17766 (cover.X i) (cover.f i ≫ f) (finiteType i) (seq i)

attribute [instance] AuxNs3964.finiteType

namespace AuxNs3964

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of k)}
  [LocallyOfFiniteType f] {s : AuxStruct71 X}

def auxDef_47 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    SchemeComapStruct2 (d.cover.f i) (d.seq i) s :=
  (nonempty_of_scheme_lem_3 (d.cover.f i) (d.seq i) s (d.isPullback i)).some

def aux_sym_89 (d : AuxNs3964 k f s) (i : d.cover.I₀) : ℕ → ℕ := (d.auxDef_47 i).reindex

def schemeDef_151 (d : AuxNs3964 k f s) (i : d.cover.I₀) (j : ℕ) (hj : j ≤ (d.seq i).length) :
    ((d.seq i).auxDef_136 j ≅ (pullback (d.cover.f i) (s.aux_sym_535 (d.aux_sym_89 i j)) : Scheme.{u})) :=
  (d.auxDef_47 i).iso j hj

theorem aux_sym_9737 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    d.aux_sym_89 i (d.seq i).length = s.length :=
  (d.auxDef_47 i).aux_sym_9737

theorem aux_eq_lem_8292 (d : AuxNs3964 k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j ≤ (d.seq i).length) :
    (d.schemeDef_151 i j hj).hom ≫ pullback.fst (d.cover.f i) (s.aux_sym_535 (d.aux_sym_89 i j))
      = (d.seq i).aux_sym_535 j :=
  (d.auxDef_47 i).iso_hom_fst j hj

theorem comap_lem_46 (d : AuxNs3964 k f s) (i : d.cover.I₀) (j : ℕ)
    (hj : j < (d.seq i).length) :
    (d.seq i).center j =
      (s.center (d.aux_sym_89 i j)).comap
        ((d.schemeDef_151 i j hj.le).hom ≫
          pullback.snd (d.cover.f i) (s.aux_sym_535 (d.aux_sym_89 i j))) :=
  (d.auxDef_47 i).center_eq j hj

theorem comap_iff_lem_2 (d : AuxNs3964 k f s) (i : d.cover.I₀) (j : ℕ) (hj : j < s.length) :
    ((∃ l : ℕ, ∃ _ : l < (d.seq i).length, d.aux_sym_89 i l = j) ↔
      ∃ x, x ∈ ((s.center j).comap (pullback.snd (d.cover.f i) (s.aux_sym_535 j))).support) :=
  (d.auxDef_47 i).fld_921 j hj

theorem scheme_eq_lem_81 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    (pullback (d.cover.f i) (s.aux_sym_535 (d.aux_sym_89 i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) s.auxDef_109 : Scheme.{u}) := by
  have h1 : (pullback (d.cover.f i) (s.aux_sym_535 (d.aux_sym_89 i (d.seq i).length)) : Scheme.{u})
      = (pullback (d.cover.f i) (s.aux_sym_535 s.length) : Scheme.{u}) :=
    congrArg (fun n : ℕ => (pullback (d.cover.f i) (s.aux_sym_535 n) : Scheme.{u}))
      (d.aux_sym_9737 i)
  have h2 : (pullback (d.cover.f i) (s.aux_sym_535 s.length) : Scheme.{u})
      = (pullback (d.cover.f i) s.auxDef_109 : Scheme.{u}) :=
    congrArg (fun g : s.top ⟶ X => (pullback (d.cover.f i) g : Scheme.{u}))
      s.aux_eq_lem_7528.symm
  exact h1.trans h2

def schemeDef_4 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    ((d.seq i).top ≅ (pullback (d.cover.f i) s.auxDef_109 : Scheme.{u})) :=
  (d.schemeDef_151 i (d.seq i).length le_rfl).trans (eqToIso (d.scheme_eq_lem_81 i))

private theorem eq_of_scheme_lem_423 {X₀ X₁ Y₀ Y₁ : Scheme.{u}} (φ : X₁ ⟶ X₀)
    {g : Y₀ ⟶ X₀} {g' : Y₁ ⟶ X₀} (hY : Y₀ = Y₁) (hg : eqToHom hY ≫ g' = g)
    (e : (pullback φ g : Scheme.{u}) = (pullback φ g' : Scheme.{u})) :
    eqToHom e ≫ pullback.fst φ g' = pullback.fst φ g := by
  subst hY
  simp only [eqToHom_refl, Category.id_comp] at hg
  subst hg
  simp

private theorem eq_of_scheme_lem_399 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (t : ↥A) :
    (a ≫ b).base t = b.base (a.base t) := by
  simp

theorem aux_eq_lem_4189 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    (d.schemeDef_4 i).hom ≫ pullback.fst (d.cover.f i) s.auxDef_109 = (d.seq i).auxDef_109 := by
  have hg : eqToHom (congrArg s.auxDef_136 (d.aux_sym_9737 i)) ≫ s.auxDef_109
      = s.aux_sym_535 (d.aux_sym_89 i (d.seq i).length) := by
    rw [s.aux_eq_lem_7528]
    exact s.aux_eq_lem_15938 (d.aux_sym_9737 i)
  have key := eq_of_scheme_lem_423 (d.cover.f i)
    (congrArg s.auxDef_136 (d.aux_sym_9737 i)) hg (d.scheme_eq_lem_81 i)
  have e1 : (d.schemeDef_4 i).hom
      = (d.schemeDef_151 i (d.seq i).length le_rfl).hom ≫ eqToHom (d.scheme_eq_lem_81 i) := rfl
  rw [e1, Category.assoc, key, d.aux_eq_lem_8292 i (d.seq i).length le_rfl,
    (d.seq i).aux_eq_lem_7528]

def auxDef_2766 (d : AuxNs3964 k f s) (i : d.cover.I₀) : (d.seq i).top ⟶ s.top :=
  (d.schemeDef_4 i).hom ≫ pullback.snd (d.cover.f i) s.auxDef_109

theorem aux_eq_lem_15038 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    d.auxDef_2766 i = (d.schemeDef_4 i).hom ≫ pullback.snd (d.cover.f i) s.auxDef_109 :=
  rfl

theorem scheme_lem_96 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.auxDef_2766 i) := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  rw [d.aux_eq_lem_15038 i]
  infer_instance

instance h_step_13143 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    IsOpenImmersion (d.auxDef_2766 i) :=
  d.scheme_lem_96 i

theorem aux_eq_lem_3019 (d : AuxNs3964 k f s) (i : d.cover.I₀) :
    d.auxDef_2766 i ≫ s.auxDef_109 = (d.seq i).auxDef_109 ≫ d.cover.f i := by
  rw [d.aux_eq_lem_15038 i, Category.assoc, ← pullback.condition, ← Category.assoc,
    d.aux_eq_lem_4189 i]

theorem aux_eq_lem_6346 (d : AuxNs3964 k f s) (x : ↥(s.top)) :
    ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.auxDef_2766 i).base y = x := by
  obtain ⟨w, hw⟩ := d.cover.covers (s.auxDef_109.base x)
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback w x hw
  refine ⟨d.cover.idx (s.auxDef_109.base x), (d.schemeDef_4 _).inv.base p, ?_⟩
  have h2 : (d.schemeDef_4 (d.cover.idx (s.auxDef_109.base x))).inv ≫
      d.auxDef_2766 (d.cover.idx (s.auxDef_109.base x))
      = pullback.snd (d.cover.f (d.cover.idx (s.auxDef_109.base x))) s.auxDef_109 := by
    rw [d.aux_eq_lem_15038, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 := congrArg
    (fun m : (pullback (d.cover.f (d.cover.idx (s.auxDef_109.base x))) s.auxDef_109 : Scheme.{u}) ⟶ s.top
      => m.base p) h2
  simp only [eq_of_scheme_lem_399] at h3
  exact h3.trans hp2

private theorem aux_eq_lem_4095 (d : AuxNs3964 k f s) :
    ∀ x : ↥(s.top), ∃ (i : d.cover.I₀) (y : ↥((d.seq i).top)), (d.auxDef_2766 i) y = x :=
  fun x => d.aux_eq_lem_6346 x

def schemeDef_103 (d : AuxNs3964 k f s) : Scheme.OpenCover.{u, u} s.top :=
  Scheme.Cover.mkOfCovers d.cover.I₀ (fun i => (d.seq i).top)
    (fun i => d.auxDef_2766 i) d.aux_eq_lem_4095
    (fun i => d.scheme_lem_96 i)

theorem aux_eq_lem_4834 (d : AuxNs3964 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i) ⁻¹ᵁ f.smoothLocus = (d.cover.f i ≫ f).smoothLocus := by
  have : IsOpenImmersion (d.cover.f i) := d.cover.map_prop i
  exact Scheme.Hom.preimage_smoothLocus_eq _ _

theorem aux_eq_lem_8919 (d : AuxNs3964 k f s) (i : d.cover.I₀)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (d.cover.f i ≫ f)] :
    (d.cover.f i).base ⁻¹' ((aux_sym_6247 f : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((aux_sym_6247 (d.cover.f i ≫ f) :
          TopologicalSpace.Closeds ↥(d.cover.X i)) : Set ↥(d.cover.X i)) := by
  have h : ((d.cover.f i).base ⁻¹' (f.smoothLocus : Set ↥X))
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i)) :=
    congrArg (fun U : TopologicalSpace.Opens ↥(d.cover.X i) => (U : Set ↥(d.cover.X i)))
      (d.aux_eq_lem_4834 i)
  show (d.cover.f i).base ⁻¹' ((f.smoothLocus : Set ↥X))ᶜ
      = ((d.cover.f i ≫ f).smoothLocus : Set ↥(d.cover.X i))ᶜ
  rw [Set.preimage_compl, h]

end AuxNs3964

end AuxNs6572

end
