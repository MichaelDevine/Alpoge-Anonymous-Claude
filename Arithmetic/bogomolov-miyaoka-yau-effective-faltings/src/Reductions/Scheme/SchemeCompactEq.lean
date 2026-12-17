import Mathlib
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AuxNs6572

noncomputable section

variable {k : Type u} [Field k] {X W : Scheme.{u}}

private theorem eq_of_scheme_lem_186 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    (schemeDef_148 (c ≫ f) K ≫ c) ≫ f = schemeDef_229 (c ≫ f) K ≫ schemeAlgHomDef_5 k K := by
  rw [Category.assoc]
  exact pullback.condition

def schemeDef_156 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    aux_sym_125 (c ≫ f) K ⟶ aux_sym_125 f K :=
  pullback.lift (schemeDef_148 (c ≫ f) K ≫ c) (schemeDef_229 (c ≫ f) K)
    (eq_of_scheme_lem_186 f c K)

@[simp]
theorem eq_of_scheme_lem_127 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    schemeDef_156 f c K ≫ schemeDef_148 f K = schemeDef_148 (c ≫ f) K ≫ c :=
  pullback.lift_fst _ _ _

@[simp]
theorem eq_of_scheme_lem_339 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    schemeDef_156 f c K ≫ schemeDef_229 f K = schemeDef_229 (c ≫ f) K :=
  pullback.lift_snd _ _ _

private theorem of_scheme_lem_211 {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {A B C' D : Scheme.{u}} {h : A ⟶ B} {v : A ⟶ C'} {v' : B ⟶ D}
    {b : C' ⟶ D} (sq : IsPullback h v v' b) (hb : P b) : P h :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hb

private theorem of_scheme_lem_291 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    IsPullback (schemeDef_156 f c K) (schemeDef_148 (c ≫ f) K) (schemeDef_148 f K) c := by
  have h1 : IsPullback (schemeDef_229 (c ≫ f) K) (schemeDef_148 (c ≫ f) K)
      (schemeAlgHomDef_5 k K) (c ≫ f) := (IsPullback.of_hasPullback (c ≫ f) (schemeAlgHomDef_5 k K)).flip
  have h2 : IsPullback (schemeDef_229 f K) (schemeDef_148 f K) (schemeAlgHomDef_5 k K) f :=
    (IsPullback.of_hasPullback f (schemeAlgHomDef_5 k K)).flip
  refine IsPullback.of_right ?_ (eq_of_scheme_lem_127 f c K) h2
  rw [eq_of_scheme_lem_339]
  exact h1

theorem of_scheme_lem_209 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (schemeDef_156 f c K) :=
  of_scheme_lem_211 (P := @Etale) (of_scheme_lem_291 f c K) ‹Etale c›

instance h_step_47060 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (schemeDef_156 f c K) :=
  of_scheme_lem_209 f c K

theorem surjective_of_scheme_lem_5 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (schemeDef_156 f c K) :=
  of_scheme_lem_211 (P := @Surjective) (of_scheme_lem_291 f c K) ‹Surjective c›

instance h_step_4379 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (schemeDef_156 f c K) :=
  surjective_of_scheme_lem_5 f c K

theorem of_scheme_lem_26 (p : W ⟶ Spec (CommRingCat.of k)) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (aux_sym_125 p K) := by
  have : IsAffineHom (schemeDef_148 p K) :=
    of_scheme_lem_211 (P := @IsAffineHom) (IsPullback.of_hasPullback p (schemeAlgHomDef_5 k K))
      inferInstance
  exact isAffine_of_isAffineHom (f := schemeDef_148 p K)

theorem of_scheme_lem_57 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (aux_sym_125 (c ≫ f) K) :=
  of_scheme_lem_26 (c ≫ f) K

private theorem of_scheme_lem_214 (Y : Scheme.{u})
    (h : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y)) : IsReduced Y := by
  have : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y) := h
  exact isReduced_of_isReduced_stalk Y

private theorem of_scheme_lem_189 {A B : Scheme.{u}} (w : A ⟶ B)
    [IsOpenImmersion w] [IsReduced B] (a : ↥A) : _root_.IsReduced (A.presheaf.stalk a) :=
  isReduced_of_injective (CategoryTheory.inv (w.stalkMap a)).hom
    (ConcreteCategory.bijective_of_isIso (CategoryTheory.inv (w.stalkMap a))).1

private theorem of_scheme_lem_511 {Y : Scheme.{u}} {ι : Type u} {Z : ι → Scheme.{u}}
    (j : ∀ i, Z i ⟶ Y) (hj : ∀ i, IsOpenImmersion (j i))
    (aux_sym_5944 : ∀ (i : ι) (z : ↥(Z i)), _root_.IsReduced ((Z i).presheaf.stalk z))
    (hcov : ∀ y : ↥Y, ∃ (i : ι) (z : ↥(Z i)), (j i).base z = y) : IsReduced Y := by
  refine of_scheme_lem_214 Y ?_
  intro y
  obtain ⟨i, z, rfl⟩ := hcov y
  have := hj i
  have := aux_sym_5944 i z
  exact isReduced_of_injective ((j i).stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso ((j i).stalkMap z)).1

private theorem eq_of_scheme_lem_157 {ι : Type u} (Z : ι → Scheme.{u}) (x : ↥(∐ Z)) :
    ∃ (i : ι) (y : ↥(Z i)), (Sigma.ι Z i).base y = x := by
  obtain ⟨y, hy⟩ := (sigmaOpenCover Z).covers x
  exact ⟨_, y, hy⟩

private theorem eq_of_scheme_lem_169 {A B C' : Scheme.{u}} (g1 : A ⟶ C') (g2 : B ⟶ C')
    (a : ↥A) (b : ↥B) (h : g1.base a = g2.base b) :
    ∃ z : ↥(pullback g1 g2), (pullback.snd g1 g2).base z = b := by
  obtain ⟨z, _, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := g1) (g := g2) a b h
  exact ⟨z, hz2⟩

theorem of_scheme_lem_73 (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] [IsReduced (aux_sym_125 f K)]
    {ι : Type u} (U : ι → X.Opens) :
    IsReduced (aux_sym_125 (schemeDef_161 X U ≫ f) K) := by
  have hsq : ∀ i : ι, IsPullback
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
          (schemeDef_148 (schemeDef_161 X U ≫ f) K) ≫
        schemeDef_156 f (schemeDef_161 X U) K)
      (pullback.fst (Sigma.ι (fun i => (U i).toScheme) i)
        (schemeDef_148 (schemeDef_161 X U ≫ f) K))
      (schemeDef_148 f K) ((U i).ι) := by
    intro i
    have h := IsPullback.paste_horiz
      (IsPullback.of_hasPullback (Sigma.ι (fun i => (U i).toScheme) i)
        (schemeDef_148 (schemeDef_161 X U ≫ f) K)).flip
      (of_scheme_lem_291 f (schemeDef_161 X U) K)
    rwa [eq_of_scheme_lem_139 X U i] at h
  refine of_scheme_lem_511
    (Z := fun i => pullback (Sigma.ι (fun i => (U i).toScheme) i)
      (schemeDef_148 (schemeDef_161 X U ≫ f) K))
    (fun i => pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
      (schemeDef_148 (schemeDef_161 X U ≫ f) K))
    (fun i => inferInstance) (fun i z => ?_) ?_
  · have : IsOpenImmersion (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (schemeDef_148 (schemeDef_161 X U ≫ f) K) ≫
        schemeDef_156 f (schemeDef_161 X U) K) :=
      of_scheme_lem_211 (P := @IsOpenImmersion) (hsq i) inferInstance
    exact of_scheme_lem_189
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (schemeDef_148 (schemeDef_161 X U ≫ f) K) ≫
        schemeDef_156 f (schemeDef_161 X U) K) z
  · intro p
    obtain ⟨i, y, hy⟩ := eq_of_scheme_lem_157 (fun i => (U i).toScheme)
      ((schemeDef_148 (schemeDef_161 X U ≫ f) K).base p)
    obtain ⟨z, hz⟩ := eq_of_scheme_lem_169 (Sigma.ι (fun i => (U i).toScheme) i)
      (schemeDef_148 (schemeDef_161 X U ≫ f) K) y p hy
    exact ⟨i, z, hz⟩

theorem scheme_eq_lem_40 (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    (K : Type u) [Field K] [Algebra k K] [IsReduced (aux_sym_125 f K)] :
    ∃ (W : Scheme.{u}) (c : W ⟶ X) (g : aux_sym_125 (c ≫ f) K ⟶ aux_sym_125 f K),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType (c ≫ f) ∧ QuasiCompact (c ≫ f) ∧
        Etale c ∧ Surjective c ∧
        IsAffine (aux_sym_125 (c ≫ f) K) ∧ IsReduced (aux_sym_125 (c ≫ f) K) ∧
        LocallyOfFiniteType (schemeDef_229 (c ≫ f) K) ∧
        QuasiCompact (schemeDef_229 (c ≫ f) K) ∧
        Etale g ∧ Surjective g ∧
        g ≫ schemeDef_229 f K = schemeDef_229 (c ≫ f) K ∧
        g ≫ schemeDef_148 f K = schemeDef_148 (c ≫ f) K ≫ c := by
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace (f := f)
  obtain ⟨ι, hι, U, h_step_32797, h_step_16406⟩ := i_sup_eq_of_scheme_compact_lem X
  have := hι
  have h_step_45073 : IsAffine (schemeDef_241 X U) := of_scheme_lem_150 X U h_step_32797
  have hsurj : Surjective (schemeDef_161 X U) := surjective_of_scheme_i_sup_lem_2 X U h_step_16406
  have hqc : QuasiCompact (schemeDef_161 X U ≫ f) := inferInstance
  have h_step_21723 : IsAffine (aux_sym_125 (schemeDef_161 X U ≫ f) K) :=
    of_scheme_lem_57 f (schemeDef_161 X U) K
  refine ⟨schemeDef_241 X U, schemeDef_161 X U, schemeDef_156 f (schemeDef_161 X U) K,
    h_step_45073, inferInstance, inferInstance, hqc, inferInstance, hsurj, h_step_21723,
    of_scheme_lem_73 f K U, ?_, ?_, inferInstance, inferInstance,
    eq_of_scheme_lem_339 f (schemeDef_161 X U) K,
    eq_of_scheme_lem_127 f (schemeDef_161 X U) K⟩
  · exact of_scheme_lem_211 (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback (schemeDef_161 X U ≫ f) (schemeAlgHomDef_5 k K)).flip inferInstance
  · exact of_scheme_lem_211 (P := @QuasiCompact)
      (IsPullback.of_hasPullback (schemeDef_161 X U ≫ f) (schemeAlgHomDef_5 k K)).flip inferInstance

end

end AuxNs6572
