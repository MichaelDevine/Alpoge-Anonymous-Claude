import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafFinset4
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList50
import Reductions.Scheme.SchemeSheafMvpoly
import Reductions.Scheme.SchemeMod7
import Reductions.Scheme.SchemeMod11
import Reductions.Scheme.SchemeSheaf4
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafContinuousEq
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_sheaf_lem_321 {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (I : X.IdealSheafData) (hI : Scheme.Hom.ker i = I) :
    ∃ e : Z ≅ I.subscheme, e.hom ≫ I.subschemeι = i := by
  subst hI
  exact ⟨asIso i.toImage, i.toImage_imageι⟩

theorem exists_of_scheme_comap_lem {Z X Z' X' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X') [IsClosedImmersion i'] (g : X' ⟶ X)
    (h : Scheme.Hom.ker i' = (Scheme.Hom.ker i).comap g) :
    ∃ c : Z' ⟶ Z, IsPullback c i' i g := by
  obtain ⟨e, he⟩ := eq_of_scheme_sheaf_lem_321 i (Scheme.Hom.ker i) rfl
  obtain ⟨e', aux_sym_7719⟩ := eq_of_scheme_sheaf_lem_321 i' ((Scheme.Hom.ker i).comap g) h
  have h1 : IsPullback e'.hom i' ((Scheme.Hom.ker i).comap g).subschemeι (𝟙 X') :=
    IsPullback.of_horiz_isIso ⟨by rw [aux_sym_7719, Category.comp_id]⟩
  have h2 := comap_of_scheme_sheaf_lem_65 (Scheme.Hom.ker i) g
  have h3 : IsPullback e.inv (Scheme.Hom.ker i).subschemeι i (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Iso.inv_comp_eq]; exact he.symm⟩
  refine ⟨(e'.hom ≫ schemeSheafComapDef_5 (Scheme.Hom.ker i) g) ≫ e.inv, ?_⟩
  have h4 := (h1.paste_horiz h2).paste_horiz h3
  rwa [Category.id_comp, Category.comp_id] at h4

abbrev auxDef_6010 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens) :
    (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin p))).Opens :=
  (Opens.map (schemeDef_57 k M p).base).obj U

theorem aux_subset_lem_50 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens) :
    Set.range ⇑(U.ι ≫ auxDef_13159 k M p) ⊆ Set.range ⇑(auxDef_6010 k M p U).ι := by
  have hcomp : (U.ι ≫ auxDef_13159 k M p) ≫ schemeDef_57 k M p = U.ι := by
    rw [Category.assoc, aux_eq_lem_10806, Category.comp_id]
  rw [Set.range_subset_iff]
  intro x
  have hx : (schemeDef_57 k M p) ((U.ι ≫ auxDef_13159 k M p) x) = U.ι x :=
    congrArg (fun f : (U : Scheme.{u}) ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)) => ⇑f x) hcomp
  have hmem : (U.ι ≫ auxDef_13159 k M p) x ∈ auxDef_6010 k M p U := by
    show (schemeDef_57 k M p) ((U.ι ≫ auxDef_13159 k M p) x) ∈ U
    rw [hx]
    exact x.2
  exact ⟨⟨(U.ι ≫ auxDef_13159 k M p) x, hmem⟩, rfl⟩

private theorem aux_eq_lem_7554 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens) :
    ∃ z, z ≫ (auxDef_6010 k M p U).ι = U.ι ≫ auxDef_13159 k M p ∧
      z ≫ (schemeDef_57 k M p ∣_ U) = 𝟙 _ := by
  have hfac : IsOpenImmersion.lift (auxDef_6010 k M p U).ι (U.ι ≫ auxDef_13159 k M p)
        (aux_subset_lem_50 k M p U) ≫ (schemeDef_57 k M p ⁻¹ᵁ U).ι =
      U.ι ≫ auxDef_13159 k M p :=
    IsOpenImmersion.lift_fac (auxDef_6010 k M p U).ι (U.ι ≫ auxDef_13159 k M p)
      (aux_subset_lem_50 k M p U)
  refine ⟨IsOpenImmersion.lift (auxDef_6010 k M p U).ι (U.ι ≫ auxDef_13159 k M p)
      (aux_subset_lem_50 k M p U), hfac, ?_⟩
  rw [← cancel_mono (U.ι), Category.assoc, Category.id_comp, morphismRestrict_ι,
    ← Category.assoc, hfac, Category.assoc, aux_eq_lem_10806, Category.comp_id]

def auxDef_4936 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens) :=
  (aux_eq_lem_7554 k M p U).choose

@[simp]
theorem aux_eq_lem_10178 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens) :
    auxDef_4936 k M p U ≫ (auxDef_6010 k M p U).ι = U.ι ≫ auxDef_13159 k M p :=
  (aux_eq_lem_7554 k M p U).choose_spec.1

@[simp]
theorem eq_of_scheme_lem_420 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin p)) ⟶ Z) :
    auxDef_4936 k M p U ≫ (auxDef_6010 k M p U).ι ≫ g = U.ι ≫ auxDef_13159 k M p ≫ g := by
  rw [← Category.assoc, aux_eq_lem_10178, Category.assoc]

@[simp]
theorem aux_eq_lem_7734 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens) :
    auxDef_4936 k M p U ≫ (schemeDef_57 k M p ∣_ U) = 𝟙 _ :=
  (aux_eq_lem_7554 k M p U).choose_spec.2

@[simp]
theorem eq_of_scheme_lem_245 (k : Type u) [Field k] (M p : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens) {Z : Scheme.{u}}
    (g : (U : Scheme.{u}) ⟶ Z) :
    auxDef_4936 k M p U ≫ (schemeDef_57 k M p ∣_ U) ≫ g = g := by
  rw [← Category.assoc, aux_eq_lem_7734, Category.id_comp]

theorem aux_lem_9084 (k : Type u) [Field k] (M p c : ℕ)
    (U : (schemeDef_223 k (ULift.{u, 0} (Fin M))).Opens)
    (q : ↑U ⟶ schemeDef_223 k (ULift.{u, 0} (Fin c)))
    (hq : q ≫ schemeDef_189 k (ULift.{u, 0} (Fin c)) =
      U.ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M))) :
    IsPullback (auxDef_4936 k M p U) q (schemeDef_199 k M p c U q) (auxDef_13159 k c p) := by
  have hcomm : auxDef_4936 k M p U ≫ schemeDef_199 k M p c U q = q ≫ auxDef_13159 k c p := by
    refine (aux_lem_17983 k c p).hom_ext ?_ ?_
    · rw [Category.assoc, ← aux_lem_32578 k M p c U q hq]
      simp
    · rw [Category.assoc, aux_lem_17376, eq_of_scheme_lem_420,
        aux_lem_21179, Category.assoc, aux_lem_21179,
        ← Category.assoc, ← Category.assoc, hq]
  have hs : IsPullback (auxDef_4936 k M p U ≫ (schemeDef_57 k M p ∣_ U)) q q
      (auxDef_13159 k c p ≫ schemeDef_57 k c p) := by
    rw [aux_eq_lem_7734, aux_eq_lem_10806]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right hs hcomm (aux_lem_2470 k M p c U q hq).flip

private theorem eq_of_scheme_lem_422 {k : Type u} [Field k] {T Y : Scheme.{u}}
    {n : Type u} (a : T ⟶ Y) (g : Y ⟶ schemeDef_223 k n) (i : n) :
    schemeDef_93 (a ≫ g) i = a.appTop (schemeDef_93 g i) := rfl

theorem eq_of_scheme_lem_526 (k : Type u) [Field k] (M p : ℕ) {T : Scheme.{u}}
    (a : T ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin p)))
    (ha : ∀ j : Fin p, schemeDef_93 a ⟨Sum.inr j⟩ = 0) :
    a ≫ schemeDef_57 k M p ≫ auxDef_13159 k M p = a := by
  have aux_sym_3171 : (a ≫ schemeDef_57 k M p ≫ auxDef_13159 k M p) ≫
      schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin p)) =
      a ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin p)) := by
    simp only [Category.assoc, aux_lem_6014, aux_lem_33539]
  have h_step_40667 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin p),
      schemeDef_93 (a ≫ schemeDef_57 k M p ≫ auxDef_13159 k M p) i = schemeDef_93 a i := by
    rintro ⟨i | j⟩
    · rw [eq_of_scheme_lem_422, eq_of_scheme_lem_422,
        scheme_lem_91, scheme_lem_64, scheme_eq_lem_77]
    · rw [eq_of_scheme_lem_422, eq_of_scheme_lem_422,
        aux_eq_zero_lem_2026, ha j]
      simp
  exact AffineSpace.hom_ext aux_sym_3171 h_step_40667

def auxDef_5605 (c p : ℕ) : ULift.{u, 0} (Fin c ⊕ Fin p) ≃ ULift.{u, 0} (Fin (c + p)) :=
  Equiv.ulift.trans (finSumFinEquiv.trans Equiv.ulift.symm)

theorem aux_eq_lem_7154 (c p : ℕ) (i : Fin c) :
    auxDef_5605.{u} c p ⟨Sum.inl i⟩ = ⟨Fin.castAdd p i⟩ :=
  rfl

theorem aux_eq_lem_2882 (c p : ℕ) (j : Fin p) :
    auxDef_5605.{u} c p ⟨Sum.inr j⟩ = ⟨Fin.natAdd c j⟩ :=
  rfl

private theorem scheme_lem_54 (k : Type u) [Field k] {n m : Type u}
    (e : n ≃ m) (i : m) :
    schemeDef_93 (schemeDef_40 e (Spec (CommRingCat.of k))).hom i =
      AffineSpace.coord (Spec (CommRingCat.of k)) (e.symm i) := by
  simp [schemeDef_93]

theorem scheme_lem_94 (k : Type u) [Field k] (c p : ℕ) :
    schemeDef_71 k c ≫ auxDef_13159 k c p ≫
        (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom =
      schemeDef_71 k (c + p) := by
  refine eq_of_scheme_lem_51 k (c + p) _ ?_ ?_
  · simp
  · intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = auxDef_5605.{u} c p j :=
      ⟨(auxDef_5605.{u} c p).symm i, ((auxDef_5605.{u} c p).apply_symm_apply i).symm⟩
    have h1 : schemeDef_93 (auxDef_13159 k c p ≫
        (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom)
          (auxDef_5605.{u} c p j) = schemeDef_93 (auxDef_13159 k c p) j := by
      rw [eq_of_scheme_lem_422, scheme_lem_54,
        Equiv.symm_apply_apply, scheme_eq_lem_77]
    rw [eq_of_scheme_lem_422, h1]
    obtain ⟨a | b⟩ := j
    · rw [scheme_lem_91]
      exact scheme_eq_zero_lem_3 k c (ULift.up a)
    · rw [aux_eq_zero_lem_2026]
      simp

theorem scheme_finset_lem (k : Type u) [Field k] (c p : ℕ) :
    Scheme.Hom.ker (schemeDef_71 k c ≫ auxDef_13159 k c p) =
      (schemeSheafIdealDef k (c + p) Finset.univ).comap
        (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom := by
  have hsq : IsPullback (𝟙 (Spec (CommRingCat.of k)))
      (schemeDef_71 k c ≫ auxDef_13159 k c p) (schemeDef_71 k (c + p))
      (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso
      ⟨by
        rw [Category.id_comp, Category.assoc,
          scheme_lem_94 k c p]⟩
  have h1 := comap_eq_of_scheme_lem_39 hsq
  rw [scheme_finset_eq_lem_2] at h1
  exact h1

namespace AuxNs2902

private theorem scheme_comap_eq_lem_2 {Z X X' W : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (g : X' ⟶ X) (j : W ⟶ X') (a : W ⟶ Z)
    (H : IsPullback a j i g) :
    Scheme.Hom.ker j = (Scheme.Hom.ker i).comap g := by
  rw [← H.flip.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

theorem of_scheme_lem_33 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M))) ρ c) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin p)))
      (ρ ≫ auxDef_13159 k M p) (c + p) := by
  intro x
  obtain ⟨U, hxU, q, h_step_36789, h_step_43508, aux_sym_5181⟩ := h x
  have : AlgebraicGeometry.Smooth q := h_step_36789
  have h_step_42838 : (Scheme.Hom.ker ρ).comap U.ι = (schemeSheafIdealDef k c Finset.univ).comap q := aux_sym_5181
  have hs : IsPullback (auxDef_4936 k M p U ≫ (schemeDef_57 k M p ∣_ U)) U.ι U.ι
      (auxDef_13159 k M p ≫ schemeDef_57 k M p) := by
    rw [aux_eq_lem_7734, aux_eq_lem_10806]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
  have hA : IsPullback (auxDef_4936 k M p U) U.ι (auxDef_6010 k M p U).ι (auxDef_13159 k M p) :=
    IsPullback.of_right hs (aux_eq_lem_10178 k M p U)
      (isPullback_morphismRestrict (schemeDef_57 k M p) U)
  obtain ⟨a₀, hB⟩ := exists_of_scheme_comap_lem ρ
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι U.ι (Scheme.IdealSheafData.ker_subschemeι ..)
  have aux_sym_6200 := hB.flip.paste_horiz hA
  have aux_sym_4104 : Scheme.Hom.ker ((Scheme.Hom.ker ρ).comap U.ι).subschemeι =
      (Scheme.Hom.ker (schemeDef_71 k c)).comap q := by
    rw [Scheme.IdealSheafData.ker_subschemeι, scheme_finset_eq_lem_2]
    exact h_step_42838
  obtain ⟨c₁, hC⟩ := exists_of_scheme_comap_lem (schemeDef_71 k c)
    ((Scheme.Hom.ker ρ).comap U.ι).subschemeι q aux_sym_4104
  have aux_sym_4620 := hC.flip.paste_horiz (aux_lem_9084 k M p c U q h_step_43508)
  have h_step_21363 : IsPullback (𝟙 (auxDef_6010 k M p U).toScheme) (schemeDef_199 k M p c U q)
      (schemeDef_199 k M p c U q ≫
        (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom)
      (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp]⟩
  have h_step_16227 : (schemeDef_71 k c ≫ auxDef_13159 k c p) ≫
      (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom =
      schemeDef_71 k (c + p) := by
    rw [Category.assoc, scheme_lem_94]
  have h_step_44292 := aux_sym_4620.paste_horiz h_step_21363
  rw [Category.comp_id, h_step_16227] at h_step_44292
  refine ⟨auxDef_6010 k M p U, ?_, schemeDef_199 k M p c U q ≫
      (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom, ?_, ?_, ?_⟩
  · show (schemeDef_57 k M p) ((ρ ≫ auxDef_13159 k M p) x) ∈ U
    have hx1 : (schemeDef_57 k M p) ((ρ ≫ auxDef_13159 k M p) x) = ρ x :=
      congrArg (fun f : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M)) => ⇑f x)
        (show (ρ ≫ auxDef_13159 k M p) ≫ schemeDef_57 k M p = ρ by
          rw [Category.assoc, aux_eq_lem_10806, Category.comp_id])
    rw [hx1]
    exact hxU
  · have : AlgebraicGeometry.Smooth (schemeDef_199 k M p c U q) :=
      aux_lem_28547 aux_sym_4595 k M p c U q h_step_43508
    infer_instance
  · rw [Category.assoc, scheme_lem_88, aux_lem_28284]
  · show (Scheme.Hom.ker (ρ ≫ auxDef_13159 k M p)).comap (auxDef_6010 k M p U).ι =
      (schemeSheafIdealDef k (c + p) Finset.univ).comap (schemeDef_199 k M p c U q ≫
        (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom)
    rw [← scheme_comap_eq_lem_2 (ρ ≫ auxDef_13159 k M p)
        (auxDef_6010 k M p U).ι _ _ aux_sym_6200.flip,
      scheme_comap_eq_lem_2 (schemeDef_71 k (c + p))
        (schemeDef_199 k M p c U q ≫
          (schemeDef_40 (auxDef_5605.{u} c p) (Spec (CommRingCat.of k))).hom) _ _ h_step_44292.flip,
      scheme_finset_eq_lem_2]

theorem scheme_lem_111 (aux_sym_4595 : auxDef_9415.{u}) (k : Type u) [Field k] {M c : ℕ} {A : Scheme.{u}}
    (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] (p : ℕ)
    (h : AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin M))) ρ c) :
    AuxNs2902 (schemeDef_189 k (ULift.{u, 0} (Fin (M + p))))
      (ρ ≫ auxDef_13159 k M p ≫
        (schemeDef_40 (auxDef_5605.{u} M p) (Spec (CommRingCat.of k))).hom) (c + p) := by
  have h1 := of_scheme_lem_33 aux_sym_4595 k ρ p h
  have h2 := h1.of_scheme_lem_368
    (schemeDef_40 (auxDef_5605.{u} M p) (Spec (CommRingCat.of k)))
    (schemeDef_189 k (ULift.{u, 0} (Fin (M + p))))
    (scheme_lem_88 k (auxDef_5605.{u} M p))
  rwa [Category.assoc] at h2

end AuxNs2902

end AuxNs6572

end
