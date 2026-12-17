import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs2135

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : AuxNs4495 p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem aux_eq_lem_15856 {R₁ R₂ R₃ : CommRingCat.{u}} (a : R₁ ⟶ R₂)
    (b : R₂ ⟶ R₃) (x : R₁) : (a ≫ b).hom x = b.hom (a.hom x) := rfl

private theorem eq_of_scheme_lem_387 {A B C : Scheme.{u}} (φ : A ⟶ B) (ψ : B ⟶ C)
    (t : Γ(C, ⊤)) :
    ((φ ≫ ψ).appTop).hom t = (φ.appTop).hom ((ψ.appTop).hom t) := rfl

private theorem aux_eq_lem_3371 {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B : (TopologicalSpace.Opens T)ᵒᵖ} (α β : A ⟶ B) : F.map α = F.map β := by
  rw [Quiver.Hom.unop_inj (Subsingleton.elim α.unop β.unop)]

private theorem aux_eq_lem_8603 {T : Type u} [TopologicalSpace T]
    (F : (TopologicalSpace.Opens T)ᵒᵖ ⥤ CommRingCat.{u})
    {A B C : (TopologicalSpace.Opens T)ᵒᵖ} (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C) :
    F.map a ≫ F.map b = F.map c := by
  rw [← F.map_comp]
  exact aux_eq_lem_3371 F _ c

private theorem le_of_scheme_lem_87 {Y : Scheme.{u}} (W : Y.Opens) :
    (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by
  intro x _
  exact x.2

private theorem le_of_scheme_lem_15 {Y Y₁ : Scheme.{u}} (g : Y₁ ⟶ Y) :
    (⊤ : Y₁.Opens) ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := by
  simp

private theorem eq_of_scheme_lem_308 {Y : Scheme.{u}} (W : Y.Opens) :
    W.topIso.inv = W.ι.appLE W ⊤ (le_of_scheme_lem_87 W) := by
  simp [Scheme.Hom.appLE]
  exact (aux_eq_lem_8603 Y.presheaf _ _ _).symm

private theorem eq_of_scheme_lem_193 {Y Y₁ : Scheme.{u}} (g₁ g₂ : Y₁ ⟶ Y) (h : g₁ = g₂)
    (W : Y.Opens) (V : Y₁.Opens) (e₁ : V ≤ g₁ ⁻¹ᵁ W) (e₂ : V ≤ g₂ ⁻¹ᵁ W) :
    g₁.appLE W V e₁ = g₂.appLE W V e₂ := by
  subst h
  rfl

private theorem eq_of_scheme_lem_132 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    f.appLE W V hV ≫ V.topIso.inv = W.topIso.inv ≫ (f.resLE W V hV).appTop := by
  have happ : (f.resLE W V hV).appTop
      = (f.resLE W V hV).appLE ⊤ ⊤ (le_of_scheme_lem_15 (f.resLE W V hV)) :=
    (Scheme.Hom.appLE_eq_app (f.resLE W V hV)).symm
  rw [eq_of_scheme_lem_308, eq_of_scheme_lem_308, happ,
    Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  exact eq_of_scheme_lem_193 (V.ι ≫ f) (f.resLE W V hV ≫ W.ι) (by simp) W ⊤ _ _

private theorem eq_of_scheme_lem_82 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    W.topIso.hom ≫ f.appLE W V hV = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
  have h := eq_of_scheme_lem_132 f W V hV
  calc W.topIso.hom ≫ f.appLE W V hV
      = W.topIso.hom ≫ (f.appLE W V hV ≫ V.topIso.inv) ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = W.topIso.hom ≫ (W.topIso.inv ≫ (f.resLE W V hV).appTop) ≫ V.topIso.hom := by rw [h]
    _ = (f.resLE W V hV).appTop ≫ V.topIso.hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem eq_of_scheme_lem_357 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y)
    (W : Y.Opens) (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (y : Γ(W.toScheme, ⊤)) :
    (f.appLE W V hV).hom (W.topIso.hom.hom y)
      = V.topIso.hom.hom ((f.resLE W V hV).appTop.hom y) := by
  have h2 : (W.topIso.hom ≫ f.appLE W V hV).hom y
      = ((f.resLE W V hV).appTop ≫ V.topIso.hom).hom y := by
    rw [eq_of_scheme_lem_82 f W V hV]
  rw [aux_eq_lem_15856, aux_eq_lem_15856] at h2
  exact h2

private theorem eq_of_scheme_lem_499 {Y Y₁ : Scheme.{u}} (f : Y₁ ⟶ Y) (W : Y.Opens)
    (V : Y₁.Opens) (hV : V ≤ f ⁻¹ᵁ W) (a : Γ(Y, W)) :
    V.topIso.inv.hom ((f.appLE W V hV).hom a)
      = ((f.resLE W V hV).appTop).hom (W.topIso.inv.hom a) := by
  have h := eq_of_scheme_lem_132 f W V hV
  have h2 := congrArg (fun φ : Γ(Y, W) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom φ a) h
  rw [aux_eq_lem_15856, aux_eq_lem_15856] at h2
  exact h2

theorem comap_of_sheaf_lem_11 (B : AuxNs2135 π c S s) (D : X.IdealSheafData) :
    schemeSheafComapDef_13 (D.comap π) B.domain =
      (schemeSheafComapDef_13 D U).comap (π.resLE U B.domain B.fld_2425) := by
  rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    AlgebraicGeometry.Scheme.Hom.resLE_comp_ι]

theorem eq_of_sheaf_lem_3 (B : AuxNs2135 π c S s)
    (Z : X.IdealSheafData) (hs : s ∈ S) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) :
    schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) B.domain = B.aux_sym_7565.finsetDef_119 {s} := by
  have h1 := comap_of_sheaf_lem_11 B Z
  rw [comap_eq_of_scheme_sheaf_lem_77, h1, aux_sym_5944]
  exact comap_eq_of_scheme_finset_lem c B.aux_sym_7565 (π.resLE U B.domain B.fld_2425) B.comm hs

theorem comap_of_sheaf_lem_13 (B : AuxNs2135 π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {j}) :
    schemeSheafComapDef_13 (D.comap π) B.domain =
      B.aux_sym_7565.finsetDef_119 {j} * B.aux_sym_7565.finsetDef_119 {s} := by
  rw [comap_of_sheaf_lem_11 B D, hD]
  exact comap_eq_of_scheme_finset_lem_6 c B.aux_sym_7565
    (π.resLE U B.domain B.fld_2425) B.comm j hj hjs

theorem comap_eq_of_sheaf_lem_23 (B : AuxNs2135 π c S s)
    (D : X.IdealSheafData) (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {s}) :
    schemeSheafComapDef_13 (D.comap π) B.domain = B.aux_sym_7565.finsetDef_119 {s} := by
  rw [comap_of_sheaf_lem_11 B D, hD]
  exact comap_eq_of_scheme_finset_lem_7 c B.aux_sym_7565
    (π.resLE U B.domain B.fld_2425) B.comm

theorem comap_eq_of_sheaf_lem_14 (B : AuxNs2135 π c S s)
    (D : X.IdealSheafData) (j : Fin m) (hj : j ∉ S)
    (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {j}) :
    schemeSheafComapDef_13 (D.comap π) B.domain = B.aux_sym_7565.finsetDef_119 {j} := by
  rw [comap_of_sheaf_lem_11 B D, hD]
  exact comap_eq_of_scheme_finset_lem_4 c B.aux_sym_7565
    (π.resLE U B.domain B.fld_2425) B.comm j hj

theorem comap_eq_of_sheaf_lem_22 (B : AuxNs2135 π c S s)
    (D : X.IdealSheafData) (hD : schemeSheafComapDef_13 D U = ⊤) :
    schemeSheafComapDef_13 (D.comap π) B.domain = ⊤ := by
  rw [comap_of_sheaf_lem_11 B D, hD, Scheme.IdealSheafData.comap_top]

theorem aux_lem_7075 (B : AuxNs2135 π c S s) (i : Fin m)
    (hi : i ∈ S) (his : i ≠ s) :
    (π.appLE U B.domain B.fld_2425).hom (c.aux_sym_271 i) =
      B.aux_sym_7565.aux_sym_271 i * B.aux_sym_7565.aux_sym_271 s := by
  have h0 : ((B.aux_sym_7565.map ≫ schemeFinsetDef_3 k m S s).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
      = ((π.resLE U B.domain B.fld_2425 ≫ c.map).appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) :=
    congrArg (fun φ : B.domain.toScheme ⟶ schemeDef_157 k m =>
      (φ.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) B.comm
  rw [eq_of_scheme_lem_387, eq_of_scheme_lem_387,
    scheme_of_finset_lem_6 k m S s i hi his, map_mul] at h0
  have h_step_2030 := h0.symm
  rw [AuxNs4495.aux_lem_19845 c i, AuxNs4495.aux_lem_19845 B.aux_sym_7565 i, AuxNs4495.aux_lem_19845 B.aux_sym_7565 s,
    eq_of_scheme_lem_357 π U B.domain B.fld_2425, h_step_2030, map_mul]

theorem aux_eq_lem_12226 (B : AuxNs2135 π c S s) :
    (π.appLE U B.domain B.fld_2425).hom (c.aux_sym_271 s) = B.aux_sym_7565.aux_sym_271 s := by
  have h1 : (schemeFinsetDef_3 k m S s).appTop ≫ B.aux_sym_7565.map.appTop
      = c.map.appTop ≫ (π.resLE U B.domain B.fld_2425).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ schemeDef_157 k m => (φ.appTop).hom z) B.comm
  have h2 : B.aux_sym_7565.map.appTop.hom
        ((schemeFinsetDef_3 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.fld_2425).appTop.hom
          (c.map.appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))) := by
    have h3 : ((schemeFinsetDef_3 k m S s).appTop ≫ B.aux_sym_7565.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m)))
        = (c.map.appTop ≫ (π.resLE U B.domain B.fld_2425).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s : ULift.{u} (Fin m))) := by
      rw [h1]
    exact h3
  rw [scheme_of_finset_lem_2] at h2
  rw [AuxNs4495.aux_lem_19845 c s, AuxNs4495.aux_lem_19845 B.aux_sym_7565 s, h2]
  exact eq_of_scheme_lem_357 π U B.domain B.fld_2425 _

theorem aux_eq_lem_10953 (B : AuxNs2135 π c S s) (i : Fin m) (hi : i ∉ S) :
    (π.appLE U B.domain B.fld_2425).hom (c.aux_sym_271 i) = B.aux_sym_7565.aux_sym_271 i := by
  have hcomm : (schemeFinsetDef_3 k m S s).appTop ≫ (B.aux_sym_7565.map).appTop
      = (c.map).appTop ≫ (π.resLE U B.domain B.fld_2425).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : B.domain.toScheme ⟶ schemeDef_157 k m => (φ.appTop).hom z) B.comm
  have hx : (B.aux_sym_7565.map).appTop.hom
        ((schemeFinsetDef_3 k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))))
      = (π.resLE U B.domain B.fld_2425).appTop.hom
        ((c.map).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))) := by
    have h2 : ((schemeFinsetDef_3 k m S s).appTop ≫ (B.aux_sym_7565.map).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m)))
        = ((c.map).appTop ≫ (π.resLE U B.domain B.fld_2425).appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i : ULift.{u} (Fin m))) := by
      rw [hcomm]
    rw [aux_eq_lem_15856, aux_eq_lem_15856] at h2
    exact h2
  rw [scheme_of_finset_lem_3 k m S s i hi] at hx
  simp only [AuxNs4495.aux_lem_19845]
  rw [hx]
  exact eq_of_scheme_lem_357 π U B.domain B.fld_2425 _

theorem aux_ne_lem_209 (B : AuxNs2135 π c S s) (i : Fin m) :
    (π.appLE U B.domain B.fld_2425).hom (c.aux_sym_271 i) =
      if i ∈ S ∧ i ≠ s then B.aux_sym_7565.aux_sym_271 i * B.aux_sym_7565.aux_sym_271 s else B.aux_sym_7565.aux_sym_271 i := by
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h]
    exact B.aux_lem_7075 i h.1 h.2
  · rw [if_neg h]
    by_cases hi : i ∈ S
    · have h_step_51780 : i = s := by
        by_contra aux_sym_8036
        exact h ⟨hi, aux_sym_8036⟩
      rw [h_step_51780]
      exact B.aux_eq_lem_12226
    · exact B.aux_eq_lem_10953 i hi

theorem mvpoly_ne_lem_3 (B : AuxNs2135 π c S s) (i : Fin m) :
    (π.appLE U B.domain B.fld_2425).hom
        (c.ringHomDef_81 (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)))) =
      if i ∈ S ∧ i ≠ s then B.aux_sym_7565.aux_sym_271 i * B.aux_sym_7565.aux_sym_271 s else B.aux_sym_7565.aux_sym_271 i := by
  rw [AuxNs4495.mvpoly_eq_lem_43]
  exact B.aux_ne_lem_209 i

def mvpolyRingHomEvalDef_3 (B : AuxNs2135 π c S s) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+* Γ(X₁, B.domain) :=
  MvPolynomial.eval₂Hom (π.appLE U B.domain B.fld_2425).hom
    (fun i : ULift.{u} (Fin m) => B.aux_sym_7565.aux_sym_271 i.down)

theorem mvpoly_eval_eq_lem_16 (B : AuxNs2135 π c S s) :
    B.mvpolyRingHomEvalDef_3 = MvPolynomial.eval₂Hom (π.appLE U B.domain B.fld_2425).hom
      (fun i : ULift.{u} (Fin m) => B.aux_sym_7565.aux_sym_271 i.down) := rfl

theorem mvpoly_eq_lem_225 (B : AuxNs2135 π c S s) (a : Γ(X, U)) :
    B.mvpolyRingHomEvalDef_3 (MvPolynomial.C a) = (π.appLE U B.domain B.fld_2425).hom a := by
  simp [mvpolyRingHomEvalDef_3]

theorem mvpoly_eq_lem_199 (B : AuxNs2135 π c S s) (i : Fin m) :
    B.mvpolyRingHomEvalDef_3 (MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) = B.aux_sym_7565.aux_sym_271 i := by
  simp [mvpolyRingHomEvalDef_3]

def mvpolyDef_335 (_B : AuxNs2135 π c S s) (i : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) :=
  (if i ∈ S ∧ i ≠ s then
      MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
        MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
    else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) - MvPolynomial.C (c.aux_sym_271 i)

theorem mvpoly_ne_lem (B : AuxNs2135 π c S s) (i : Fin m) :
    B.mvpolyDef_335 i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i : ULift.{u} (Fin m)) *
            MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
        else MvPolynomial.X (ULift.up i : ULift.{u} (Fin m))) -
        MvPolynomial.C (c.aux_sym_271 i) := rfl

theorem aux_eq_zero_lem_900 (B : AuxNs2135 π c S s) (i : Fin m) :
    B.mvpolyRingHomEvalDef_3 (B.mvpolyDef_335 i) = 0 := by
  rw [mvpoly_ne_lem]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, mvpoly_eq_lem_199, mvpoly_eq_lem_199, mvpoly_eq_lem_225, B.aux_ne_lem_209 i,
      if_pos h, sub_self]
  · rw [if_neg h, map_sub, mvpoly_eq_lem_199, mvpoly_eq_lem_225, B.aux_ne_lem_209 i, if_neg h, sub_self]

theorem eq_zero_of_mvpoly_ideal_lem_8 (B : AuxNs2135 π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
    (ha : a ∈ Ideal.span (Set.range B.mvpolyDef_335)) : B.mvpolyRingHomEvalDef_3 a = 0 := by
  have h : Ideal.span (Set.range B.mvpolyDef_335) ≤ RingHom.ker B.mvpolyRingHomEvalDef_3 := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (B.aux_eq_zero_lem_900 i)
  exact RingHom.mem_ker.mp (h ha)

def mvpolyIdealRingHomDef_2 (B : AuxNs2135 π c S s) :
    (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyDef_335)) →+*
      Γ(X₁, B.domain) :=
  Ideal.Quotient.lift (Ideal.span (Set.range B.mvpolyDef_335)) B.mvpolyRingHomEvalDef_3
    B.eq_zero_of_mvpoly_ideal_lem_8

theorem ideal_eq_of_mvpoly_lem_9 (B : AuxNs2135 π c S s)
    (a : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    B.mvpolyIdealRingHomDef_2 (Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335)) a) = B.mvpolyRingHomEvalDef_3 a := rfl

private theorem aux_eq_lem_15194 {R T : CommRingCat.{u}} (e : R ≅ T) (x : R) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun φ : R ⟶ R => CommRingCat.Hom.hom φ x) e.hom_inv_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private theorem aux_eq_lem_4873 {R T : CommRingCat.{u}} (e : R ≅ T) (x : T) :
    e.hom.hom (e.inv.hom x) = x := by
  have h := congrArg (fun φ : T ⟶ T => CommRingCat.Hom.hom φ x) e.inv_hom_id
  simpa only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] using h

private def schemeMvpolyDef_4 (k : Type u) [Field k] (m : ℕ) :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) ≅ Γ(schemeDef_157 k m, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).symm ≪≫
    Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op

private theorem eq_of_mvpoly_lem_43 (k : Type u) [Field k] (m : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    (schemeMvpolyDef_4 k m).hom.hom x = schemeMvpolyRingHomDef_2 k m x := rfl

private theorem scheme_mvpoly_eq_lem_7 (k : Type u) [Field k] (m : ℕ)
    (i : ULift.{u} (Fin m)) :
    (schemeMvpolyDef_4 k m).hom.hom (MvPolynomial.X i)
      = AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  have h_step_36715 : ∀ x : Γ(schemeDef_157 k m, ⊤),
      ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv.appTop).hom x) = x := by
    intro x
    exact aux_eq_lem_4873
      (Scheme.Γ.mapIso (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).op) x
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of k) i
  have h2 : (schemeMvpolyDef_4 k m).hom.hom (MvPolynomial.X i)
      = ((AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv).hom
          (MvPolynomial.X i)) := rfl
  rw [h2, ← h, h_step_36715]

private theorem scheme_mvpoly_lem_20 (k : Type u) [Field k] (m : ℕ) :
    (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom ≫
        Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) =
      schemeDef_107 k m := by
  have h : (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).inv ≫
      schemeDef_107 k m =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
    simp
  rw [← h, Iso.hom_inv_id_assoc]

private theorem scheme_mvpoly_eq_lem_12 (k : Type u) [Field k] (m : ℕ) (a : k) :
    (schemeMvpolyDef_4 k m).hom.hom (MvPolynomial.C a)
      = ((schemeDef_107 k m).appTop).hom
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom a) := by
  have h0 : (Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k))).appTop ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (schemeDef_107 k m).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
    exact congrArg (fun φ : schemeDef_157 k m ⟶ Spec (CommRingCat.of k) =>
      (φ.appTop).hom z) (scheme_mvpoly_lem_20 k m)
  have key : (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (schemeDef_107 k m).appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, h0]
  have e1 : (schemeMvpolyDef_4 k m).hom.hom (MvPolynomial.C a)
      = ((CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv ≫
            (AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)).hom.appTop).hom a := rfl
  rw [e1, key]
  rfl

private theorem eq_of_scheme_lem_447 (k : Type u) [Field k] (m : ℕ) {T : CommRingCat.{u}}
    (u v : Γ(schemeDef_157 k m, ⊤) ⟶ T)
    (hτ : ∀ t : Γ(Spec (CommRingCat.of k), ⊤),
      u.hom (((schemeDef_107 k m).appTop).hom t)
        = v.hom (((schemeDef_107 k m).appTop).hom t))
    (hc : ∀ j : Fin m,
      u.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
        = v.hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) :
    u = v := by
  have key : ∀ w : MvPolynomial (ULift.{u} (Fin m)) k,
      u.hom ((schemeMvpolyDef_4 k m).hom.hom w) = v.hom ((schemeMvpolyDef_4 k m).hom.hom w) := by
    intro w
    refine MvPolynomial.induction_on
      (motive := fun z : MvPolynomial (ULift.{u} (Fin m)) k =>
        u.hom ((schemeMvpolyDef_4 k m).hom.hom z) = v.hom ((schemeMvpolyDef_4 k m).hom.hom z))
      w (fun a => ?_) (fun q r hq hr => ?_) (fun q i hq => ?_)
    · rw [scheme_mvpoly_eq_lem_12]
      exact hτ _
    · simp only [map_add]
      rw [hq, hr]
    · obtain ⟨j⟩ := i
      simp only [map_mul]
      rw [hq, scheme_mvpoly_eq_lem_7, hc j]
  refine CommRingCat.hom_ext (RingHom.ext fun z => ?_)
  have h := key ((schemeMvpolyDef_4 k m).inv.hom z)
  rwa [aux_eq_lem_4873] at h

private theorem eq_of_scheme_lem_53 (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    ((schemeFinsetDef_3 k m S s).appTop).hom (((schemeDef_107 k m).appTop).hom t)
      = ((schemeDef_107 k m).appTop).hom t := by
  have h : ((schemeFinsetDef_3 k m S s ≫ schemeDef_107 k m).appTop).hom t
      = ((schemeDef_107 k m).appTop).hom t :=
    congrArg (fun φ : schemeDef_157 k m ⟶ Spec (CommRingCat.of k) => (φ.appTop).hom t)
      (eq_of_finset_lem_298 k m S s)
  rw [eq_of_scheme_lem_387] at h
  exact h

private theorem aux_eq_lem_9581 (B : AuxNs2135 π c S s) (z : Γ(schemeDef_157 k m, ⊤)) :
    (B.aux_sym_7565.map.appTop).hom (((schemeFinsetDef_3 k m S s).appTop).hom z)
      = ((π.resLE U B.domain B.fld_2425).appTop).hom ((c.map.appTop).hom z) := by
  have h : ((B.aux_sym_7565.map ≫ schemeFinsetDef_3 k m S s).appTop).hom z
      = ((π.resLE U B.domain B.fld_2425 ≫ c.map).appTop).hom z :=
    congrArg (fun φ : B.domain.toScheme ⟶ schemeDef_157 k m => (φ.appTop).hom z) B.comm
  rw [eq_of_scheme_lem_387, eq_of_scheme_lem_387] at h
  exact h

private theorem scheme_eq_lem_27 {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    {W : Y.Opens} (d : AuxNs4495 q W m) (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    W.topIso.hom.hom ((d.map.appTop).hom (((schemeDef_107 k m).appTop).hom t))
      = schemeRingHomDef_31 k q W (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
  have ha : schemeMvpolyRingHomDef_2 k m
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((schemeDef_107 k m).appTop).hom t := by
    rw [← eq_of_mvpoly_lem_43 k m, scheme_mvpoly_eq_lem_12, aux_eq_lem_15194]
  rw [← ha]
  exact AuxNs4495.mvpoly_eq_lem_214 d _

private def mvpolyIdealRingHomDef_25 (B : AuxNs2135 π c S s) :
    Γ(X, U) →+*
      (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyDef_335)) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335))).comp MvPolynomial.C

private theorem mvpoly_ideal_eq_lem_20 (B : AuxNs2135 π c S s) (y : Γ(X, U)) :
    mvpolyIdealRingHomDef_25 B y = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335)) (MvPolynomial.C y) := rfl

private theorem aux_eq_lem_14522 (B : AuxNs2135 π c S s) (y : Γ(X, U)) :
    B.mvpolyIdealRingHomDef_2 (mvpolyIdealRingHomDef_25 B y) = (π.appLE U B.domain B.fld_2425).hom y := by
  rw [mvpoly_ideal_eq_lem_20, ideal_eq_of_mvpoly_lem_9, mvpoly_eq_lem_225]

private def mvpolyIdealEvalDef (B : AuxNs2135 π c S s) :
    Γ(schemeDef_157 k m, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyDef_335)) :=
  CommRingCat.ofHom
    ((MvPolynomial.eval₂Hom ((mvpolyIdealRingHomDef_25 B).comp (schemeRingHomDef_31 k p U))
        (fun i : ULift.{u} (Fin m) =>
          Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335)) (MvPolynomial.X i))).comp
      (schemeMvpolyDef_4 k m).inv.hom)

private def mvpolyIdealDef_15 (B : AuxNs2135 π c S s) :
    Γ(U.toScheme, ⊤) ⟶
      CommRingCat.of
        (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyDef_335)) :=
  CommRingCat.ofHom ((mvpolyIdealRingHomDef_25 B).comp (U.topIso.hom.hom))

private theorem mvpoly_ideal_eq_lem_10 (B : AuxNs2135 π c S s) (y : Γ(U.toScheme, ⊤)) :
    (mvpolyIdealDef_15 B).hom y
      = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335))
        (MvPolynomial.C (U.topIso.hom.hom y)) := rfl

private theorem scheme_mvpoly_eq_lem_9 (B : AuxNs2135 π c S s) (j : Fin m) :
    (mvpolyIdealEvalDef B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335))
        (MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) := by
  have h : (schemeMvpolyDef_4 k m).inv.hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) := by
    rw [← scheme_mvpoly_eq_lem_7 k m (ULift.up j : ULift.{u} (Fin m)), aux_eq_lem_15194]
  have h2 : (mvpolyIdealEvalDef B).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))
      = (MvPolynomial.eval₂Hom ((mvpolyIdealRingHomDef_25 B).comp (schemeRingHomDef_31 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335)) (MvPolynomial.X i)))
        ((schemeMvpolyDef_4 k m).inv.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m)))) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_X']

private theorem scheme_eq_lem_63 (B : AuxNs2135 π c S s)
    (t : Γ(Spec (CommRingCat.of k), ⊤)) :
    (mvpolyIdealEvalDef B).hom (((schemeDef_107 k m).appTop).hom t)
      = mvpolyIdealRingHomDef_25 B (schemeRingHomDef_31 k p U
          (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t)) := by
  have ha : (schemeMvpolyDef_4 k m).hom.hom
      (MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t))
      = ((schemeDef_107 k m).appTop).hom t := by
    rw [scheme_mvpoly_eq_lem_12, aux_eq_lem_15194]
  have h : (schemeMvpolyDef_4 k m).inv.hom (((schemeDef_107 k m).appTop).hom t)
      = MvPolynomial.C (((Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom t) := by
    rw [← ha, aux_eq_lem_15194]
  have h2 : (mvpolyIdealEvalDef B).hom (((schemeDef_107 k m).appTop).hom t)
      = (MvPolynomial.eval₂Hom ((mvpolyIdealRingHomDef_25 B).comp (schemeRingHomDef_31 k p U))
          (fun i : ULift.{u} (Fin m) =>
            Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335)) (MvPolynomial.X i)))
        ((schemeMvpolyDef_4 k m).inv.hom (((schemeDef_107 k m).appTop).hom t)) := rfl
  rw [h2, h, MvPolynomial.eval₂Hom_C]
  rfl

private theorem scheme_mvpoly_eq_lem_5 (B : AuxNs2135 π c S s) (j : Fin m) :
    (mvpolyIdealDef_15 B).hom
        ((c.map.appTop).hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335))
        (MvPolynomial.C (c.aux_sym_271 j)) := by
  rw [mvpoly_ideal_eq_lem_10, ← AuxNs4495.aux_lem_19845 c j]

private theorem mvpoly_ideal_ne_lem_2 (B : AuxNs2135 π c S s) (j : Fin m) :
    Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335))
        ((if j ∈ S ∧ j ≠ s then
            MvPolynomial.X (ULift.up j : ULift.{u} (Fin m)) *
              MvPolynomial.X (ULift.up s : ULift.{u} (Fin m))
          else MvPolynomial.X (ULift.up j : ULift.{u} (Fin m))) :
            MvPolynomial (ULift.{u} (Fin m)) Γ(X, U))
      = Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335))
        (MvPolynomial.C (c.aux_sym_271 j)) := by
  have h : Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335)) (B.mvpolyDef_335 j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [mvpoly_ne_lem, map_sub, sub_eq_zero] at h
  exact h

private theorem aux_eq_lem_5162 (B : AuxNs2135 π c S s) :
    (schemeFinsetDef_3 k m S s).appTop ≫ mvpolyIdealEvalDef B = c.map.appTop ≫ mvpolyIdealDef_15 B := by
  refine eq_of_scheme_lem_447 k m _ _ (fun t => ?_) (fun j => ?_)
  · rw [aux_eq_lem_15856, aux_eq_lem_15856, eq_of_scheme_lem_53,
      scheme_eq_lem_63, mvpoly_ideal_eq_lem_10, scheme_eq_lem_27 c t]
    rfl
  · rw [aux_eq_lem_15856, aux_eq_lem_15856, scheme_mvpoly_eq_lem_5]
    by_cases h_step_47315 : j ∈ S
    · by_cases hjs : j = s
      · subst hjs
        rw [scheme_of_finset_lem_2, scheme_mvpoly_eq_lem_9]
        have hrel := mvpoly_ideal_ne_lem_2 B j
        rw [if_neg (by simp)] at hrel
        exact hrel
      · rw [scheme_of_finset_lem_6 k m S s j h_step_47315 hjs, map_mul, scheme_mvpoly_eq_lem_9,
          scheme_mvpoly_eq_lem_9, ← map_mul]
        have hrel := mvpoly_ideal_ne_lem_2 B j
        rw [if_pos ⟨h_step_47315, hjs⟩] at hrel
        exact hrel
    · rw [scheme_of_finset_lem_3 k m S s j h_step_47315, scheme_mvpoly_eq_lem_9]
      have hrel := mvpoly_ideal_ne_lem_2 B j
      rw [if_neg (by tauto)] at hrel
      exact hrel

private theorem aux_bijective_lem_12 (B : AuxNs2135 π c S s)
    (hU : IsAffineOpen U)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    Function.Bijective B.mvpolyIdealRingHomDef_2 := by
  have h_step_32797 : IsAffine U.toScheme := hU
  have h_step_55807 : IsAffine (CategoryTheory.Limits.pullback (schemeFinsetDef_3 k m S s) c.map) :=
    inferInstance
  have h_step_34966 : IsAffine B.domain.toScheme := IsAffine.of_isIso hB.isoPullback.hom
  have HP : IsPushout (schemeFinsetDef_3 k m S s).appTop c.map.appTop B.aux_sym_7565.map.appTop
      (π.resLE U B.domain B.fld_2425).appTop :=
    AlgebraicGeometry.isPushout_appTop_of_isPullback hB
  obtain ⟨Δ, hinl, hinr⟩ :
      ∃ Δ : Γ(B.domain.toScheme, ⊤) ⟶
          CommRingCat.of
            (MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) ⧸ Ideal.span (Set.range B.mvpolyDef_335)),
        B.aux_sym_7565.map.appTop ≫ Δ = mvpolyIdealEvalDef B ∧
          (π.resLE U B.domain B.fld_2425).appTop ≫ Δ = mvpolyIdealDef_15 B :=
    ⟨HP.desc (mvpolyIdealEvalDef B) (mvpolyIdealDef_15 B) (aux_eq_lem_5162 B),
      HP.inl_desc _ _ _, HP.inr_desc _ _ _⟩
  have h_step_55366 : ∀ z, Δ.hom ((B.aux_sym_7565.map.appTop).hom z) = (mvpolyIdealEvalDef B).hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) hinl
    rw [aux_eq_lem_15856] at h
    exact h
  have h_step_43034 : ∀ y, Δ.hom (((π.resLE U B.domain B.fld_2425).appTop).hom y)
      = (mvpolyIdealDef_15 B).hom y := by
    intro y
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ y) hinr
    rw [aux_eq_lem_15856] at h
    exact h
  have h_step_29826 : Δ ≫ CommRingCat.ofHom B.mvpolyIdealRingHomDef_2 = B.domain.topIso.hom := by
    refine HP.hom_ext ?_ ?_
    · rw [← Category.assoc, hinl]
      refine eq_of_scheme_lem_447 k m _ _ (fun t => ?_) (fun j => ?_)
      · rw [aux_eq_lem_15856, aux_eq_lem_15856, scheme_eq_lem_63,
          ← scheme_eq_lem_27 c t, CommRingCat.hom_ofHom, aux_eq_lem_14522,
          eq_of_scheme_lem_357 π U B.domain B.fld_2425,
          ← aux_eq_lem_9581 B (((schemeDef_107 k m).appTop).hom t),
          eq_of_scheme_lem_53]
      · rw [aux_eq_lem_15856, aux_eq_lem_15856, scheme_mvpoly_eq_lem_9,
          CommRingCat.hom_ofHom, ideal_eq_of_mvpoly_lem_9, mvpoly_eq_lem_199, AuxNs4495.aux_lem_19845 B.aux_sym_7565 j]
    · rw [← Category.assoc, hinr]
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      rw [aux_eq_lem_15856, aux_eq_lem_15856, CommRingCat.hom_ofHom,
        mvpoly_ideal_eq_lem_10, ideal_eq_of_mvpoly_lem_9, mvpoly_eq_lem_225,
        eq_of_scheme_lem_357 π U B.domain B.fld_2425]
  have h_step_12870 : ∀ z, B.mvpolyIdealRingHomDef_2 (Δ.hom z) = B.domain.topIso.hom.hom z := by
    intro z
    have h := congrArg (fun φ => CommRingCat.Hom.hom φ z) h_step_29826
    rw [aux_eq_lem_15856] at h
    exact h
  have h_step_35653 : (Δ.hom).comp ((B.domain.topIso.inv.hom).comp B.mvpolyIdealRingHomDef_2)
      = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext ?_
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [ideal_eq_of_mvpoly_lem_9, mvpoly_eq_lem_225, eq_of_scheme_lem_499, h_step_43034, mvpoly_ideal_eq_lem_10,
        aux_eq_lem_4873]
    · obtain ⟨j⟩ := i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [ideal_eq_of_mvpoly_lem_9, mvpoly_eq_lem_199, AuxNs4495.aux_lem_19845 B.aux_sym_7565 j, aux_eq_lem_15194,
        h_step_55366, scheme_mvpoly_eq_lem_9]
  have h_step_31124 : ∀ q, Δ.hom (B.domain.topIso.inv.hom (B.mvpolyIdealRingHomDef_2 q)) = q := by
    intro q
    have h := RingHom.congr_fun h_step_35653 q
    simpa only [RingHom.comp_apply, RingHom.id_apply] using h
  refine ⟨fun x y hxy => ?_, fun y => ⟨Δ.hom (B.domain.topIso.inv.hom y), ?_⟩⟩
  · rw [← h_step_31124 x, ← h_step_31124 y, hxy]
  · rw [h_step_12870, aux_eq_lem_4873]

theorem aux_surjective_lem_53 (B : AuxNs2135 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    Function.Surjective B.mvpolyRingHomEvalDef_3 := by
  intro y
  obtain ⟨q, hq⟩ := (aux_bijective_lem_12 B hU hB).2 y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨a, hq⟩

theorem ideal_ring_hom_eq_lem_10 (B : AuxNs2135 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    RingHom.ker B.mvpolyRingHomEvalDef_3 = Ideal.span (Set.range B.mvpolyDef_335) := by
  refine le_antisymm ?_ ?_
  · intro a ha
    have h0 : B.mvpolyIdealRingHomDef_2 (Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335)) a) = 0 := by
      rw [ideal_eq_of_mvpoly_lem_9]
      exact RingHom.mem_ker.mp ha
    have h1 : Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335)) a = 0 :=
      (aux_bijective_lem_12 B hU hB).1 (by rw [h0, map_zero])
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h1
  · intro a ha
    exact RingHom.mem_ker.mpr (B.eq_zero_of_mvpoly_ideal_lem_8 a ha)

theorem aux_bijective_lem_30 (B : AuxNs2135 π c S s) (hU : IsAffineOpen U)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    Function.Bijective B.mvpolyIdealRingHomDef_2 :=
  aux_bijective_lem_12 B hU hB

end AuxNs2135

end AuxNs6572

end
