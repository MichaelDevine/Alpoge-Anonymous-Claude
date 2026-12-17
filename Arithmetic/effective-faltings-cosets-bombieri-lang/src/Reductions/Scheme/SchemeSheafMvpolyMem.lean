import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafIdealEq
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : AuxNs4495 p U m} {S : Finset (Fin m)} {s : Fin m}

theorem mem_of_sheaf_lem_4 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (i : Fin m) (hi : i ∈ S) :
    c.aux_sym_271 i ∈ Z.ideal ⟨U, hU⟩ := by
  rw [AuxNs4495.ideal_eq_of_sheaf_finset_lem c hU Z S aux_sym_5944]
  exact Ideal.subset_span (Set.mem_image_of_mem c.aux_sym_271 (Finset.mem_coe.mpr hi))

theorem ideal_eq_zero_of_sheaf_lem_2 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (i : Fin m) (hi : i ∈ S) :
    (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.aux_sym_271 i) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact mem_of_sheaf_lem_4 hU Z aux_sym_5944 i hi

theorem aux_lem_30417 (hU : IsAffineOpen U) (B : AuxNs2135 π c S s)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    IsAffineOpen B.domain := by
  have h_step_32797 : IsAffine U.toScheme := hU
  have hA : IsAffine (schemeDef_157 k m) := inferInstance
  have hP : IsAffine (Limits.pullback (schemeFinsetDef_3 k m S s) c.map) := inferInstance
  exact IsAffine.of_isIso hB.isoPullback.hom

private theorem ideal_eq_zero_of_sheaf_lem_4 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) :
    ∀ a ∈ Z.ideal ⟨U, hU⟩,
      ((Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})).comp
          (π.appLE U B.domain B.fld_2425).hom) a = 0 := by
  have key : Ideal.span (c.aux_sym_271 '' (S : Set (Fin m))) ≤
      Ideal.comap (π.appLE U B.domain B.fld_2425).hom
        (Ideal.span {B.aux_sym_7565.aux_sym_271 s}) := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    have hmem : (π.appLE U B.domain B.fld_2425).hom (c.aux_sym_271 i) ∈
        Ideal.span {B.aux_sym_7565.aux_sym_271 s} := by
      by_cases his : i = s
      · subst his
        rw [AuxNs2135.aux_eq_lem_12226 B]
        exact Ideal.mem_span_singleton_self _
      · rw [AuxNs2135.aux_lem_7075 B i (Finset.mem_coe.mp hi) his]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    exact hmem
  intro a ha
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  rw [AuxNs4495.ideal_eq_of_sheaf_finset_lem c hU Z S aux_sym_5944] at ha
  exact Ideal.mem_comap.mp (key ha)

def sheafIdealRingHomDef (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (_hs : s ∈ S) :
    (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+* (Γ(X₁, B.domain) ⧸ Ideal.span {B.aux_sym_7565.aux_sym_271 s}) :=
  Ideal.Quotient.lift (Z.ideal ⟨U, hU⟩)
    ((Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})).comp
      (π.appLE U B.domain B.fld_2425).hom)
    (ideal_eq_zero_of_sheaf_lem_4 hU Z aux_sym_5944 B)

theorem ideal_of_sheaf_lem_2 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (a : Γ(X, U)) :
    sheafIdealRingHomDef hU Z aux_sym_5944 B hs ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) =
      (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s}))
        ((π.appLE U B.domain B.fld_2425).hom a) :=
  rfl

def sheafMvpolyIdealDef_4 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S) :
    MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
      (Γ(X₁, B.domain) ⧸ Ideal.span {B.aux_sym_7565.aux_sym_271 s}) :=
  MvPolynomial.eval₂Hom (sheafIdealRingHomDef hU Z aux_sym_5944 B hs)
    (fun t => (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})) (B.aux_sym_7565.aux_sym_271 t.1))

theorem mvpoly_eq_of_sheaf_lem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (r : Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :
    sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs (MvPolynomial.C r) = sheafIdealRingHomDef hU Z aux_sym_5944 B hs r :=
  MvPolynomial.eval₂Hom_C _ _ r

theorem mvpoly_ideal_of_sheaf_lem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (t : ↥(S.erase s)) :
    sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs (MvPolynomial.X t) =
      (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})) (B.aux_sym_7565.aux_sym_271 t.1) :=
  MvPolynomial.eval₂Hom_X' _ _ t

private def sheafMvpolyIdealDef (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : AuxNs4495 p U m) (aux_sym_8373 : Finset (Fin m)) (aux_sym_9323 : Fin m) (j : Fin m) :
    MvPolynomial ↥(aux_sym_8373.erase aux_sym_9323) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  if h : j ∈ aux_sym_8373.erase aux_sym_9323 then MvPolynomial.X ⟨j, h⟩
  else MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.aux_sym_271 j))

private theorem mvpoly_eq_of_sheaf_finset_lem_2 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : AuxNs4495 p U m) (aux_sym_8373 : Finset (Fin m)) (aux_sym_9323 : Fin m) (j : Fin m)
    (h : j ∈ aux_sym_8373.erase aux_sym_9323) :
    sheafMvpolyIdealDef hU Z cc aux_sym_8373 aux_sym_9323 j = MvPolynomial.X ⟨j, h⟩ :=
  dif_pos h

private theorem mvpoly_ideal_of_sheaf_lem_2 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : AuxNs4495 p U m) (aux_sym_8373 : Finset (Fin m)) (aux_sym_9323 : Fin m) (j : Fin m)
    (h : j ∉ aux_sym_8373.erase aux_sym_9323) :
    sheafMvpolyIdealDef hU Z cc aux_sym_8373 aux_sym_9323 j =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (cc.aux_sym_271 j)) :=
  dif_neg h

private def sheafMvpolyIdealDef_7 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : AuxNs4495 p U m) (aux_sym_8373 : Finset (Fin m)) (aux_sym_9323 : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) Γ(X, U) →+*
      MvPolynomial ↥(aux_sym_8373.erase aux_sym_9323) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.C : (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) →+*
        MvPolynomial ↥(aux_sym_8373.erase aux_sym_9323) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)).comp
      (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)))
    (fun i => sheafMvpolyIdealDef hU Z cc aux_sym_8373 aux_sym_9323 i.down)

private theorem mvpoly_ideal_of_sheaf_lem_6 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : AuxNs4495 p U m) (aux_sym_8373 : Finset (Fin m)) (aux_sym_9323 : Fin m) (a : Γ(X, U)) :
    sheafMvpolyIdealDef_7 hU Z cc aux_sym_8373 aux_sym_9323 (MvPolynomial.C a) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  MvPolynomial.eval₂Hom_C _ _ a

private theorem mvpoly_eq_of_sheaf_finset_lem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (cc : AuxNs4495 p U m) (aux_sym_8373 : Finset (Fin m)) (aux_sym_9323 : Fin m) (j : Fin m) :
    sheafMvpolyIdealDef_7 hU Z cc aux_sym_8373 aux_sym_9323 (MvPolynomial.X (ULift.up j)) = sheafMvpolyIdealDef hU Z cc aux_sym_8373 aux_sym_9323 j :=
  MvPolynomial.eval₂Hom_X' _ _ (ULift.up j)

private theorem eq_zero_of_sheaf_lem_3 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (i : Fin m) :
    sheafMvpolyIdealDef_7 hU Z c S s (B.mvpolyDef_335 i) = 0 := by
  have hpr : B.mvpolyDef_335 i =
      (if i ∈ S ∧ i ≠ s then
          MvPolynomial.X (ULift.up i) * MvPolynomial.X (ULift.up s)
        else MvPolynomial.X (ULift.up i)) - MvPolynomial.C (c.aux_sym_271 i) := rfl
  have h_step_1703 : s ∉ S.erase s := fun hc => (Finset.mem_erase.mp hc).1 rfl
  rw [hpr]
  by_cases h : i ∈ S ∧ i ≠ s
  · rw [if_pos h, map_sub, map_mul, mvpoly_eq_of_sheaf_finset_lem, mvpoly_eq_of_sheaf_finset_lem, mvpoly_ideal_of_sheaf_lem_6,
      mvpoly_ideal_of_sheaf_lem_2 hU Z c S s s h_step_1703,
      ideal_eq_zero_of_sheaf_lem_2 hU Z aux_sym_5944 s hs, ideal_eq_zero_of_sheaf_lem_2 hU Z aux_sym_5944 i h.1, map_zero,
      mul_zero, sub_zero]
  · have hnot : i ∉ S.erase s := fun hc =>
      h ⟨(Finset.mem_erase.mp hc).2, (Finset.mem_erase.mp hc).1⟩
    rw [if_neg h, map_sub, mvpoly_eq_of_sheaf_finset_lem, mvpoly_ideal_of_sheaf_lem_6,
      mvpoly_ideal_of_sheaf_lem_2 hU Z c S s i hnot, sub_self]

private theorem ideal_eq_zero_of_sheaf_lem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S) :
    ∀ a ∈ Ideal.span (Set.range B.mvpolyDef_335), sheafMvpolyIdealDef_7 hU Z c S s a = 0 := by
  have hsub : Ideal.span (Set.range B.mvpolyDef_335) ≤ RingHom.ker (sheafMvpolyIdealDef_7 hU Z c S s) := by
    rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    exact eq_zero_of_sheaf_lem_3 hU Z aux_sym_5944 B hs i
  intro a ha
  exact RingHom.mem_ker.mp (hsub ha)

private def sheafMvpolyIdealDef_5 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    Γ(X₁, B.domain) →+* MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (Ideal.Quotient.lift (Ideal.span (Set.range B.mvpolyDef_335)) (sheafMvpolyIdealDef_7 hU Z c S s)
      (ideal_eq_zero_of_sheaf_lem hU Z aux_sym_5944 B hs)).comp
    (RingEquiv.ofBijective B.mvpolyIdealRingHomDef_2 (B.aux_bijective_lem_30 hU hB)).symm.toRingHom

private theorem eq_of_sheaf_mvpoly_lem_2 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map)
    (f : MvPolynomial (ULift.{u} (Fin m)) Γ(X, U)) :
    sheafMvpolyIdealDef_5 hU Z aux_sym_5944 B hs hB (B.mvpolyRingHomEvalDef_3 f) = sheafMvpolyIdealDef_7 hU Z c S s f := by
  have h1 : (RingEquiv.ofBijective B.mvpolyIdealRingHomDef_2 (B.aux_bijective_lem_30 hU hB)).symm
      (B.mvpolyRingHomEvalDef_3 f) = (Ideal.Quotient.mk (Ideal.span (Set.range B.mvpolyDef_335))) f := by
    apply (RingEquiv.ofBijective B.mvpolyIdealRingHomDef_2 (B.aux_bijective_lem_30 hU hB)).injective
    rw [RingEquiv.apply_symm_apply]
    exact (AuxNs2135.ideal_eq_of_mvpoly_lem_9 B f).symm
  have h2 : sheafMvpolyIdealDef_5 hU Z aux_sym_5944 B hs hB (B.mvpolyRingHomEvalDef_3 f)
      = (Ideal.Quotient.lift (Ideal.span (Set.range B.mvpolyDef_335)) (sheafMvpolyIdealDef_7 hU Z c S s)
          (ideal_eq_zero_of_sheaf_lem hU Z aux_sym_5944 B hs))
          ((RingEquiv.ofBijective B.mvpolyIdealRingHomDef_2 (B.aux_bijective_lem_30 hU hB)).symm
            (B.mvpolyRingHomEvalDef_3 f)) := rfl
  simp only [h2, h1, Ideal.Quotient.lift_mk]

private theorem eq_of_sheaf_lem_10 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map)
    (i : Fin m) :
    sheafMvpolyIdealDef_5 hU Z aux_sym_5944 B hs hB (B.aux_sym_7565.aux_sym_271 i) = sheafMvpolyIdealDef hU Z c S s i := by
  rw [← AuxNs2135.mvpoly_eq_lem_199 B i, eq_of_sheaf_mvpoly_lem_2, mvpoly_eq_of_sheaf_finset_lem]

private theorem eq_zero_of_sheaf_lem_4 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    sheafMvpolyIdealDef_5 hU Z aux_sym_5944 B hs hB (B.aux_sym_7565.aux_sym_271 s) = 0 := by
  rw [eq_of_sheaf_lem_10 hU Z aux_sym_5944 B hs hB s,
    mvpoly_ideal_of_sheaf_lem_2 hU Z c S s s (fun hc => (Finset.mem_erase.mp hc).1 rfl),
    ideal_eq_zero_of_sheaf_lem_2 hU Z aux_sym_5944 s hs, map_zero]

private def sheafMvpolyIdealDef_6 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.aux_sym_7565.aux_sym_271 s}) →+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  Ideal.Quotient.lift (Ideal.span {B.aux_sym_7565.aux_sym_271 s}) (sheafMvpolyIdealDef_5 hU Z aux_sym_5944 B hs hB)
    (by
      intro a ha
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, eq_zero_of_sheaf_lem_4 hU Z aux_sym_5944 B hs hB, mul_zero])

private theorem ideal_eq_of_sheaf_lem_3 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map)
    (a : Γ(X₁, B.domain)) :
    sheafMvpolyIdealDef_6 hU Z aux_sym_5944 B hs hB ((Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})) a)
      = sheafMvpolyIdealDef_5 hU Z aux_sym_5944 B hs hB a :=
  rfl

theorem bijective_of_sheaf_lem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    Function.Bijective (sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs) := by
  have hcomp : (sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs).comp (sheafMvpolyIdealDef_7 hU Z c S s)
      = (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})).comp B.mvpolyRingHomEvalDef_3 := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro a
      simp only [RingHom.comp_apply]
      rw [mvpoly_ideal_of_sheaf_lem_6, AuxNs2135.mvpoly_eq_lem_225 B a, mvpoly_eq_of_sheaf_lem, ideal_of_sheaf_lem_2]
    · rintro ⟨i⟩
      simp only [RingHom.comp_apply]
      rw [mvpoly_eq_of_sheaf_finset_lem, AuxNs2135.mvpoly_eq_lem_199 B i]
      by_cases h : i ∈ S.erase s
      · rw [mvpoly_eq_of_sheaf_finset_lem_2 hU Z c S s i h, mvpoly_ideal_of_sheaf_lem]
      · have h_step_12015 : (π.appLE U B.domain B.fld_2425).hom (c.aux_sym_271 i) = B.aux_sym_7565.aux_sym_271 i := by
          by_cases his : i = s
          · subst his
            exact AuxNs2135.aux_eq_lem_12226 B
          · exact AuxNs2135.aux_eq_lem_10953 B i
              (fun hi => h (Finset.mem_erase.mpr ⟨his, hi⟩))
        rw [mvpoly_ideal_of_sheaf_lem_2 hU Z c S s i h, mvpoly_eq_of_sheaf_lem, ideal_of_sheaf_lem_2, h_step_12015]
  constructor
  · have hleft : (sheafMvpolyIdealDef_6 hU Z aux_sym_5944 B hs hB).comp (sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs)
        = RingHom.id (MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) := by
      refine MvPolynomial.ringHom_ext ?_ ?_
      · intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [mvpoly_eq_of_sheaf_lem, ideal_of_sheaf_lem_2, ideal_eq_of_sheaf_lem_3, ← AuxNs2135.mvpoly_eq_lem_225 B a,
          eq_of_sheaf_mvpoly_lem_2, mvpoly_ideal_of_sheaf_lem_6]
      · intro t
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [mvpoly_ideal_of_sheaf_lem, ideal_eq_of_sheaf_lem_3, eq_of_sheaf_lem_10]
        exact mvpoly_eq_of_sheaf_finset_lem_2 hU Z c S s t.1 t.2
    intro x y hxy
    have hx : sheafMvpolyIdealDef_6 hU Z aux_sym_5944 B hs hB ((sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs) x) = x :=
      DFunLike.congr_fun hleft x
    have hy : sheafMvpolyIdealDef_6 hU Z aux_sym_5944 B hs hB ((sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs) y) = y :=
      DFunLike.congr_fun hleft y
    rw [← hx, ← hy, hxy]
  · intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := B.aux_surjective_lem_53 hU hB b
    exact ⟨sheafMvpolyIdealDef_7 hU Z c S s f, DFunLike.congr_fun hcomp f⟩

def sheafMvpolyIdealDef_2 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    (Γ(X₁, B.domain) ⧸ Ideal.span {B.aux_sym_7565.aux_sym_271 s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  (RingEquiv.ofBijective (sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs) (bijective_of_sheaf_lem hU Z aux_sym_5944 B hs hB)).symm

theorem eq_of_sheaf_mvpoly_lem (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map)
    (f : MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩)) :
    (sheafMvpolyIdealDef_2 hU Z aux_sym_5944 B hs hB).symm f = sheafMvpolyIdealDef_4 hU Z aux_sym_5944 B hs f :=
  rfl

theorem mvpoly_ideal_of_sheaf_lem_3 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map)
    (a : Γ(X, U)) :
    sheafMvpolyIdealDef_2 hU Z aux_sym_5944 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s}))
          ((π.appLE U B.domain B.fld_2425).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) := by
  apply (sheafMvpolyIdealDef_2 hU Z aux_sym_5944 B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, eq_of_sheaf_mvpoly_lem, mvpoly_eq_of_sheaf_lem, ideal_of_sheaf_lem_2]

theorem mvpoly_ideal_of_sheaf_lem_5 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    sheafMvpolyIdealDef_2 hU Z aux_sym_5944 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})) (B.aux_sym_7565.aux_sym_271 i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ := by
  apply (sheafMvpolyIdealDef_2 hU Z aux_sym_5944 B hs hB).symm.injective
  rw [RingEquiv.symm_apply_apply, eq_of_sheaf_mvpoly_lem]
  exact (mvpoly_ideal_of_sheaf_lem hU Z aux_sym_5944 B hs ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩).symm

theorem ideal_eq_zero_of_sheaf_lem_5 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map) :
    sheafMvpolyIdealDef_2 hU Z aux_sym_5944 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})) (B.aux_sym_7565.aux_sym_271 s)) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})) (B.aux_sym_7565.aux_sym_271 s) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h, map_zero]

theorem mvpoly_ideal_of_sheaf_lem_9 (hU : IsAffineOpen U) (Z : X.IdealSheafData)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (B : AuxNs2135 π c S s) (hs : s ∈ S)
    (hB : IsPullback B.aux_sym_7565.map (π.resLE U B.domain B.fld_2425) (schemeFinsetDef_3 k m S s) c.map)
    (i : Fin m) (hi : i ∉ S) :
    sheafMvpolyIdealDef_2 hU Z aux_sym_5944 B hs hB
        ((Ideal.Quotient.mk (Ideal.span {B.aux_sym_7565.aux_sym_271 s})) (B.aux_sym_7565.aux_sym_271 i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.aux_sym_271 i)) := by
  have h : B.aux_sym_7565.aux_sym_271 i = (π.appLE U B.domain B.fld_2425).hom (c.aux_sym_271 i) :=
    (AuxNs2135.aux_eq_lem_10953 B i hi).symm
  rw [h]
  exact mvpoly_ideal_of_sheaf_lem_3 hU Z aux_sym_5944 B hs hB (c.aux_sym_271 i)

theorem of_sheaf_lem_28 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (hs : s ∈ S) :
    IsAffineOpen (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain :=
  aux_lem_30417 hU (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs)
    (of_scheme_sheaf_lem_167 π c S hπ aux_sym_5944 s hs)

def sheafMvpolyIdealDef_3 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (hs : s ∈ S) :
    (Γ(X₁, (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain) ⧸
        Ideal.span {(schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 s}) ≃+*
      MvPolynomial ↥(S.erase s) (Γ(X, U) ⧸ Z.ideal ⟨U, hU⟩) :=
  sheafMvpolyIdealDef_2 hU Z aux_sym_5944 (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs) hs
    (of_scheme_sheaf_lem_167 π c S hπ aux_sym_5944 s hs)

theorem mvpoly_ideal_of_sheaf_lem_7 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (hs : s ∈ S)
    (a : Γ(X, U)) :
    sheafMvpolyIdealDef_3 hU hπ aux_sym_5944 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 s}))
          ((π.appLE U (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain
            (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).fld_2425).hom a)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
  mvpoly_ideal_of_sheaf_lem_3 hU Z aux_sym_5944 (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs) hs
    (of_scheme_sheaf_lem_167 π c S hπ aux_sym_5944 s hs) a

theorem mvpoly_ideal_of_sheaf_lem_4 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∈ S) (his : i ≠ s) :
    sheafMvpolyIdealDef_3 hU hπ aux_sym_5944 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 s}))
          ((schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 i)) =
      MvPolynomial.X ⟨i, Finset.mem_erase.mpr ⟨his, hi⟩⟩ :=
  mvpoly_ideal_of_sheaf_lem_5 hU Z aux_sym_5944 (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs) hs
    (of_scheme_sheaf_lem_167 π c S hπ aux_sym_5944 s hs) i hi his

theorem ideal_eq_zero_of_sheaf_lem_3 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (hs : s ∈ S) :
    sheafMvpolyIdealDef_3 hU hπ aux_sym_5944 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 s}))
          ((schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 s)) = 0 :=
  ideal_eq_zero_of_sheaf_lem_5 hU Z aux_sym_5944 (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs) hs
    (of_scheme_sheaf_lem_167 π c S hπ aux_sym_5944 s hs)

theorem mvpoly_ideal_of_sheaf_lem_8 (hU : IsAffineOpen U) {Z : X.IdealSheafData}
    (hπ : AuxNs5124 π Z) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (hs : s ∈ S)
    (i : Fin m) (hi : i ∉ S) :
    sheafMvpolyIdealDef_3 hU hπ aux_sym_5944 hs
        ((Ideal.Quotient.mk
            (Ideal.span {(schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 s}))
          ((schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 i)) =
      MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) (c.aux_sym_271 i)) :=
  mvpoly_ideal_of_sheaf_lem_9 hU Z aux_sym_5944 (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs) hs
    (of_scheme_sheaf_lem_167 π c S hπ aux_sym_5944 s hs) i hi

theorem ideal_of_sheaf_lem (hU : IsAffineOpen U)
    {Z : X.IdealSheafData} (hπ : AuxNs5124 π Z)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S) (hs : s ∈ S) :
    (schemeSheafComapDef_21 π Z).ideal
        ⟨(schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).domain,
          of_sheaf_lem_28 hU hπ aux_sym_5944 hs⟩ =
      Ideal.span {(schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565.aux_sym_271 s} := by
  rw [AuxNs4495.ideal_eq_of_sheaf_finset_lem (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs).aux_sym_7565
      (of_sheaf_lem_28 hU hπ aux_sym_5944 hs) (schemeSheafComapDef_21 π Z) {s}
      (AuxNs2135.eq_of_sheaf_lem_3 (schemeSheafFinsetDef_5 π c S hπ aux_sym_5944 s hs) Z hs aux_sym_5944),
    Finset.coe_singleton, Set.image_singleton]

end AuxNs6572

end
