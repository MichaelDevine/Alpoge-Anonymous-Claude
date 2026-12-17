import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemePolyIdeal2
import Reductions.Scheme.SchemeSheafPoly2
import Reductions.Polynomial.PolySubmoduleLinearMapMem

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

universe u v

def finsetDef_119 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ))

theorem mvpoly_ideal_eq_of_finset_lem (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) :
    finsetDef_119 R S = Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) := rfl

theorem mvpoly_mem_of_finset_lem_2 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) {i : σ}
    (hi : i ∈ S) : (MvPolynomial.X i : MvPolynomial σ R) ∈ finsetDef_119 R S :=
  Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

def mvpolyFinsetDef_2 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ) (hi : i ∈ S) :
    ↥(finsetDef_119 R S) :=
  ⟨MvPolynomial.X i, mvpoly_mem_of_finset_lem_2 R S hi⟩

@[simp] theorem mvpoly_eq_of_finset_lem_3 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ)
    (hi : i ∈ S) :
    ((mvpolyFinsetDef_2 R S i hi : ↥(finsetDef_119 R S)) : MvPolynomial σ R) = MvPolynomial.X i := rfl

private theorem ideal_mem_lem_41 {A : Type u} [CommRing A] (s : Set A)
    (P : Ideal ↥(reesAlgebra (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, idealDef_40 (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : idealDef_40 (Ideal.span s) a ∈ P := by
  obtain ⟨r, hr⟩ := a
  induction hr using Submodule.span_induction with
  | mem x hx => exact hP x hx _
  | zero =>
      have e : idealDef_40 (Ideal.span s) (0 : ↥(Ideal.span s)) = 0 := by
        apply Subtype.ext
        simp [poly_eq_of_ideal_lem_2]
      show idealDef_40 (Ideal.span s) (0 : ↥(Ideal.span s)) ∈ P
      rw [e]
      exact P.zero_mem
  | add x y hx hy ihx ihy =>
      have e : idealDef_40 (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩)
          = idealDef_40 (Ideal.span s) ⟨x, hx⟩ + idealDef_40 (Ideal.span s) ⟨y, hy⟩ := by
        apply Subtype.ext
        simp [poly_eq_of_ideal_lem_2]
      show idealDef_40 (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩) ∈ P
      rw [e]
      exact P.add_mem ihx ihy
  | smul c x hx ih =>
      have e : idealDef_40 (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s)))
          = c • idealDef_40 (Ideal.span s) ⟨x, hx⟩ := by
        apply Subtype.ext
        simp [poly_eq_of_ideal_lem_2, Polynomial.smul_monomial, smul_eq_mul]
      show idealDef_40 (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s))) ∈ P
      rw [e, Algebra.smul_def]
      exact Ideal.mul_mem_left P _ ih

private theorem ideal_mem_lem_26 {A : Type u} [CommRing A] (s : Set A)
    (P : HomogeneousIdeal (polySubmoduleLinearMapDef (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, idealDef_40 (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : idealDef_40 (Ideal.span s) a ∈ P :=
  ideal_mem_lem_41 s P.toIdeal (fun y hy hy2 => hP y hy hy2) a

theorem scheme_i_sup_eq_of_finset_lem_2 (R : Type u) [CommRing R] {σ : Type v}
    (S : Finset σ) :
    (⨆ i : ↥S, Scheme.Hom.opensRange
        (schemeIdealDef (finsetDef_119 R S) (mvpolyFinsetDef_2 R S i.1 i.2)))
      = (⊤ : (schemeIdealDef_5 (finsetDef_119 R S)).Opens) := by
  refine le_antisymm le_top ?_
  rw [SetLike.le_def]
  intro x _
  have h_step_12858 : x ∈ (⨆ a : ↥(finsetDef_119 R S),
      Proj.basicOpen (polySubmoduleLinearMapDef (finsetDef_119 R S)) (idealDef_40 (finsetDef_119 R S) a)) := by
    rw [i_sup_eq_of_ideal_lem]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp h_step_12858
  by_contra hxn
  refine (Proj.mem_basicOpen ..).mp ha ?_
  refine ideal_mem_lem_26
    ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) _ ?_ a
  intro y hy hy2
  obtain ⟨i, hiS, rfl⟩ := hy
  by_contra hcon
  refine hxn (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, Finset.mem_coe.mp hiS⟩, ?_⟩)
  rw [of_ideal_lem_87]
  exact (Proj.mem_basicOpen ..).mpr hcon

theorem mvpoly_mem_lem_24 (R : Type u) [CommRing R] {σ : Type v} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  have key : ∀ x : MvPolynomial σ R, x * MvPolynomial.X i = 0 → x = 0 := by
    intro x hx
    ext m
    have h := MvPolynomial.coeff_mul_X m i x
    rw [hx, MvPolynomial.coeff_zero] at h
    simp [← h]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

def aux_decl_568 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i =>
    if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
    else MvPolynomial.X i

theorem mvpoly_ne_of_finset_lem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ)
    (s : σ) (i : σ) :
    aux_decl_568 R S s (MvPolynomial.X i) =
      if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
      else MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

@[simp] theorem mvpoly_of_finset_lem_3 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (hi : i ∈ S) (aux_sym_8036 : i ≠ s) :
    aux_decl_568 R S s (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s := by
  rw [mvpoly_ne_of_finset_lem, if_pos ⟨hi, aux_sym_8036⟩]

@[simp] theorem mvpoly_eq_of_finset_lem_11 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) :
    aux_decl_568 R S s (MvPolynomial.X s) = (MvPolynomial.X s : MvPolynomial σ R) := by
  rw [mvpoly_ne_of_finset_lem, if_neg]
  rintro ⟨-, h⟩
  exact h rfl

@[simp] theorem mvpoly_eq_of_finset_lem_12 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (h : ¬ (i ∈ S ∧ i ≠ s)) :
    aux_decl_568 R S s (MvPolynomial.X i) = (MvPolynomial.X i : MvPolynomial σ R) := by
  rw [mvpoly_ne_of_finset_lem, if_neg h]

theorem mvpoly_eq_of_finset_lem_10 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (r : R) :
    aux_decl_568 R S s (MvPolynomial.C r) = (MvPolynomial.C r : MvPolynomial σ R) := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (aux_decl_568 R S s).commutes r

theorem mvpoly_ideal_eq_of_finset_lem_2 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    Ideal.map (aux_decl_568 R S s).toRingHom (finsetDef_119 R S)
      = Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)} := by
  apply le_antisymm
  · rw [mvpoly_ideal_eq_of_finset_lem, Ideal.map_span, Ideal.span_le]
    rintro y ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    show (aux_decl_568 R S s).toRingHom (MvPolynomial.X i) ∈
      Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)}
    by_cases h : i ∈ S ∧ i ≠ s
    · rw [show (aux_decl_568 R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s from
        mvpoly_of_finset_lem_3 R S s h.1 h.2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have h_step_51780 : i = s := by
        by_contra aux_sym_8036
        exact h ⟨Finset.mem_coe.mp hi, aux_sym_8036⟩
      rw [show (aux_decl_568 R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) from mvpoly_eq_of_finset_lem_12 R S s h, h_step_51780]
      exact Ideal.mem_span_singleton_self _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : (MvPolynomial.X s : MvPolynomial σ R) ∈ finsetDef_119 R S := mvpoly_mem_of_finset_lem_2 R S hs
    have h2 := Ideal.mem_map_of_mem ((aux_decl_568 R S s).toRingHom) h1
    rw [show (aux_decl_568 R S s).toRingHom (MvPolynomial.X s)
        = (MvPolynomial.X s : MvPolynomial σ R) from mvpoly_eq_of_finset_lem_11 R S s] at h2
    exact h2

private theorem alg_hom_eq_of_ideal_lem_6 {A : Type u} [CommRing A] (I : Ideal A) (r : A) :
    ((idealRingHomDef_13 I r : ↥(polySubmoduleLinearMapDef I 0)) : ↥(reesAlgebra I))
      = algebraMap A ↥(reesAlgebra I) r := by
  apply Subtype.ext
  rw [poly_eq_of_ideal_lem_5]
  simp [Polynomial.C_eq_algebraMap]

private def mvpolyRingHomFinsetDef_9 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ↥(reesAlgebra (finsetDef_119 R S)) →+* MvPolynomial σ R :=
  idealRingHomDef_12 (finsetDef_119 R S) (aux_decl_568 R S s).toRingHom (MvPolynomial.X s)
    (mvpoly_ideal_eq_of_finset_lem_2 R S s hs) (mvpoly_mem_lem_24 R s)

private theorem mvpoly_alg_hom_eq_of_finset_lem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    mvpolyRingHomFinsetDef_9 R S s hs (algebraMap (MvPolynomial σ R) ↥(reesAlgebra (finsetDef_119 R S)) r)
      = aux_decl_568 R S s r :=
  alg_hom_eq_of_ideal_ring_hom_lem (finsetDef_119 R S) (aux_decl_568 R S s).toRingHom (MvPolynomial.X s)
    (mvpoly_ideal_eq_of_finset_lem_2 R S s hs) (mvpoly_mem_lem_24 R s) r

private theorem eq_of_finset_lem_139 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    mvpolyRingHomFinsetDef_9 R S s hs (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)) = 1 :=
  eq_of_ideal_ring_hom_lem (finsetDef_119 R S) (aux_decl_568 R S s).toRingHom (MvPolynomial.X s)
    (mvpoly_ideal_eq_of_finset_lem_2 R S s hs) (mvpoly_mem_lem_24 R s)
    (mvpolyFinsetDef_2 R S s hs) (by rw [mvpoly_eq_of_finset_lem_3]; exact mvpoly_eq_of_finset_lem_11 R S s)

private theorem submonoid_of_finset_lem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∀ y : ↥(Submonoid.powers (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs))),
      IsUnit (mvpolyRingHomFinsetDef_9 R S s hs (y : ↥(reesAlgebra (finsetDef_119 R S)))) := by
  rintro ⟨y, n, rfl⟩
  show IsUnit (mvpolyRingHomFinsetDef_9 R S s hs
    ((idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)) ^ n))
  rw [map_pow, eq_of_finset_lem_139, one_pow]
  exact isUnit_one

private def idealLocalizationRingHomDef_3 {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I) :
    HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a) →+*
      Localization (Submonoid.powers (idealDef_40 I a)) :=
  algebraMap (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a))
    (Localization (Submonoid.powers (idealDef_40 I a)))

private theorem eq_of_ideal_lem_85 {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I)
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :
    idealLocalizationRingHomDef_3 I a z = HomogeneousLocalization.val z :=
  HomogeneousLocalization.algebraMap_apply ..

private def auxDef_10133 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    HomogeneousLocalization.Away (polySubmoduleLinearMapDef (finsetDef_119 R S))
        (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)) →+* MvPolynomial σ R :=
  (IsLocalization.lift (submonoid_of_finset_lem R S s hs)).comp
    (idealLocalizationRingHomDef_3 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs))

private theorem localization_of_finset_lem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S)
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef (finsetDef_119 R S))
      (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs))) :
    auxDef_10133 R S s hs z =
      IsLocalization.lift (submonoid_of_finset_lem R S s hs) (HomogeneousLocalization.val z) := by
  show IsLocalization.lift (submonoid_of_finset_lem R S s hs)
      (idealLocalizationRingHomDef_3 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) z) = _
  rw [eq_of_ideal_lem_85]

private theorem aux_eq_lem_2203 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    auxDef_10133 R S s hs (ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) r)
      = aux_decl_568 R S s r := by
  have aux_sym_1515 : HomogeneousLocalization.val (ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) r)
      = Localization.mk
          ((idealRingHomDef_13 (finsetDef_119 R S) r : ↥(reesAlgebra (finsetDef_119 R S)))) 1 := rfl
  rw [localization_of_finset_lem, aux_sym_1515, Localization.mk_eq_mk', IsLocalization.mk'_one,
    IsLocalization.lift_eq, alg_hom_eq_of_ideal_lem_6, mvpoly_alg_hom_eq_of_finset_lem]

private def mvpolyRingHomFinsetDef_7 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    MvPolynomial σ R →+* HomogeneousLocalization.Away (polySubmoduleLinearMapDef (finsetDef_119 R S))
      (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)) :=
  MvPolynomial.eval₂Hom
    ((ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)).comp
      (MvPolynomial.C : R →+* MvPolynomial σ R))
    (fun i => if h : i ∈ S ∧ i ≠ s then
        idealDef_32 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (mvpolyFinsetDef_2 R S i h.1)
      else ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.X i))

private theorem mvpoly_eq_of_finset_lem_7 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : R) :
    mvpolyRingHomFinsetDef_7 R S s hs (MvPolynomial.C r)
      = ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private theorem mvpoly_ne_of_finset_lem_2 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (i : σ) :
    mvpolyRingHomFinsetDef_7 R S s hs (MvPolynomial.X i)
      = if h : i ∈ S ∧ i ≠ s then
          idealDef_32 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (mvpolyFinsetDef_2 R S i h.1)
        else ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

private theorem mvpoly_eq_of_finset_lem_9 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    mvpolyRingHomFinsetDef_7 R S s hs (MvPolynomial.X s)
      = ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.X s) := by
  rw [mvpoly_ne_of_finset_lem_2, dif_neg]
  rintro ⟨-, h⟩
  exact h rfl

private theorem eq_of_mvpoly_finset_lem_8 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    mvpolyRingHomFinsetDef_7 R S s hs (aux_decl_568 R S s f)
      = ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) f := by
  have key : (mvpolyRingHomFinsetDef_7 R S s hs).comp ((aux_decl_568 R S s).toRingHom)
      = ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show mvpolyRingHomFinsetDef_7 R S s hs (aux_decl_568 R S s (MvPolynomial.C r)) = _
      rw [mvpoly_eq_of_finset_lem_10, mvpoly_eq_of_finset_lem_7]
    · intro i
      show mvpolyRingHomFinsetDef_7 R S s hs (aux_decl_568 R S s (MvPolynomial.X i)) = _
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [mvpoly_of_finset_lem_3 R S s h.1 h.2, map_mul, mvpoly_ne_of_finset_lem_2, dif_pos h, mvpoly_eq_of_finset_lem_9]
        have hb := eq_of_ideal_lem_59 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)
          (mvpolyFinsetDef_2 R S i h.1)
        rw [mvpoly_eq_of_finset_lem_3, mvpoly_eq_of_finset_lem_3] at hb
        exact hb.symm
      · rw [mvpoly_eq_of_finset_lem_12 R S s h, mvpoly_ne_of_finset_lem_2, dif_neg h]
  exact DFunLike.congr_fun key f

private theorem eq_of_mvpoly_finset_lem_12 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    auxDef_10133 R S s hs (mvpolyRingHomFinsetDef_7 R S s hs f) = f := by
  have key : (auxDef_10133 R S s hs).comp (mvpolyRingHomFinsetDef_7 R S s hs) = RingHom.id (MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show auxDef_10133 R S s hs (mvpolyRingHomFinsetDef_7 R S s hs (MvPolynomial.C r)) = MvPolynomial.C r
      rw [mvpoly_eq_of_finset_lem_7, aux_eq_lem_2203, mvpoly_eq_of_finset_lem_10]
    · intro i
      show auxDef_10133 R S s hs (mvpolyRingHomFinsetDef_7 R S s hs (MvPolynomial.X i)) = MvPolynomial.X i
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [mvpoly_ne_of_finset_lem_2, dif_pos h]
        have hb := eq_of_ideal_lem_59 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)
          (mvpolyFinsetDef_2 R S i h.1)
        rw [mvpoly_eq_of_finset_lem_3, mvpoly_eq_of_finset_lem_3] at hb
        have h2 := congrArg (auxDef_10133 R S s hs) hb
        rw [aux_eq_lem_2203, map_mul, aux_eq_lem_2203,
          mvpoly_of_finset_lem_3 R S s h.1 h.2, mvpoly_eq_of_finset_lem_11] at h2
        have hnzd := mvpoly_mem_lem_24 R s
        exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h2.symm
      · rw [mvpoly_ne_of_finset_lem_2, dif_neg h, aux_eq_lem_2203, mvpoly_eq_of_finset_lem_12 R S s h]
  exact DFunLike.congr_fun key f

private theorem surjective_of_finset_lem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) : Function.Surjective (mvpolyRingHomFinsetDef_7 R S s hs) := by
  intro z
  obtain ⟨n, r, hr⟩ := eq_of_ideal_lem_43 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) z
  have hLc : auxDef_10133 R S s hs
      (ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)
        ((mvpolyFinsetDef_2 R S s hs : ↥(finsetDef_119 R S)) : MvPolynomial σ R))
      = (MvPolynomial.X s : MvPolynomial σ R) := by
    rw [aux_eq_lem_2203, mvpoly_eq_of_finset_lem_3, mvpoly_eq_of_finset_lem_11]
  have hpL : auxDef_10133 R S s hs
      (ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)
        ((mvpolyFinsetDef_2 R S s hs : ↥(finsetDef_119 R S)) : MvPolynomial σ R) ^ n)
      = auxDef_10133 R S s hs
        (ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)
          ((mvpolyFinsetDef_2 R S s hs : ↥(finsetDef_119 R S)) : MvPolynomial σ R)) ^ n :=
    map_pow (auxDef_10133 R S s hs)
      (ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)
        ((mvpolyFinsetDef_2 R S s hs : ↥(finsetDef_119 R S)) : MvPolynomial σ R)) n
  have h2 : auxDef_10133 R S s hs z * (MvPolynomial.X s : MvPolynomial σ R) ^ n
      = aux_decl_568 R S s r := by
    have hcg := congrArg (auxDef_10133 R S s hs) hr
    rw [map_mul, hpL, hLc, aux_eq_lem_2203] at hcg
    exact hcg
  have h_step_38071 : mvpolyRingHomFinsetDef_7 R S s hs ((MvPolynomial.X s : MvPolynomial σ R) ^ n)
      = mvpolyRingHomFinsetDef_7 R S s hs (MvPolynomial.X s) ^ n :=
    map_pow (mvpolyRingHomFinsetDef_7 R S s hs) (MvPolynomial.X s) n
  have h3 : mvpolyRingHomFinsetDef_7 R S s hs (auxDef_10133 R S s hs z) *
      ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.X s) ^ n
      = ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) r := by
    have hcg := congrArg (mvpolyRingHomFinsetDef_7 R S s hs) h2
    rw [map_mul, h_step_38071, mvpoly_eq_of_finset_lem_9, eq_of_mvpoly_finset_lem_8] at hcg
    exact hcg
  have h_step_47997 : ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.X s) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleLinearMapDef (finsetDef_119 R S))
        (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs))) :=
    mem_of_ideal_lem_39 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)
  have hnzd : ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.X s) ^ n ∈
      nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleLinearMapDef (finsetDef_119 R S))
        (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs))) :=
    pow_mem h_step_47997 n
  refine ⟨auxDef_10133 R S s hs z, ?_⟩
  have h : mvpolyRingHomFinsetDef_7 R S s hs (auxDef_10133 R S s hs z) *
      ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.X s) ^ n
      = z * ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) (MvPolynomial.X s) ^ n := by
    rw [h3]
    exact hr.symm
  exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h

private theorem mvpoly_ring_hom_eq_of_finset_lem (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∃ e : HomogeneousLocalization.Away (polySubmoduleLinearMapDef (finsetDef_119 R S))
        (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)) ≃+* MvPolynomial σ R,
      e.symm.toRingHom.comp (aux_decl_568 R S s).toRingHom
        = ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) := by
  have hL : Function.LeftInverse (auxDef_10133 R S s hs) (mvpolyRingHomFinsetDef_7 R S s hs) :=
    fun f => eq_of_mvpoly_finset_lem_12 R S s hs f
  refine ⟨(RingEquiv.ofBijective (mvpolyRingHomFinsetDef_7 R S s hs)
      ⟨hL.injective, surjective_of_finset_lem R S s hs⟩).symm, ?_⟩
  rw [RingEquiv.symm_symm]
  refine RingHom.ext fun f => ?_
  exact eq_of_mvpoly_finset_lem_8 R S s hs f

def auxDef_7744 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ)
    (hs : s ∈ S) :
    HomogeneousLocalization.Away (polySubmoduleLinearMapDef (finsetDef_119 R S))
        (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)) ≃+* MvPolynomial σ R :=
  (mvpoly_ring_hom_eq_of_finset_lem R S s hs).choose

theorem eq_of_finset_lem_212 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    (auxDef_7744 R S s hs).symm.toRingHom.comp (aux_decl_568 R S s).toRingHom
      = ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) :=
  (mvpoly_ring_hom_eq_of_finset_lem R S s hs).choose_spec

theorem eq_of_mvpoly_finset_lem_6 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    auxDef_7744 R S s hs (ringHomDef_81 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs) f)
      = aux_decl_568 R S s f := by
  have h := congrArg (fun g : MvPolynomial σ R →+*
      HomogeneousLocalization.Away (polySubmoduleLinearMapDef (finsetDef_119 R S))
        (idealDef_40 (finsetDef_119 R S) (mvpolyFinsetDef_2 R S s hs)) => g f)
    (eq_of_finset_lem_212 R S s hs)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe] at h
  rw [← h]
  exact (auxDef_7744 R S s hs).apply_symm_apply _

end AuxNs6572
