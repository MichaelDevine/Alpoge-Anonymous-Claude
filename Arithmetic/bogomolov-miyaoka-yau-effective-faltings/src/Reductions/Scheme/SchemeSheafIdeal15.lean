import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafDerivationEq
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset5
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Finset.FinsetCardListLe
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafDef_82 (T : AuxNs6492.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) : AuxNs6492.{u} where
  base := T.base
  instField := inferInstance
  scheme := X'
  aux_sym_535 := q
  ideal := I'
  mult := T.mult
  boundary := schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary

theorem eq_of_scheme_sheaf_lem_261 (T : AuxNs6492.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (schemeSheafDef_82 T π q I').base = T.base := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_124 (T : AuxNs6492.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (schemeSheafDef_82 T π q I').scheme = X' := rfl

theorem eq_of_scheme_sheaf_lem_189 (T : AuxNs6492.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (schemeSheafDef_82 T π q I').aux_sym_535 = q := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_162 (T : AuxNs6492.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (schemeSheafDef_82 T π q I').ideal = I' := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_329 (T : AuxNs6492.{u}) {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (schemeSheafDef_82 T π q I').mult = T.mult := rfl

@[simp] theorem of_scheme_sheaf_lem_190 (T : AuxNs6492.{u}) {X' : Scheme.{u}}
    (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base)) (I' : X'.IdealSheafData) :
    (schemeSheafDef_82 T π q I').boundary =
      schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary := rfl

theorem eq_of_scheme_sheaf_lem_357 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : AuxNs5124 π (sheafListDef_13 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (sheafListDef_13 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (x' : ↥X')
    (hx' : x' ∉ (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).support) :
    aux_sym_9990 I' x' = aux_sym_9990 T.ideal (π x') := by
  have hE : schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)
      = (sheafListDef_13 T.ideal T.mult T.boundary).comap π := by
    rw [comap_eq_of_scheme_sheaf_lem_77]
  have hx2 : x' ∉ ((sheafListDef_13 T.ideal T.mult T.boundary).comap π).support := by
    rw [← hE]
    exact hx'
  have htop : sheafIdealDef ((sheafListDef_13 T.ideal T.mult T.boundary).comap π) x' = ⊤ := by
    by_contra aux_sym_8036
    exact hx2 ((iff_of_sheaf_lem_13 _ _).2 aux_sym_8036)
  have hst : sheafIdealDef (T.ideal.comap π) x' = sheafIdealDef I' x' := by
    rw [← hI', eq_of_sheaf_lem_50, eq_of_sheaf_lem_35, htop, ← Ideal.one_eq_top, one_pow, one_mul]
  exact (eq_of_sheaf_lem_41 hst).symm.trans
    (h_step_702.fld_2101 T hT.valid X' π
      (sheafListDef_13 T.ideal T.mult T.boundary) hπ x' hx' T.ideal)

theorem eq_of_scheme_sheaf_lem_90 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (_h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme)
    (hπ : AuxNs5124 π (sheafListDef_13 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (sheafListDef_13 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    {J : Finset (Fin T.boundary.length)} {C' : Set ↥X'}
    (hC' : C' ∈ aux_decl_433
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
      (J.image (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)))
    (hoff : (of_scheme_sheaf_lem_231 hC').genericPoint ∉
      (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).support) :
    sheafDef_15 I' C' = sheafDef_15 T.ideal (⇑π '' C') := by
  have hgen : IsGenericPoint (of_scheme_sheaf_lem_231 hC').genericPoint C' :=
    of_scheme_sheaf_lem_95 hC'
  have h_step_40751 : IsIrreducible (⇑π '' C') :=
    (of_scheme_sheaf_lem_231 hC').image _ π.continuous.continuousOn
  have h_step_47352 : closure (⇑π '' C')
      = closure ({π (of_scheme_sheaf_lem_231 hC').genericPoint} : Set ↥T.scheme) :=
    aux_lem_20380 (f := ⇑π) π.continuous hgen
  have h2 : sheafDef_15 T.ideal (⇑π '' C')
      = aux_sym_9990 T.ideal (π (of_scheme_sheaf_lem_231 hC').genericPoint) := by
    rw [eq_of_scheme_sheaf_lem_37 T.ideal h_step_40751]
    have h3 : closure ({h_step_40751.genericPoint} : Set ↥T.scheme)
        = closure ({π (of_scheme_sheaf_lem_231 hC').genericPoint} : Set ↥T.scheme) := by
      rw [← h_step_47352]
      simp
    rw [(inseparable_iff_closure_eq.mpr h3).eq]
  rw [eq_of_scheme_sheaf_lem_327 I' hC', h2]
  exact eq_of_scheme_sheaf_lem_357 h_step_702 hT π hπ I' hI' _ hoff

private theorem eq_of_scheme_sheaf_lem_174 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) (j : Fin L.length) :
    (schemeSheafListDef_23 π Z L).get (schemeSheafListDef_12 π Z L j) = schemeSheafDef_9 π Z (L.get j) := by
  have hlt : ((schemeSheafListDef_12 π Z L j : Fin (schemeSheafListDef_23 π Z L).length) : ℕ)
      < (L.map (schemeSheafDef_9 π Z)).length := by
    rw [eq_of_scheme_sheaf_lem_126]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_left hlt]
  exact List.getElem_map _

private theorem eq_of_scheme_sheaf_lem_35 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData) :
    (schemeSheafListDef_23 π Z L).get (schemeSheafListDef_36 π Z L) = schemeSheafComapDef_21 π Z := by
  have aux_sym_1561 : (L.map (schemeSheafDef_9 π Z)).length
      ≤ ((schemeSheafListDef_36 π Z L : Fin (schemeSheafListDef_23 π Z L).length) : ℕ) := by
    rw [eq_of_scheme_sheaf_lem_204]
    simp
  simp only [List.get_eq_getElem]
  rw [List.getElem_append_right aux_sym_1561]
  simp [eq_of_scheme_sheaf_lem_204]

private theorem injective_of_scheme_sheaf_lem {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Function.Injective (schemeSheafListDef_12 π Z L) := by
  intro i j hij
  have aux_sym_6589 : ((schemeSheafListDef_12 π Z L i : Fin (schemeSheafListDef_23 π Z L).length) : ℕ)
      = ((schemeSheafListDef_12 π Z L j : Fin (schemeSheafListDef_23 π Z L).length) : ℕ) := by rw [hij]
  rw [eq_of_scheme_sheaf_lem_126, eq_of_scheme_sheaf_lem_126] at aux_sym_6589
  exact Fin.val_injective aux_sym_6589

private theorem aux_sym_767 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (i : Fin (schemeSheafListDef_23 π Z L).length) :
    i = schemeSheafListDef_36 π Z L ∨ ∃ j : Fin L.length, schemeSheafListDef_12 π Z L j = i := by
  have hlen := eq_of_scheme_sheaf_lem_8 π Z L
  have hi : (i : ℕ) < (schemeSheafListDef_23 π Z L).length := i.isLt
  have hlt : (i : ℕ) < L.length + 1 := by omega
  rcases Nat.lt_or_ge (i : ℕ) L.length with hj | hj
  · exact Or.inr ⟨⟨(i : ℕ), hj⟩, Fin.val_injective (by rw [eq_of_scheme_sheaf_lem_126])⟩
  · refine Or.inl (Fin.val_injective ?_)
    rw [eq_of_scheme_sheaf_lem_204]
    omega

private theorem eq_of_scheme_sheaf_lem_220 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (schemeSheafListDef_23 π Z L).length))
    (hnew : schemeSheafListDef_36 π Z L ∉ J') :
    (schemeSheafFinsetDef π Z L J').image (schemeSheafListDef_12 π Z L) = J' := by
  classical
  ext i
  simp only [Finset.mem_image, iff_of_scheme_sheaf_lem_6]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · intro hi
    rcases aux_sym_767 π Z L i with rfl | ⟨j, rfl⟩
    · exact absurd hi hnew
    · exact ⟨j, hi, rfl⟩

private theorem card_eq_of_scheme_sheaf_lem_3 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (schemeSheafListDef_23 π Z L).length)) (hnew : schemeSheafListDef_36 π Z L ∉ J') :
    (schemeSheafFinsetDef π Z L J').card = J'.card := by
  classical
  have h1 := Finset.card_image_of_injective (schemeSheafFinsetDef π Z L J') (injective_of_scheme_sheaf_lem π Z L)
  rw [eq_of_scheme_sheaf_lem_220 π Z L J' hnew] at h1
  exact h1.symm

private theorem card_eq_of_scheme_sheaf_lem_5 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (L : List X.IdealSheafData)
    (J' : Finset (Fin (schemeSheafListDef_23 π Z L).length)) (hnew : schemeSheafListDef_36 π Z L ∈ J') :
    (schemeSheafFinsetDef π Z L J').card + 1 = J'.card := by
  classical
  have h_step_5657 : (schemeSheafFinsetDef π Z L J').image (schemeSheafListDef_12 π Z L) = J'.erase (schemeSheafListDef_36 π Z L) := by
    ext i
    simp only [Finset.mem_image, iff_of_scheme_sheaf_lem_6, Finset.mem_erase]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, hj⟩
      intro hc
      have aux_sym_1515 : ((schemeSheafListDef_12 π Z L j : Fin (schemeSheafListDef_23 π Z L).length) : ℕ)
          = ((schemeSheafListDef_36 π Z L : Fin (schemeSheafListDef_23 π Z L).length) : ℕ) := by rw [hc]
      rw [eq_of_scheme_sheaf_lem_126, eq_of_scheme_sheaf_lem_204] at aux_sym_1515
      exact absurd aux_sym_1515 (Nat.ne_of_lt j.isLt)
    · rintro ⟨aux_sym_8036, hi⟩
      rcases aux_sym_767 π Z L i with rfl | ⟨j, rfl⟩
      · exact absurd rfl aux_sym_8036
      · exact ⟨j, hi, rfl⟩
  have h1 := Finset.card_image_of_injective (schemeSheafFinsetDef π Z L J') (injective_of_scheme_sheaf_lem π Z L)
  rw [h_step_5657, Finset.card_erase_of_mem hnew] at h1
  have h2 : 1 ≤ J'.card := Finset.card_pos.2 ⟨_, hnew⟩
  omega

private theorem comap_iff_of_scheme_lem_2 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hq : AlgebraicGeometry.Smooth q)
    (hπ : AuxNs5124 π (sheafListDef_13 T.ideal T.mult T.boundary))
    (i : Fin T.boundary.length) (x' : ↥X') :
    ∃ ε : ℕ, (ε = 0 ∨ ε = 1) ∧
      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
        ((↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ∩
            (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme)) ∧
      aux_sym_9990 ((T.boundary.get i).comap π) x'
        = aux_sym_9990 (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
          + (ε : ℕ∞) *
            aux_sym_9990 (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)) x' := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hq
  have h_step_48323 : T.boundary.get i ∈ T.boundary := by simp
  obtain ⟨U', ε, h_step_30336, h_step_39562, h_step_21890, h_step_34820⟩ :=
    h_step_702.fld_1704 T hT.valid (sheafListDef_13 T.ideal T.mult T.boundary)
      (aux_lem_1751 h_step_702 hT h) (aux_lem_18370 h_step_702 hT h) X' π hπ
      (T.boundary.get i) h_step_48323 x'
  refine ⟨ε, h_step_39562, h_step_21890, ?_⟩
  have : AlgebraicGeometry.Smooth U'.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U'.ι ≫ q) := inferInstance
  have e1 : aux_sym_9990 (((T.boundary.get i).comap π).comap U'.ι) ⟨x', h_step_30336⟩
      = aux_sym_9990 ((T.boundary.get i).comap π) x' :=
    aux_sym_7727 T.base q U'.ι ((T.boundary.get i).comap π) ⟨x', h_step_30336⟩
  have e2 : aux_sym_9990 ((schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι) ⟨x', h_step_30336⟩
      = aux_sym_9990 (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
          (T.boundary.get i)) x' :=
    aux_sym_7727 T.base q U'.ι
      (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary) (T.boundary.get i))
      ⟨x', h_step_30336⟩
  have aux_sym_7858 : aux_sym_9990 ((schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).comap U'.ι)
        ⟨x', h_step_30336⟩
      = aux_sym_9990 (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)) x' :=
    aux_sym_7727 T.base q U'.ι
      (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)) ⟨x', h_step_30336⟩
  have hmul := eq_of_scheme_sheaf_lem_206 T.base (U'.ι ≫ q)
      ((schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
        (T.boundary.get i)).comap U'.ι)
      (((schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
      ⟨x', h_step_30336⟩
  have aux_sym_5406 := eq_of_scheme_sheaf_lem_332 T.base (U'.ι ≫ q)
      ((schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).comap U'.ι) ε
      ⟨x', h_step_30336⟩
  have h4 : aux_sym_9990 (((schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).comap U'.ι)
        ^ ε) ⟨x', h_step_30336⟩
      = (ε : ℕ∞) *
        aux_sym_9990 (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)) x' :=
    aux_sym_5406.trans (congrArg (fun z : ℕ∞ => (ε : ℕ∞) * z) aux_sym_7858)
  calc aux_sym_9990 ((T.boundary.get i).comap π) x'
      = aux_sym_9990 (((T.boundary.get i).comap π).comap U'.ι) ⟨x', h_step_30336⟩ := e1.symm
    _ = aux_sym_9990 ((schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι *
          ((schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).comap U'.ι) ^ ε)
          ⟨x', h_step_30336⟩ := by rw [h_step_34820]
    _ = aux_sym_9990 ((schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
            (T.boundary.get i)).comap U'.ι) ⟨x', h_step_30336⟩
        + aux_sym_9990 (((schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).comap U'.ι)
            ^ ε) ⟨x', h_step_30336⟩ := hmul
    _ = aux_sym_9990 (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
            (T.boundary.get i)) x'
        + (ε : ℕ∞) *
          aux_sym_9990 (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)) x' := by
        rw [e2, h4]

private theorem comap_eq_of_scheme_sheaf_lem_126 {X Y : Scheme.{u}} (f : Y ⟶ X) (l : List X.IdealSheafData) :
    (l.foldr (· * ·) ⊤).comap f = (l.map (fun A => A.comap f)).foldr (· * ·) ⊤ := by
  induction l with
  | nil => simp
  | cons A l ih =>
    simp only [List.foldr_cons, List.map_cons,
      AlgebraicGeometry.Scheme.IdealSheafData.aux_sym_10190, ih]

theorem sum_mem_of_scheme_sheaf_lem (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : AuxNs5124 π (sheafListDef_13 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (sheafListDef_13 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : AuxNs982.AuxNs526 (schemeSheafDef_82 T π q I'))
    {J' : Finset (Fin (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
      T.boundary).length)}
    (hJ' : schemeSheafListDef_36 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary ∈ J')
    {C' : Set ↥X'}
    (hC' : C' ∈ aux_decl_433
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) J')
    (U : T.scheme.Opens)
    (hU : π (of_scheme_sheaf_lem_231 hC').genericPoint ∈ U)
    (a : Fin T.boundary.length → ℕ)
    (h_step_16576 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    {C₀ : Set ↥T.scheme}
    (hC₀ : C₀ ∈ schemeSheafListDef_46 T.ideal T.mult T.boundary)
    (h_step_27533 : π (of_scheme_sheaf_lem_231 hC').genericPoint ∈ C₀) :
    sheafDef_15 I' C' + (T.mult : ℕ∞) =
      ((∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + sheafDef_15 T.ideal C₀ := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have hC'' : C' ∈ aux_decl_433 (schemeSheafDef_82 T π q I').boundary J' := hC'
  have h_step_8495 : ∀ i : Fin (schemeSheafListDef_23 π
      (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary).length,
      ((of_scheme_sheaf_lem_231 hC').genericPoint ∈
        ((schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => iff_of_finset_lem_47 h_step_702 hT' hC'' i
  have h_step_31513 : (of_scheme_sheaf_lem_231 hC').genericPoint ∈
      (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).support := by
    have hx := (h_step_8495 (schemeSheafListDef_36 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)).2 hJ'
    rwa [eq_of_scheme_sheaf_lem_35] at hx
  have h_step_27361 : schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)
      ∈ (schemeSheafDef_82 T π q I').boundary := by
    simp only [of_scheme_sheaf_lem_190]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have h_step_37882 : aux_sym_9990 (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary))
      (of_scheme_sheaf_lem_231 hC').genericPoint = 1 :=
    h_step_702.aux_sym_8383 (schemeSheafDef_82 T π q I') hT'.valid
      (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)) h_step_27361
      (of_scheme_sheaf_lem_231 hC').genericPoint h_step_31513
  have h_step_28666 : aux_sym_9990 ((sheafListDef_13 T.ideal T.mult T.boundary).comap π)
      (of_scheme_sheaf_lem_231 hC').genericPoint = 1 := by
    rw [← comap_eq_of_scheme_sheaf_lem_77]
    exact h_step_37882
  have h3 : aux_sym_9990 (T.ideal.comap π) (of_scheme_sheaf_lem_231 hC').genericPoint
      = (T.mult : ℕ∞) + aux_sym_9990 I' (of_scheme_sheaf_lem_231 hC').genericPoint := by
    rw [← hI', eq_of_scheme_sheaf_lem_206 T.base q, eq_of_scheme_sheaf_lem_332 T.base q, h_step_28666, mul_one]
  have h_step_3931 : ∀ i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary,
      (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme)
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
    intro i hi
    rw [aux_lem_31092 h_step_702 hT h, i_union_eq_of_scheme_sheaf_lem]
    rintro y ⟨C, h_step_27299, h_step_32025⟩
    exact (iff_of_finset_lem_43 h_step_702 hT
      (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary h_step_27299) i).2 hi h_step_32025
  have h_step_2656 : ∀ (i : Fin T.boundary.length) (V : T.scheme.Opens),
      π (of_scheme_sheaf_lem_231 hC').genericPoint ∈ V →
      ((↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme)
          ∩ (V : Set ↥T.scheme)) ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) →
      i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary := by
    intro i V h_step_31131 h_step_3844
    have h_step_13390 : C₀ ∈ aux_decl_433 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
      subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary hC₀
    have h_step_12249 : IsIrreducible C₀ := of_scheme_sheaf_lem_231 h_step_13390
    have h_step_8230 : C₀ ⊆ (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
      rw [aux_lem_31092 h_step_702 hT h, i_union_eq_of_scheme_sheaf_lem]
      intro y hy
      exact ⟨C₀, hC₀, hy⟩
    have hclosed : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      (T.boundary.get i).support.2
    have aux_sym_446 : closure (C₀ ∩ (V : Set ↥T.scheme))
        ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) :=
      closure_minimal (fun z hz => h_step_3844 ⟨h_step_8230 hz.1, hz.2⟩) hclosed
    have h_step_45345 : C₀ ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) := by
      intro y hy
      refine aux_sym_446 ?_
      rw [mem_closure_iff]
      intro W hW h_step_4077
      obtain ⟨z, hzC, h_step_52143, hzV⟩ :=
        h_step_12249.2 W (V : Set ↥T.scheme) hW V.isOpen ⟨y, hy, h_step_4077⟩
          ⟨π (of_scheme_sheaf_lem_231 hC').genericPoint, h_step_27533, h_step_31131⟩
      exact ⟨z, h_step_52143, hzC, hzV⟩
    exact (iff_of_finset_lem_43 h_step_702 hT h_step_13390 i).1 h_step_45345
  have h_step_15269 : (of_scheme_sheaf_lem_231 hC').genericPoint ∈ π ⁻¹ᵁ U := hU
  have h_step_6751 : ∀ A : T.scheme.IdealSheafData,
      (A.comap U.ι).comap (π ∣_ U) = (A.comap π).comap (π ⁻¹ᵁ U).ι := by
    intro A
    have h1 : A.comap ((π ∣_ U) ≫ U.ι) = A.comap ((π ⁻¹ᵁ U).ι ≫ π) := by
      rw [morphismRestrict_ι]
    simpa only [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp] using h1
  have h_step_38947 : (T.ideal.comap π).comap (π ⁻¹ᵁ U).ι
      = (List.ofFn fun i : Fin T.boundary.length =>
          ((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i).foldr (· * ·) ⊤ := by
    rw [← h_step_6751 T.ideal, h_step_16576, comap_eq_of_scheme_sheaf_lem_126]
    congr 1
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_sheaf_lem_2, h_step_6751]
  have : AlgebraicGeometry.Smooth (π ⁻¹ᵁ U).ι := inferInstance
  have : AlgebraicGeometry.Smooth ((π ⁻¹ᵁ U).ι ≫ q) := inferInstance
  have e0 : aux_sym_9990 ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩
      = aux_sym_9990 (T.ideal.comap π) (of_scheme_sheaf_lem_231 hC').genericPoint :=
    aux_sym_7727 T.base q (π ⁻¹ᵁ U).ι (T.ideal.comap π)
      ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩
  have h_step_21619 : ∀ i : Fin T.boundary.length,
      aux_sym_9990 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι)
          ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩
        = aux_sym_9990 ((T.boundary.get i).comap π)
            (of_scheme_sheaf_lem_231 hC').genericPoint :=
    fun i => aux_sym_7727 T.base q (π ⁻¹ᵁ U).ι ((T.boundary.get i).comap π)
      ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩
  have e2 : aux_sym_9990 ((T.ideal.comap π).comap (π ⁻¹ᵁ U).ι)
      ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩
      = ∑ i : Fin T.boundary.length,
          aux_sym_9990 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
            ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩ := by
    rw [h_step_38947, sum_eq_of_scheme_sheaf_lem T.base ((π ⁻¹ᵁ U).ι ≫ q)
      ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have aux_sym_7858 : ∀ i : Fin T.boundary.length,
      aux_sym_9990 (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι ^ a i)
          ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩
        = (a i : ℕ∞) * aux_sym_9990 ((T.boundary.get i).comap π)
            (of_scheme_sheaf_lem_231 hC').genericPoint := by
    intro i
    have hp := eq_of_scheme_sheaf_lem_332 T.base ((π ⁻¹ᵁ U).ι ≫ q)
      (((T.boundary.get i).comap π).comap (π ⁻¹ᵁ U).ι) (a i)
      ⟨(of_scheme_sheaf_lem_231 hC').genericPoint, h_step_15269⟩
    exact hp.trans (congrArg (fun z : ℕ∞ => (a i : ℕ∞) * z) (h_step_21619 i))
  have h1 : aux_sym_9990 (T.ideal.comap π) (of_scheme_sheaf_lem_231 hC').genericPoint
      = ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
          aux_sym_9990 ((T.boundary.get i).comap π)
            (of_scheme_sheaf_lem_231 hC').genericPoint := by
    rw [← e0, e2]
    exact Finset.sum_congr rfl fun i _ => aux_sym_7858 i
  have h_step_36207 : ∀ i : Fin T.boundary.length,
      aux_sym_9990 ((T.boundary.get i).comap π)
          (of_scheme_sheaf_lem_231 hC').genericPoint
        = (((if schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary then 1 else 0) : ℕ) : ℕ∞) := by
    intro i
    obtain ⟨ε, h_step_39562, h_step_21890, h_step_34820⟩ :=
      comap_iff_of_scheme_lem_2 h_step_702 hT h π q hT'.valid.smooth hπ i
        (of_scheme_sheaf_lem_231 hC').genericPoint
    have h_step_11896 : schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
        (T.boundary.get i) ∈ (schemeSheafDef_82 T π q I').boundary := by
      simp only [of_scheme_sheaf_lem_190]
      exact List.mem_append_left _
        (List.mem_map_of_mem
          (f := schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)) (by simp))
    have hstrict : aux_sym_9990 (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
          (T.boundary.get i)) (of_scheme_sheaf_lem_231 hC').genericPoint
        = ((if schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0 : ℕ) : ℕ∞) := by
      by_cases hi : schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
      · have hmem := (h_step_8495
          (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i)).2 hi
        rw [eq_of_scheme_sheaf_lem_174] at hmem
        have aux_sym_3753 : aux_sym_9990 (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
            (T.boundary.get i)) (of_scheme_sheaf_lem_231 hC').genericPoint = 1 :=
          h_step_702.aux_sym_8383 (schemeSheafDef_82 T π q I') hT'.valid _ h_step_11896 _ hmem
        rw [aux_sym_3753]
        simp [hi]
      · have hnot : (of_scheme_sheaf_lem_231 hC').genericPoint ∉
            (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
              (T.boundary.get i)).support := by
          intro hc
          refine hi ((h_step_8495
            (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i)).1 ?_)
          rw [eq_of_scheme_sheaf_lem_174]
          exact hc
        rw [(iff_of_sheaf_lem_6 _ _).2 hnot]
        simp [hi]
    have h_step_3598 : ε = (if i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary then 1 else 0) := by
      by_cases hi : i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary
      · rw [if_pos hi]
        exact h_step_21890.2 ⟨⊤, trivial, fun y hy => h_step_3931 i hi hy.1⟩
      · rw [if_neg hi]
        rcases h_step_39562 with h0 | h1
        · exact h0
        · exfalso
          obtain ⟨V, h_step_31131, h_step_3844⟩ := h_step_21890.1 h1
          exact hi (h_step_2656 i V h_step_31131 h_step_3844)
    rw [h_step_34820, hstrict, h_step_37882, mul_one, h_step_3598, Nat.cast_add]
  have hA : ∑ i : Fin T.boundary.length,
      a i * ((if schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
        then 1 else 0 : ℕ))
      = ∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J', a i := by
    simp [schemeSheafFinsetDef, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  have hB : ∑ i : Fin T.boundary.length,
      a i * ((if i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary then 1 else 0 : ℕ))
      = ∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j := by
    simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
  have aux_sym_1276 : ∑ i : Fin T.boundary.length,
      a i * ((if schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
          then 1 else 0)
        + (if i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary then 1 else 0))
      = (∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J', a i)
        + ∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j := by
    calc ∑ i : Fin T.boundary.length,
        a i * ((if schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
            then 1 else 0)
          + (if i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary then 1 else 0))
        = ∑ i : Fin T.boundary.length,
            (a i * (if schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
              + a i * (if i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary then 1 else 0)) :=
          Finset.sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i : Fin T.boundary.length,
            a i * (if schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0))
          + ∑ i : Fin T.boundary.length,
            a i * (if i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary then 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J', a i)
          + ∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j := by rw [hA, hB]
  have h_step_1366 : sheafDef_15 T.ideal C₀
      = ((∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) :=
    sum_eq_of_finset_list_lem_2 h_step_702 hT
      (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary hC₀) h_step_27533 U hU a h_step_16576
  have h_step_42795 : ∑ i : Fin T.boundary.length, (a i : ℕ∞) *
        aux_sym_9990 ((T.boundary.get i).comap π)
          (of_scheme_sheaf_lem_231 hC').genericPoint
      = ((∑ i : Fin T.boundary.length,
          a i * ((if schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary i ∈ J'
              then 1 else 0)
            + (if i ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary then 1 else 0)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_step_36207 i, Nat.cast_mul]
  have key : (T.mult : ℕ∞) + aux_sym_9990 I' (of_scheme_sheaf_lem_231 hC').genericPoint
      = ((∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J', a i : ℕ) : ℕ∞)
        + ((∑ j ∈ sheafFinsetListDef_2 T.ideal T.mult T.boundary, a j : ℕ) : ℕ∞) := by
    rw [← h3, h1, h_step_42795, aux_sym_1276, Nat.cast_add]
  rw [eq_of_scheme_sheaf_lem_327 I' hC', h_step_1366,
    add_comm (aux_sym_9990 I' (of_scheme_sheaf_lem_231 hC').genericPoint) ((T.mult : ℕ∞))]
  exact key

private theorem of_scheme_sheaf_lem_144 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : AuxNs5124 π (sheafListDef_13 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (sheafListDef_13 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : AuxNs982.AuxNs526 (schemeSheafDef_82 T π q I'))
    (hr : sheafFinsetListDef_4 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
      = sheafFinsetListDef_4 T.ideal T.mult T.boundary)
    (aux_sym_6589 : auxDef_4097 I' T.mult
             (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
      = auxDef_4097 T.ideal T.mult T.boundary)
    {J' : Finset (Fin (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
      T.boundary).length)}
    {C' : Set ↥X'}
    (h_step_30 : sheafFinsetCardDef_4 I' T.mult
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
      (sheafFinsetListDef_4 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)) J' C')
    (h_step_52585 : sheafDef_15 I' C'
      = auxDef_4097 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)) :
    schemeSheafListDef_36 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary ∉ J' := by
  classical
  intro hnew
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have h_step_55538 : C' ∈ aux_decl_433
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) J' := by
    have hc := h_step_30
    unfold sheafFinsetCardDef_4 at hc
    tauto
  have hC'' : C' ∈ aux_decl_433 (schemeSheafDef_82 T π q I').boundary J' := h_step_55538
  have h_step_8495 : ∀ i : Fin (schemeSheafListDef_23 π
      (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary).length,
      ((of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
        ((schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary)
          T.boundary).get i).support) ↔ i ∈ J' :=
    fun i => iff_of_finset_lem_47 h_step_702 hT' hC'' i
  have h_step_31513 : (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
      (schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).support := by
    have hx := (h_step_8495 (schemeSheafListDef_36 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)).2 hnew
    rwa [eq_of_scheme_sheaf_lem_35] at hx
  have h_step_12919 : (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
      ((sheafListDef_13 T.ideal T.mult T.boundary).comap π).support := by
    rw [← comap_eq_of_scheme_sheaf_lem_77]
    exact h_step_31513
  have h_step_25485 : π (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
      (sheafListDef_13 T.ideal T.mult T.boundary).support :=
    (AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).mp h_step_12919
  have h_step_38348 : π (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
      (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := h_step_25485
  have hcos : π (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
      aux_sym_2398 T.ideal T.mult := aux_subset_lem_113 h_step_702 hT h h_step_38348
  obtain ⟨U, hU, a, h_step_16576⟩ := hT.fld_2710 _ hcos
  have h_step_32006 : π (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
      sheafListIUnionDef T.ideal T.mult T.boundary := by
    rw [← aux_lem_31092 h_step_702 hT h]
    exact h_step_38348
  rw [i_union_eq_of_scheme_sheaf_lem] at h_step_32006
  obtain ⟨C₀, hC₀, h_step_27533⟩ := Set.mem_sUnion.1 h_step_32006
  have h_step_24551 := sum_mem_of_scheme_sheaf_lem h_step_702 hT h π q hπ I' hI' hT'
    hnew h_step_55538 U hU a h_step_16576 hC₀ h_step_27533
  have aux_sym_10642 : sheafDef_15 T.ideal C₀ = auxDef_4097 T.ideal T.mult T.boundary :=
    ((iff_of_scheme_sheaf_lem_9 T.ideal T.mult T.boundary C₀).1 hC₀).2
  have hvU : sheafDef_15 I' C' = auxDef_4097 T.ideal T.mult T.boundary := by rw [h_step_52585, aux_sym_6589]
  rw [hvU, aux_sym_10642] at h_step_24551
  have h_step_51978 : auxDef_4097 T.ideal T.mult T.boundary < ⊤ := (finset_le_lem_14 h_step_702 hT h).2.2.2
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt h_step_51978)
  rw [← hN] at h_step_24551
  have h_step_40987 : N + T.mult
      = (∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J', a i) + N := by
    exact_mod_cast h_step_24551
  have h_step_28057 : (∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J', a i)
      = T.mult := by omega
  have h_step_8699 : 1 ≤ T.mult := hT.valid.one_le_mult
  have h_step_43623 :
      1 ≤ (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card := by
    rcases Finset.eq_empty_or_nonempty
        (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J') with he | aux_sym_8036
    · exfalso
      rw [he, Finset.sum_empty] at h_step_28057
      omega
    · exact Finset.card_pos.2 aux_sym_8036
  have aux_sym_2075 : ∀ j ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J',
      π (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    have hj' : schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary j ∈ J' :=
      (iff_of_scheme_sheaf_lem_6 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J' j).1 hj
    have hmem := (h_step_8495
      (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary j)).2 hj'
    rw [eq_of_scheme_sheaf_lem_174] at hmem
    obtain ⟨ε, h_step_39562, h_step_21890, h_step_34820⟩ :=
      comap_iff_of_scheme_lem_2 h_step_702 hT h π q hT'.valid.smooth hπ j
        (of_scheme_sheaf_lem_231 h_step_55538).genericPoint
    have h1 : (1 : ℕ∞) ≤ aux_sym_9990 (schemeSheafDef_9 π (sheafListDef_13 T.ideal T.mult T.boundary)
        (T.boundary.get j)) (of_scheme_sheaf_lem_231 h_step_55538).genericPoint :=
      (iff_of_sheaf_lem_11 _ _).2 hmem
    have h2 : (1 : ℕ∞) ≤ aux_sym_9990 ((T.boundary.get j).comap π)
        (of_scheme_sheaf_lem_231 h_step_55538).genericPoint := by
      rw [h_step_34820]
      exact le_trans h1 le_self_add
    have h3 : (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
        ((T.boundary.get j).comap π).support :=
      (iff_of_sheaf_lem_11 _ _).1 h2
    exact (AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).mp h3
  have hsupp : π (of_scheme_sheaf_lem_231 h_step_55538).genericPoint ∈
      (sheafFinsetListDef T.boundary
        (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J')).support :=
    mem_of_scheme_sheaf_lem_33 T.boundary
      (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J') _ aux_sym_2075
  obtain ⟨C₁, h_step_5331, h_step_21594⟩ := mem_of_scheme_lem_15
    (↑(sheafFinsetListDef T.boundary
      (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J')).support :
        Set ↥T.scheme) _ hsupp
  have hC₁ : C₁ ∈ aux_decl_433 T.boundary
      (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J') :=
    (iff_of_scheme_sheaf_lem_5 _ _ _).2 h_step_21594
  have h_step_2524 : sheafDef_15 T.ideal C₁
      = ((∑ i ∈ schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J',
          a i : ℕ) : ℕ∞) :=
    sum_eq_of_finset_list_lem_2 h_step_702 hT hC₁ h_step_5331 U hU a h_step_16576
  have h_step_32361 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary
      (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card
      (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J') C₁ := by
    unfold sheafFinsetCardDef_4
    refine ⟨rfl, hC₁, ?_⟩
    rw [h_step_2524, h_step_28057]
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      sheafFinsetCardDef_4 T.ideal T.mult T.boundary r J C :=
    ⟨_, h_step_43623, _, _, h_step_32361⟩
  have hle := (finset_le_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary hex).2.2 _ h_step_43623 _ _ h_step_32361
  have h_step_31267 : J'.card = sheafFinsetListDef_4 I' T.mult
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) := by
    have hc := h_step_30
    unfold sheafFinsetCardDef_4 at hc
    exact hc.1
  have h_step_7409 : (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J').card + 1
      = J'.card :=
    card_eq_of_scheme_sheaf_lem_5 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary J' hnew
  rw [hr] at h_step_31267
  omega

theorem lt_of_scheme_sheaf_lem_9 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    {X' : Scheme.{u}} (π : X' ⟶ T.scheme) (q : X' ⟶ Spec (CommRingCat.of T.base))
    (hπ : AuxNs5124 π (sheafListDef_13 T.ideal T.mult T.boundary))
    (I' : X'.IdealSheafData)
    (hI' : (sheafListDef_13 T.ideal T.mult T.boundary).comap π ^ T.mult * I' =
      T.ideal.comap π)
    (hT' : AuxNs982.AuxNs526 (schemeSheafDef_82 T π q I'))
    (_h' : sheafFinsetListDef_4 I' T.mult
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) ≠ 0)
    (hr : sheafFinsetListDef_4 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
      = sheafFinsetListDef_4 T.ideal T.mult T.boundary)
    (aux_sym_6589 : auxDef_4097 I' T.mult
             (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
      = auxDef_4097 T.ideal T.mult T.boundary) :
    (schemeSheafFinsetDef_6 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)).ncard
      < (schemeSheafFinsetDef_6 T.ideal T.mult T.boundary).ncard := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth q := hT'.valid.smooth
  have h_step_2863 : (schemeSheafFinsetDef_6 T.ideal T.mult T.boundary).Finite :=
    aux_lem_24821 h_step_702 hT
  have h_step_6270 := (finset_list_lt_lem h_step_702 hT h).1
  unfold auxDef_13083 at h_step_6270
  obtain ⟨C₀, h_step_51261, h_step_23523⟩ := h_step_6270
  have h_step_6923 : C₀ ∈ schemeSheafListDef_46 T.ideal T.mult T.boundary :=
    (iff_of_scheme_sheaf_lem_9 T.ideal T.mult T.boundary C₀).2 ⟨h_step_51261, h_step_23523⟩
  have hp₀ : (sheafFinsetListDef_2 T.ideal T.mult T.boundary, C₀)
      ∈ schemeSheafFinsetDef_6 T.ideal T.mult T.boundary :=
    (iff_of_scheme_sheaf_lem_4 T.ideal T.mult T.boundary _).2 ⟨h_step_51261, h_step_23523⟩
  have hπ' : AuxNs5124 π (schemeSheafFinsetDef_4 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
      (schemeSheafListDef_46 T.ideal T.mult T.boundary)
      (i_union_lem_6 h_step_702 hT)) := by
    rw [← aux_lem_17968 h_step_702 hT h]
    exact hπ
  have htc := h_step_702.fld_1489 T hT.valid
    (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
    (schemeSheafListDef_46 T.ideal T.mult T.boundary)
    (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary)
    (i_union_lem_6 h_step_702 hT) X' π hπ'
  rw [← aux_lem_17968 h_step_702 hT h] at htc
  have h_step_2030 : ∀ p ∈ schemeSheafFinsetDef_6 I' T.mult
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary),
      ((schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)) ∈ schemeSheafFinsetDef_6 T.ideal T.mult T.boundary) ∧
        closure (⇑π '' p.2) ∉ schemeSheafListDef_46 T.ideal T.mult T.boundary ∧
        schemeSheafListDef_36 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary ∉ p.1 ∧
        p.2 = closure ((⇑π ⁻¹' closure (⇑π '' p.2)) \
          (↑(schemeSheafComapDef_21 π (sheafListDef_13 T.ideal T.mult T.boundary)).support :
            Set ↥X')) := by
    intro p hp
    obtain ⟨h_step_30, h_step_52585⟩ := (iff_of_scheme_sheaf_lem_4 I' T.mult
      (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) p).1 hp
    have hnew := of_scheme_sheaf_lem_144 h_step_702 hT h π q hπ I' hI' hT' hr aux_sym_6589
      h_step_30 h_step_52585
    have h_step_55538 : p.2 ∈ aux_decl_433
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary) p.1 := by
      have hc := h_step_30
      unfold sheafFinsetCardDef_4 at hc
      tauto
    have h_step_5178 : p.2 ∈ aux_decl_433
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)
        ((schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1).image
          (schemeSheafListDef_12 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)) := by
      rw [eq_of_scheme_sheaf_lem_220 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1
        hnew]
      exact h_step_55538
    have hgen : IsGenericPoint (of_scheme_sheaf_lem_231 h_step_5178).genericPoint p.2 :=
      of_scheme_sheaf_lem_95 h_step_5178
    obtain ⟨hoff, C, hC, h_step_16600, h_step_39595, hlast⟩ :=
      htc (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1) p.2 h_step_5178 _ hgen
    have h_step_40295 : IsIrreducible C := of_scheme_sheaf_lem_231 hC
    have h_step_42087 : IsClosed C := of_scheme_sheaf_lem_24 hC
    have h_step_46846 : IsGenericPoint h_step_40295.genericPoint C :=
      of_scheme_sheaf_lem_95 hC
    have h_step_53418 : π (of_scheme_sheaf_lem_231 h_step_5178).genericPoint = h_step_40295.genericPoint :=
      hlast _ h_step_46846
    have h_step_47352 : closure (⇑π '' p.2) = C := by
      rw [aux_lem_20380 (f := ⇑π) π.continuous hgen, h_step_53418, h_step_46846]
    have h_step_40751 : IsIrreducible (⇑π '' p.2) :=
      (of_scheme_sheaf_lem_231 h_step_5178).image _ π.continuous.continuousOn
    have h_step_8237 : closure (⇑π '' p.2) = closure C := by
      rw [h_step_47352, h_step_42087.closure_eq]
    have h_step_1728 : sheafDef_15 I' p.2 = sheafDef_15 T.ideal C := by
      have h1 := eq_of_scheme_sheaf_lem_90 h_step_702 hT h π hπ I' hI' h_step_5178 hoff
      rw [h1]
      exact eq_of_scheme_sheaf_lem_184 T.ideal h_step_40751 h_step_40295 h_step_8237
    have h_step_27376 : sheafDef_15 T.ideal C = auxDef_4097 T.ideal T.mult T.boundary := by
      rw [← h_step_1728, h_step_52585, aux_sym_6589]
    refine ⟨?_, ?_, hnew, ?_⟩
    · refine (iff_of_scheme_sheaf_lem_4 T.ideal T.mult T.boundary _).2 ⟨?_, ?_⟩
      · unfold sheafFinsetCardDef_4
        refine ⟨?_, ?_, ?_⟩
        · rw [card_eq_of_scheme_sheaf_lem_3 π (sheafListDef_13 T.ideal T.mult T.boundary)
            T.boundary p.1 hnew]
          have hc := h_step_30
          unfold sheafFinsetCardDef_4 at hc
          rw [hc.1]
          exact hr
        · rw [h_step_47352]
          exact hC
        · rw [h_step_47352, h_step_27376]
          exact (finset_le_lem_14 h_step_702 hT h).2.2.1
      · rw [h_step_47352, h_step_27376]
    · rw [h_step_47352]
      exact h_step_16600
    · rw [h_step_47352]
      exact h_step_39595
  have hinj : Set.InjOn
      (fun p : Finset (Fin (schemeSheafListDef_23 π
          (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2)))
      (schemeSheafFinsetDef_6 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)) := by
    intro p hp p' hp' heq
    obtain ⟨-, -, hnew1, h_step_9014⟩ := h_step_2030 p hp
    obtain ⟨-, -, hnew2, h_step_33615⟩ := h_step_2030 p' hp'
    have aux_sym_5952 : schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1
        = schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p'.1 :=
      congrArg Prod.fst heq
    have hC : closure (⇑π '' p.2) = closure (⇑π '' p'.2) := congrArg Prod.snd heq
    have hfst : p.1 = p'.1 := by
      rw [← eq_of_scheme_sheaf_lem_220 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1
          hnew1,
        ← eq_of_scheme_sheaf_lem_220 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p'.1
          hnew2,
        aux_sym_5952]
    have hsnd : p.2 = p'.2 := by
      rw [h_step_9014, hC]
      exact h_step_33615.symm
    exact Prod.ext hfst hsnd
  have h_step_5657 : (fun p : Finset (Fin (schemeSheafListDef_23 π
        (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (schemeSheafFinsetDef_6 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))
      ⊆ schemeSheafFinsetDef_6 T.ideal T.mult T.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    exact (h_step_2030 p hp).1
  have h_step_56086 : (sheafFinsetListDef_2 T.ideal T.mult T.boundary, C₀) ∉
      (fun p : Finset (Fin (schemeSheafListDef_23 π
          (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
        (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1,
          closure (⇑π '' p.2))) ''
      (schemeSheafFinsetDef_6 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary)) := by
    rintro ⟨p, hp, heq⟩
    have hsnd : closure (⇑π '' p.2) = C₀ := congrArg Prod.snd heq
    refine (h_step_2030 p hp).2.1 ?_
    rw [hsnd]
    exact h_step_6923
  have hss : (fun p : Finset (Fin (schemeSheafListDef_23 π
        (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary).length) × Set ↥X' =>
      (schemeSheafFinsetDef π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary p.1,
        closure (⇑π '' p.2))) ''
      (schemeSheafFinsetDef_6 I' T.mult
        (schemeSheafListDef_23 π (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary))
      ⊂ schemeSheafFinsetDef_6 T.ideal T.mult T.boundary := by
    refine Set.ssubset_iff_subset_ne.2 ⟨h_step_5657, ?_⟩
    intro h_step_12015
    apply h_step_56086
    rw [h_step_12015]
    exact hp₀
  have hlt := Set.ncard_lt_ncard hss h_step_2863
  rwa [Set.InjOn.ncard_image hinj] at hlt

end AuxNs6572

end
