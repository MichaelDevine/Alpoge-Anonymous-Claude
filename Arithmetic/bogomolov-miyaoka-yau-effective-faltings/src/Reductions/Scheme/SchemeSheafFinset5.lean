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

theorem of_scheme_sheaf_lem_24 {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ aux_decl_433 L J) : IsClosed C := by
  have h : AuxNs1347 C (↑(sheafFinsetListDef L J).support : Set ↥Y) :=
    (iff_of_scheme_sheaf_lem_5 L J C).1 hC
  have hclosed : IsClosed (↑(sheafFinsetListDef L J).support : Set ↥Y) :=
    (sheafFinsetListDef L J).support.2
  have aux_sym_446 : closure C = C :=
    h.2.2 (closure C) h.1.closure subset_closure (closure_minimal h.2.1 hclosed)
  exact isClosed_of_closure_subset aux_sym_446.subset

theorem of_scheme_sheaf_lem_231 {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ aux_decl_433 L J) : IsIrreducible C := by
  have h : AuxNs1347 C (↑(sheafFinsetListDef L J).support : Set ↥Y) :=
    (iff_of_scheme_sheaf_lem_5 L J C).1 hC
  exact h.1

theorem of_scheme_sheaf_lem_95 {Y : Scheme.{u}}
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ aux_decl_433 L J) :
    IsGenericPoint (of_scheme_sheaf_lem_231 hC).genericPoint C := by
  have aux_sym_446 : closure C = C := (of_scheme_sheaf_lem_24 hC).closure_eq
  have h : closure {(of_scheme_sheaf_lem_231 hC).genericPoint} = closure C := by
    simp
  exact h.trans aux_sym_446

theorem eq_of_scheme_sheaf_lem_327 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} {C : Set ↥Y}
    (hC : C ∈ aux_decl_433 L J) :
    sheafDef_15 I C = aux_sym_9990 I (of_scheme_sheaf_lem_231 hC).genericPoint := by
  unfold sheafDef_15
  exact dif_pos (of_scheme_sheaf_lem_231 hC)

theorem eq_of_scheme_sheaf_lem_37 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {C : Set ↥Y} (h : IsIrreducible C) : sheafDef_15 I C = aux_sym_9990 I h.genericPoint := by
  unfold sheafDef_15
  exact dif_pos h

theorem eq_of_scheme_sheaf_lem_184 {Y : Scheme.{u}} (I : Y.IdealSheafData) {S : Set ↥Y}
    (hS : IsIrreducible S) {C : Set ↥Y} (hC : IsIrreducible C)
    (aux_sym_446 : closure S = closure C) : sheafDef_15 I S = sheafDef_15 I C := by
  rw [eq_of_scheme_sheaf_lem_37 I hS, eq_of_scheme_sheaf_lem_37 I hC]
  have e1 : closure ({hS.genericPoint} : Set ↥Y) = closure S := by simp
  have e2 : closure ({hC.genericPoint} : Set ↥Y) = closure C := by simp
  have h1 : closure ({hS.genericPoint} : Set ↥Y) = closure ({hC.genericPoint} : Set ↥Y) := by
    rw [e1, e2, aux_sym_446]
  rw [(inseparable_iff_closure_eq.mpr h1).eq]

private theorem sheaf_mem_of_scheme_lem {Y : Scheme.{u}} (x : ↥Y) :
    x ∈ (⊥ : Y.IdealSheafData).support := by
  rw [local_ring_iff_of_sheaf_lem, sheaf_eq_lem_7]
  exact bot_le

private theorem mem_of_scheme_sheaf_lem_7 {Y : Scheme.{u}} {I J : Y.IdealSheafData} {x : ↥Y}
    (hI : x ∈ I.support) (aux_sym_5952 : x ∈ J.support) : x ∈ (I ⊔ J).support := by
  rw [local_ring_iff_of_sheaf_lem] at hI aux_sym_5952 ⊢
  rw [eq_of_sheaf_lem_57]
  exact sup_le hI aux_sym_5952

private theorem mem_of_scheme_sheaf_lem_22 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (x : ↥Y) (S : Finset (Fin L.length)) (hx : ∀ j ∈ S, x ∈ (L.get j).support) :
    x ∈ (S.sup fun j => L.get j).support := by
  revert hx
  refine Finset.induction_on S ?_ ?_
  · intro _
    rw [Finset.sup_empty]
    exact sheaf_mem_of_scheme_lem x
  · intro a s ha ih hS
    rw [Finset.sup_insert]
    exact mem_of_scheme_sheaf_lem_7 (hS a (Finset.mem_insert_self a s))
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))

theorem mem_of_scheme_sheaf_lem_33 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (x : ↥Y) (hx : ∀ j ∈ J, x ∈ (L.get j).support) :
    x ∈ (sheafFinsetListDef L J).support := by
  have he : sheafFinsetListDef L J = J.sup fun j => L.get j :=
    (i_sup_eq_of_sheaf_finset_lem L J).trans (Finset.sup_eq_iSup J fun j => L.get j).symm
  rw [he]
  exact mem_of_scheme_sheaf_lem_22 L x J hx

theorem iff_of_finset_lem_43 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ aux_decl_433 T.boundary J) (i : Fin T.boundary.length) :
    C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J :=
  h_step_702.aux_sym_3488 T hT.valid J C hC i

theorem iff_of_finset_lem_47 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ aux_decl_433 T.boundary J) (i : Fin T.boundary.length) :
    (of_scheme_sheaf_lem_231 hC).genericPoint ∈ (T.boundary.get i).support ↔ i ∈ J := by
  have hgen : closure {(of_scheme_sheaf_lem_231 hC).genericPoint} = C :=
    of_scheme_sheaf_lem_95 hC
  have hsub := iff_of_finset_lem_43 h_step_702 hT hC i
  have aux_sym_446 : IsClosed (↑(T.boundary.get i).support : Set ↥T.scheme) :=
    (T.boundary.get i).support.2
  constructor
  · intro hx
    refine hsub.1 ?_
    have hx' : ({(of_scheme_sheaf_lem_231 hC).genericPoint} : Set ↥T.scheme) ⊆
        (↑(T.boundary.get i).support : Set ↥T.scheme) := Set.singleton_subset_iff.2 hx
    have h_step_42467 := aux_sym_446.closure_subset_iff.2 hx'
    rwa [hgen] at h_step_42467
  · intro hi
    have hmem : (of_scheme_sheaf_lem_231 hC).genericPoint ∈
        closure ({(of_scheme_sheaf_lem_231 hC).genericPoint} : Set ↥T.scheme) :=
      subset_closure rfl
    rw [hgen] at hmem
    exact hsub.2 hi hmem

theorem subset_of_finset_lem_12 {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (hC : C ∈ aux_decl_433 T.boundary J) (c : ℕ) (hc : (c : ℕ∞) ≤ sheafDef_15 T.ideal C) :
    C ⊆ aux_sym_2398 T.ideal c := by
  have : CharZero T.base := hT.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.smooth
  have hmem : (of_scheme_sheaf_lem_231 hC).genericPoint ∈ aux_sym_2398 T.ideal c := by
    rw [iff_of_sheaf_lem_16, ← eq_of_scheme_sheaf_lem_327 T.ideal hC]
    exact hc
  have hclosed : IsClosed (aux_sym_2398 T.ideal c) :=
    of_scheme_sheaf_lem_9 T.base T.aux_sym_535 T.ideal c
  have h2 : closure ({(of_scheme_sheaf_lem_231 hC).genericPoint} : Set ↥T.scheme) = C :=
    of_scheme_sheaf_lem_95 hC
  have hsub :
      closure ({(of_scheme_sheaf_lem_231 hC).genericPoint} : Set ↥T.scheme) ⊆
        aux_sym_2398 T.ideal c :=
    closure_minimal (Set.singleton_subset_iff.2 hmem) hclosed
  rw [← h2]
  exact hsub

def aux_sym_7022 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y) :
    Finset (Fin L.length) :=
  @Finset.filter _ (fun j => x ∈ (L.get j).support) (Classical.decPred _) Finset.univ

theorem iff_of_scheme_sheaf_lem_32 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (x : ↥Y)
    (j : Fin L.length) : j ∈ aux_sym_7022 L x ↔ x ∈ (L.get j).support := by
  simp [aux_sym_7022]

theorem sum_eq_of_scheme_sheaf_lem (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (x : ↥X) (L : List X.IdealSheafData) :
    aux_sym_9990 (L.foldr (· * ·) ⊤) x = (L.map (fun I => aux_sym_9990 I x)).sum := by
  induction L with
  | nil => simp [sheaf_eq_zero_lem]
  | cons I L ih => simp [eq_of_scheme_sheaf_lem_206 k p, ih]

theorem indicator_sum_of_list_lem (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) (U : T.scheme.Opens)
    (a : Fin T.boundary.length → ℕ)
    (h_step_16576 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤)
    (x : ↥T.scheme) (hx : x ∈ U) :
    aux_sym_9990 T.ideal x =
      ∑ j : Fin T.boundary.length,
        (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.valid.smooth
  have : AlgebraicGeometry.Smooth U.ι := inferInstance
  have : AlgebraicGeometry.Smooth (U.ι ≫ T.aux_sym_535) := inferInstance
  have h1 : aux_sym_9990 (T.ideal.comap U.ι) ⟨x, hx⟩ = aux_sym_9990 T.ideal x :=
    aux_sym_7727 T.base T.aux_sym_535 U.ι T.ideal ⟨x, hx⟩
  have h2 : aux_sym_9990 (T.ideal.comap U.ι) ⟨x, hx⟩
      = ∑ i : Fin T.boundary.length,
          aux_sym_9990 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := by
    rw [h_step_16576, sum_eq_of_scheme_sheaf_lem T.base (U.ι ≫ T.aux_sym_535) ⟨x, hx⟩]
    simp [List.map_ofFn, List.sum_ofFn]
  have h3 : ∀ i : Fin T.boundary.length,
      aux_sym_9990 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩
        = (a i : ℕ∞) *
            (↑(T.boundary.get i).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x := by
    intro i
    have h_step_51883 : T.boundary.get i ∈ T.boundary := by simp
    have hcomap : aux_sym_9990 ((T.boundary.get i).comap U.ι) ⟨x, hx⟩
        = aux_sym_9990 (T.boundary.get i) x :=
      aux_sym_7727 T.base T.aux_sym_535 U.ι (T.boundary.get i) ⟨x, hx⟩
    rw [eq_of_scheme_sheaf_lem_332 T.base (U.ι ≫ T.aux_sym_535) ((T.boundary.get i).comap U.ι) (a i) ⟨x, hx⟩,
      hcomap]
    by_cases hmem : x ∈ (T.boundary.get i).support
    · have h_step_10179 : x ∈ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [h_step_702.aux_sym_8383 T hT.valid (T.boundary.get i) h_step_51883 x hmem,
        Set.indicator_of_mem h_step_10179]
    · have h_step_10179 : x ∉ (↑(T.boundary.get i).support : Set ↥T.scheme) := hmem
      rw [(iff_of_sheaf_lem_6 (T.boundary.get i) x).2 hmem,
        Set.indicator_apply, if_neg h_step_10179]
  calc aux_sym_9990 T.ideal x = aux_sym_9990 (T.ideal.comap U.ι) ⟨x, hx⟩ := h1.symm
    _ = ∑ i : Fin T.boundary.length,
          aux_sym_9990 ((T.boundary.get i).comap U.ι ^ a i) ⟨x, hx⟩ := h2
    _ = ∑ j : Fin T.boundary.length,
          (a j : ℕ∞) *
            (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x :=
        Finset.sum_congr rfl fun i _ => h3 i

private theorem indicator_eq_zero_lem {α : Type u} (s : Set α) (x : α) (h : x ∉ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 0 := by
  simp [Set.indicator, h]

private theorem indicator_eq_lem_3 {α : Type u} (s : Set α) (x : α) (h : x ∈ s) :
    s.indicator (fun _ => (1 : ℕ∞)) x = 1 := by
  simp [Set.indicator, h]

theorem sum_eq_of_finset_list_lem_2 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) {J : Finset (Fin T.boundary.length)}
    {C : Set ↥T.scheme} (hC : C ∈ aux_decl_433 T.boundary J) {x : ↥T.scheme} (hxC : x ∈ C)
    (U : T.scheme.Opens) (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_step_16576 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    sheafDef_15 T.ideal C = ((∑ j ∈ J, a j : ℕ) : ℕ∞) := by
  have hgen : closure ({(of_scheme_sheaf_lem_231 hC).genericPoint} : Set ↥T.scheme) = C :=
    of_scheme_sheaf_lem_95 hC
  have h_step_26272 : (of_scheme_sheaf_lem_231 hC).genericPoint ∈ U := by
    by_contra hnot
    have h2 : C ⊆ (↑U : Set ↥T.scheme)ᶜ := by
      rw [← hgen]
      exact closure_minimal (Set.singleton_subset_iff.2 hnot)
        (TopologicalSpace.Opens.isOpen U).isClosed_compl
    exact h2 hxC hxU
  obtain ⟨ξ, h_step_26621, h_step_15269, h_step_55180⟩ :
      ∃ ξ : ↥T.scheme, sheafDef_15 T.ideal C = aux_sym_9990 T.ideal ξ ∧ ξ ∈ U ∧
        ∀ j : Fin T.boundary.length, (ξ ∈ (T.boundary.get j).support ↔ j ∈ J) :=
    ⟨(of_scheme_sheaf_lem_231 hC).genericPoint,
      eq_of_scheme_sheaf_lem_327 T.ideal hC, h_step_26272,
      fun j => iff_of_finset_lem_47 h_step_702 hT hC j⟩
  rw [h_step_26621, indicator_sum_of_list_lem h_step_702 hT U a h_step_16576 ξ h_step_15269]
  have aux_sym_6647 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)), j ∉ J →
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ = 0 := by
    intro j _ hj
    have h1 : ξ ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := fun hm => hj ((h_step_55180 j).1 hm)
    rw [indicator_eq_zero_lem _ ξ h1, mul_zero]
  have aux_sym_3753 : ∀ j ∈ J,
      (a j : ℕ∞) *
        (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) ξ
        = (a j : ℕ∞) := by
    intro j hj
    have h1 : ξ ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) := (h_step_55180 j).2 hj
    rw [indicator_eq_lem_3 _ ξ h1, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ J) aux_sym_6647, Finset.sum_congr rfl aux_sym_3753]
  exact (Nat.cast_sum J a).symm

theorem sum_eq_of_list_comap_lem (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) (x : ↥T.scheme) (U : T.scheme.Opens)
    (hxU : x ∈ U) (a : Fin T.boundary.length → ℕ)
    (h_step_16576 : T.ideal.comap U.ι =
      (List.ofFn fun i : Fin T.boundary.length =>
        (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    aux_sym_9990 T.ideal x = ((∑ j ∈ aux_sym_7022 T.boundary x, a j : ℕ) : ℕ∞) := by
  classical
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin T.boundary.length)),
      j ∉ aux_sym_7022 T.boundary x →
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x = 0 := by
    intro j _ hj
    have hx : x ∉ (↑(T.boundary.get j).support : Set ↥T.scheme) := by
      intro hmem
      exact hj ((iff_of_scheme_sheaf_lem_32 T.boundary x j).2 hmem)
    rw [Set.indicator_apply, if_neg hx, mul_zero]
  have h1 : ∀ j ∈ aux_sym_7022 T.boundary x,
      (a j : ℕ∞) *
          (↑(T.boundary.get j).support : Set ↥T.scheme).indicator (fun _ => (1 : ℕ∞)) x
        = (a j : ℕ∞) := by
    intro j hj
    have hx : x ∈ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
      (iff_of_scheme_sheaf_lem_32 T.boundary x j).1 hj
    rw [Set.indicator_apply, if_pos hx]
    exact mul_one _
  rw [indicator_sum_of_list_lem h_step_702 hT U a h_step_16576 x hxU, Nat.cast_sum,
    ← Finset.sum_subset (Finset.subset_univ (aux_sym_7022 T.boundary x)) h2]
  exact Finset.sum_congr rfl h1

private theorem mem_of_scheme_sheaf_lem_13 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ) (J : Finset (Fin L.length)) (C : Set ↥Y)
    (h : sheafFinsetCardDef_4 I m L r J C) : C ∈ aux_decl_433 L J := by
  unfold sheafFinsetCardDef_4 at h
  simp only [iff_of_scheme_sheaf_lem_5] at h ⊢
  tauto

theorem finset_exists_lem_18 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) :
    {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      ∃ r : ℕ, sheafFinsetCardDef_4 T.ideal T.mult T.boundary r p.1 p.2}.Finite := by
  classical
  have hfin : (⋃ J : Finset (Fin T.boundary.length),
      (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme)) ''
        aux_decl_433 T.boundary J).Finite :=
    Set.finite_iUnion fun J =>
      Set.Finite.image
        (fun C : Set ↥T.scheme => ((J, C) : Finset (Fin T.boundary.length) × Set ↥T.scheme))
        (h_step_702.aux_sym_3284 T hT.valid J)
  refine hfin.subset ?_
  rintro ⟨J, C⟩ ⟨r, h_step_30⟩
  have hmem : C ∈ aux_decl_433 T.boundary J :=
    mem_of_scheme_sheaf_lem_13 T.ideal T.mult T.boundary r J C h_step_30
  exact Set.mem_iUnion.2 ⟨J, Set.mem_image_of_mem _ hmem⟩

private theorem aux_lt_lem_1073 {a : ℕ∞} {B : ℕ} (h : a ≤ (B : ℕ∞)) : a < ⊤ :=
  h.trans_lt (ENat.natCast_lt_top B)

theorem lt_of_finset_lem_24 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T) {r : ℕ}
    {J : Finset (Fin T.boundary.length)} {C : Set ↥T.scheme}
    (h_step_30 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary r J C) :
    sheafDef_15 T.ideal C < ⊤ := by
  have hC : C ∈ aux_decl_433 T.boundary J := by
    unfold sheafFinsetCardDef_4 at h_step_30
    tauto
  obtain ⟨B, hB⟩ :=
    h_step_702.fld_2402 T hT.valid T.ideal hT.valid.fld_1223
  rw [eq_of_scheme_sheaf_lem_327 T.ideal hC]
  exact aux_lt_lem_1073 (hB _)

private theorem finset_le_of_scheme_sheaf_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    sheafFinsetListDef_4 I m L =
      sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        sheafFinsetCardDef_4 I m L r J C} := rfl

theorem finset_le_of_scheme_sheaf_lem_2 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData)
    (hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      sheafFinsetCardDef_4 I m L r J C) :
    1 ≤ sheafFinsetListDef_4 I m L ∧
      (∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) J C) ∧
      (∀ r : ℕ, 1 ≤ r → ∀ (J : Finset (Fin L.length)) (C : Set ↥Y),
        sheafFinsetCardDef_4 I m L r J C → sheafFinsetListDef_4 I m L ≤ r) := by
  classical
  have aux_sym_8036 : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      sheafFinsetCardDef_4 I m L r J C}.Nonempty := hex
  have hmem : sheafFinsetListDef_4 I m L ∈ {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      sheafFinsetCardDef_4 I m L r J C} := by
    rw [finset_le_of_scheme_sheaf_lem I m L]
    exact Nat.sInf_mem aux_sym_8036
  obtain ⟨h1, h2⟩ := hmem
  refine ⟨h1, h2, ?_⟩
  intro r hr J C h_step_30
  rw [finset_le_of_scheme_sheaf_lem I m L]
  exact Nat.sInf_le ⟨hr, J, C, h_step_30⟩

theorem finset_iff_of_scheme_sheaf_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    sheafFinsetListDef_4 I m L = 0 ↔
      ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        sheafFinsetCardDef_4 I m L r J C := by
  rw [finset_le_of_scheme_sheaf_lem I m L, Nat.sInf_eq_zero]
  constructor
  · rintro (h0 | hempty) hex
    · obtain ⟨h1, -⟩ := h0
      omega
    · obtain ⟨r, hr⟩ := hex
      have h2 : r ∈ (∅ : Set ℕ) := by
        rw [← hempty]
        exact hr
      exact (Set.mem_empty_iff_false r).mp h2
  · intro aux_sym_8036
    refine Or.inr ?_
    ext r
    constructor
    · intro hr
      exact (aux_sym_8036 ⟨r, hr⟩).elim
    · intro hr
      exact ((Set.mem_empty_iff_false r).mp hr).elim

theorem le_of_scheme_sheaf_lem_38 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : sheafFinsetListDef_4 I m L ≠ 0) : 1 ≤ sheafFinsetListDef_4 I m L :=
  Nat.pos_of_ne_zero h

theorem finset_exists_of_scheme_sheaf_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : sheafFinsetListDef_4 I m L ≠ 0) :
    ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) J C := by
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
      sheafFinsetCardDef_4 I m L r J C := by
    by_contra hc
    exact h ((finset_iff_of_scheme_sheaf_lem I m L).2 hc)
  exact (finset_le_of_scheme_sheaf_lem_2 I m L hex).2.1

private theorem finset_i_sup_of_scheme_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    auxDef_4097 I m L =
      ⨆ J : Finset (Fin L.length), ⨆ C : Set ↥Y,
        ⨆ _ : sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) J C, sheafDef_15 I C :=
  rfl

theorem finset_le_lem_14 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    (∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary) J C ∧
          sheafDef_15 T.ideal C = auxDef_4097 T.ideal T.mult T.boundary) ∧
      (∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary) J C →
          sheafDef_15 T.ideal C ≤ auxDef_4097 T.ideal T.mult T.boundary) ∧
      ((T.mult : ℕ∞) ≤ auxDef_4097 T.ideal T.mult T.boundary) ∧
      auxDef_4097 T.ideal T.mult T.boundary < ⊤ := by
  classical
  obtain ⟨J₁, C₁, h_step_32361⟩ := finset_exists_of_scheme_sheaf_lem T.ideal T.mult T.boundary h
  have hsub : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary) p.1 p.2} ⊆
      {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
        ∃ r : ℕ, sheafFinsetCardDef_4 T.ideal T.mult T.boundary r p.1 p.2} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨sheafFinsetListDef_4 T.ideal T.mult T.boundary, hp⟩
  have hfin : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary)
        p.1 p.2}.Finite :=
    (finset_exists_lem_18 h_step_702 hT).subset hsub
  have aux_sym_8036 : {p : Finset (Fin T.boundary.length) × Set ↥T.scheme |
      sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary)
        p.1 p.2}.Nonempty := ⟨(J₁, C₁), h_step_32361⟩
  obtain ⟨p₀, h_step_27533, h_step_53227⟩ :=
    Set.exists_max_image _
      (fun q : Finset (Fin T.boundary.length) × Set ↥T.scheme => sheafDef_15 T.ideal q.2) hfin aux_sym_8036
  have h_step_51261 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary)
      p₀.1 p₀.2 := h_step_27533
  have h_step_2030 : auxDef_4097 T.ideal T.mult T.boundary = sheafDef_15 T.ideal p₀.2 := by
    rw [finset_i_sup_of_scheme_lem]
    refine le_antisymm ?_ ?_
    · apply iSup_le
      intro J
      apply iSup_le
      intro C
      apply iSup_le
      intro hc
      exact h_step_53227 (J, C) hc
    · exact le_iSup_of_le p₀.1 (le_iSup_of_le p₀.2 (le_iSup_of_le h_step_51261 le_rfl))
  refine ⟨⟨p₀.1, p₀.2, h_step_51261, h_step_2030.symm⟩, ?_, ?_, ?_⟩
  · intro J C hc
    rw [h_step_2030]
    exact h_step_53227 (J, C) hc
  · rw [h_step_2030]
    have hcomp := h_step_51261
    unfold sheafFinsetCardDef_4 at hcomp
    exact hcomp.2.2
  · rw [h_step_2030]
    exact lt_of_finset_lem_24 h_step_702 hT h_step_51261

theorem aux_sym_4372 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : Finset (Fin T.boundary.length), auxDef_13083 T.ideal T.mult T.boundary J := by
  obtain ⟨J, C, h_step_30, h_step_26621⟩ := (finset_le_lem_14 h_step_702 hT h).1
  refine ⟨J, ?_⟩
  unfold auxDef_13083
  exact ⟨C, h_step_30, h_step_26621⟩

private theorem finset_eq_of_scheme_sheaf_lem_3 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    sheafFinsetListDef_3 I m L =
      sSup {c : ℕ | ∃ J : Finset (Fin L.length), auxDef_13083 I m L J ∧ finsetSumDef_132 J = c} := rfl

private theorem card_eq_of_scheme_sheaf_lem_2 {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {m : ℕ} {L : List Y.IdealSheafData} {J : Finset (Fin L.length)} (aux_sym_5952 : auxDef_13083 I m L J) :
    J.card = sheafFinsetListDef_4 I m L := by
  unfold auxDef_13083 at aux_sym_5952
  obtain ⟨C, h_step_30, -⟩ := aux_sym_5952
  unfold sheafFinsetCardDef_4 at h_step_30
  exact h_step_30.1

theorem finset_list_lt_lem (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    auxDef_13083 T.ideal T.mult T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary) ∧
      ∀ J : Finset (Fin T.boundary.length), auxDef_13083 T.ideal T.mult T.boundary J →
        ¬ List.Lex (· < ·) (AuxNs982.listDef_79 J)
            (AuxNs982.listDef_79 (sheafFinsetListDef_2 T.ideal T.mult T.boundary)) := by
  classical
  obtain ⟨aux_sym_9461, h_step_35628⟩ := aux_sym_4372 h_step_702 hT h
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      auxDef_13083 T.ideal T.mult T.boundary J ∧ finsetSumDef_132 J = c} := by
    refine Set.Finite.bddAbove (Set.Finite.subset
      (Set.finite_range (fun J : Finset (Fin T.boundary.length) => finsetSumDef_132 J)) ?_)
    rintro c ⟨J, -, rfl⟩
    exact Set.mem_range_self J
  have aux_sym_8036 : {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
      auxDef_13083 T.ideal T.mult T.boundary J ∧ finsetSumDef_132 J = c}.Nonempty :=
    ⟨finsetSumDef_132 aux_sym_9461, ⟨aux_sym_9461, h_step_35628, rfl⟩⟩
  have hex : ∃ J : Finset (Fin T.boundary.length),
      auxDef_13083 T.ideal T.mult T.boundary J ∧
        finsetSumDef_132 J = sheafFinsetListDef_3 T.ideal T.mult T.boundary := by
    have hmem : sheafFinsetListDef_3 T.ideal T.mult T.boundary ∈
        {c : ℕ | ∃ J : Finset (Fin T.boundary.length),
          auxDef_13083 T.ideal T.mult T.boundary J ∧ finsetSumDef_132 J = c} := by
      rw [finset_eq_of_scheme_sheaf_lem_3]
      exact Nat.sSup_mem aux_sym_8036 hbdd
    exact hmem
  have h_step_31050 : auxDef_13083 T.ideal T.mult T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary) ∧
      finsetSumDef_132 (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
        = sheafFinsetListDef_3 T.ideal T.mult T.boundary := by
    unfold sheafFinsetListDef_2
    rw [dif_pos hex]
    exact hex.choose_spec
  refine ⟨h_step_31050.1, ?_⟩
  intro J aux_sym_5952 h_step_20954
  have hcard : J.card = (sheafFinsetListDef_2 T.ideal T.mult T.boundary).card := by
    rw [card_eq_of_scheme_sheaf_lem_2 aux_sym_5952, card_eq_of_scheme_sheaf_lem_2 h_step_31050.1]
  have hlt : finsetSumDef_132 (sheafFinsetListDef_2 T.ideal T.mult T.boundary) < finsetSumDef_132 J :=
    (AuxNs982.list_iff_of_finset_card_lem J (sheafFinsetListDef_2 T.ideal T.mult T.boundary) hcard).2
      h_step_20954
  have hle : finsetSumDef_132 J ≤ finsetSumDef_132 (sheafFinsetListDef_2 T.ideal T.mult T.boundary) := by
    rw [h_step_31050.2, finset_eq_of_scheme_sheaf_lem_3]
    exact le_csSup hbdd ⟨J, aux_sym_5952, rfl⟩
  exact absurd hlt (not_lt.2 hle)

theorem card_eq_lem_95 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    (sheafFinsetListDef_2 T.ideal T.mult T.boundary).card = sheafFinsetListDef_4 T.ideal T.mult T.boundary := by
  have h_step_6270 := (finset_list_lt_lem h_step_702 hT h).1
  unfold auxDef_13083 at h_step_6270
  obtain ⟨C, h_step_30⟩ := h_step_6270
  unfold sheafFinsetCardDef_4 at h_step_30
  tauto

theorem eq_of_scheme_sheaf_lem_23 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (h : sheafFinsetListDef_4 I m L = 0) : sheafListDef_13 I m L = ⊤ := by
  unfold sheafListDef_13
  simp [h]

def schemeSheafListDef_46 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Set ↥Y) :=
  {C : Set ↥Y |
    sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) (sheafFinsetListDef_2 I m L) C ∧
      sheafDef_15 I C = auxDef_4097 I m L}

theorem iff_of_scheme_sheaf_lem_9 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (C : Set ↥Y) :
    C ∈ schemeSheafListDef_46 I m L ↔
      sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) (sheafFinsetListDef_2 I m L) C ∧
        sheafDef_15 I C = auxDef_4097 I m L :=
  Iff.rfl

theorem subset_of_scheme_sheaf_lem_2 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    schemeSheafListDef_46 I m L ⊆ aux_decl_433 L (sheafFinsetListDef_2 I m L) := by
  intro C hC
  exact mem_of_scheme_sheaf_lem_13 I m L (sheafFinsetListDef_4 I m L) (sheafFinsetListDef_2 I m L) C
    ((iff_of_scheme_sheaf_lem_9 I m L C).1 hC).1

theorem i_union_lem_6 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T) :
    IsOpen (⇑(sheafFinsetListDef T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      ⋃₀ schemeSheafListDef_46 T.ideal T.mult T.boundary) :=
  h_step_702.fld_816 T hT.valid _ _
    (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary)

theorem i_union_eq_of_scheme_sheaf_lem {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    sheafListIUnionDef I m L = ⋃₀ schemeSheafListDef_46 I m L := by
  ext x
  simp [sheafListIUnionDef, schemeSheafListDef_46, Set.mem_sUnion]

theorem aux_lem_859 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) :
    IsOpen (⇑(sheafFinsetListDef T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
      sheafListIUnionDef T.ideal T.mult T.boundary) := by
  rw [i_union_eq_of_scheme_sheaf_lem]
  exact i_union_lem_6 h_step_702 hT

private theorem eq_of_scheme_sheaf_lem_338 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (S : Set ↥(sheafFinsetListDef L J).subscheme)
    (h_step_12015 : S = ⇑(sheafFinsetListDef L J).subschemeι ⁻¹' ⋃₀ 𝒞)
    (hS : IsOpen S) (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    schemeSheafDef_63 (sheafFinsetListDef L J).subschemeι S hS = schemeSheafFinsetDef_4 L J 𝒞 aux_sym_9255 := by
  subst h_step_12015
  rfl

theorem aux_lem_17968 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    sheafListDef_13 T.ideal T.mult T.boundary =
      schemeSheafFinsetDef_4 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
        (schemeSheafListDef_46 T.ideal T.mult T.boundary)
        (i_union_lem_6 h_step_702 hT) := by
  have hc : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0 ∧
      IsOpen (⇑(sheafFinsetListDef T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary)).subschemeι ⁻¹'
        sheafListIUnionDef T.ideal T.mult T.boundary) :=
    ⟨h, aux_lem_859 h_step_702 hT⟩
  unfold sheafListDef_13
  rw [dif_pos hc]
  exact eq_of_scheme_sheaf_lem_338 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
    (schemeSheafListDef_46 T.ideal T.mult T.boundary) _
    (by rw [i_union_eq_of_scheme_sheaf_lem]) _ _

theorem aux_lem_31092 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) =
      sheafListIUnionDef T.ideal T.mult T.boundary := by
  rw [i_union_eq_of_scheme_sheaf_lem T.ideal T.mult T.boundary,
    aux_lem_17968 h_step_702 hT h]
  exact h_step_702.fld_1014 T hT.valid _ _
    (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary) _

theorem aux_nonempty_lem_111 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    (sheafListIUnionDef T.ideal T.mult T.boundary).Nonempty := by
  have h_step_6270 := (finset_list_lt_lem h_step_702 hT h).1
  unfold auxDef_13083 at h_step_6270
  obtain ⟨C, h_step_30, h_step_26621⟩ := h_step_6270
  have hmem : C ∈ schemeSheafListDef_46 T.ideal T.mult T.boundary :=
    (iff_of_scheme_sheaf_lem_9 T.ideal T.mult T.boundary C).2 ⟨h_step_30, h_step_26621⟩
  have hC : C ∈ aux_decl_433 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
    mem_of_scheme_sheaf_lem_13 T.ideal T.mult T.boundary
      (sheafFinsetListDef_4 T.ideal T.mult T.boundary) (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C h_step_30
  obtain ⟨x, hx⟩ := (of_scheme_sheaf_lem_231 hC).1
  refine ⟨x, ?_⟩
  rw [i_union_eq_of_scheme_sheaf_lem T.ideal T.mult T.boundary]
  exact Set.mem_sUnion.2 ⟨C, hmem, hx⟩

theorem aux_ne_lem_211 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    sheafListDef_13 T.ideal T.mult T.boundary ≠ ⊤ := by
  intro htop
  obtain ⟨x, hx⟩ := aux_nonempty_lem_111 h_step_702 hT h
  have hsupp := aux_lem_31092 h_step_702 hT h
  have h_step_52958 : x ∈ (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) := by
    rw [hsupp]
    exact hx
  have hx2 : x ∈ (sheafListDef_13 T.ideal T.mult T.boundary).support := h_step_52958
  rw [iff_of_sheaf_lem_13, htop, sheaf_eq_lem_6] at hx2
  exact hx2 rfl

theorem aux_lem_1751 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    AlgebraicGeometry.Smooth
      ((sheafListDef_13 T.ideal T.mult T.boundary).subschemeι ≫ T.aux_sym_535) := by
  rw [aux_lem_17968 h_step_702 hT h]
  exact h_step_702.aux_sym_4760 T hT.valid _ _
    (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary) _

theorem aux_lem_18370 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    AuxNs3933 T.aux_sym_535 (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary := by
  rw [aux_lem_17968 h_step_702 hT h]
  exact h_step_702.aux_sym_2162 T hT.valid _ _
    (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary) _

theorem aux_subset_lem_113 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      aux_sym_2398 T.ideal T.mult := by
  rw [aux_lem_31092 h_step_702 hT h,
    i_union_eq_of_scheme_sheaf_lem T.ideal T.mult T.boundary]
  rintro x ⟨C, hC, hxC⟩
  have h_step_30 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary)
      (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C :=
    ((iff_of_scheme_sheaf_lem_9 T.ideal T.mult T.boundary C).1 hC).1
  have hmem : C ∈ aux_decl_433 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
    mem_of_scheme_sheaf_lem_13 T.ideal T.mult T.boundary
      (sheafFinsetListDef_4 T.ideal T.mult T.boundary) (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C h_step_30
  have h_step_26621 : (T.mult : ℕ∞) ≤ sheafDef_15 T.ideal C := by
    have hcomp := h_step_30
    unfold sheafFinsetCardDef_4 at hcomp
    exact hcomp.2.2
  exact subset_of_finset_lem_12 hT.valid hmem T.mult h_step_26621 hxC

theorem i_union_mem_lem_2 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
      ⋃ D ∈ T.boundary, (↑D.support : Set ↥T.scheme) := by
  rw [aux_lem_31092 h_step_702 hT h,
    i_union_eq_of_scheme_sheaf_lem T.ideal T.mult T.boundary]
  intro x hx
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
  have h_step_54506 : C ∈ aux_decl_433 T.boundary (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
    subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary hC
  have hcard : (sheafFinsetListDef_2 T.ideal T.mult T.boundary).card =
      sheafFinsetListDef_4 T.ideal T.mult T.boundary := card_eq_lem_95 h_step_702 hT h
  have aux_sym_8036 : (sheafFinsetListDef_2 T.ideal T.mult T.boundary).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Nat.pos_of_ne_zero h
  obtain ⟨j, hj⟩ := aux_sym_8036
  have hsub : C ⊆ (↑(T.boundary.get j).support : Set ↥T.scheme) :=
    (iff_of_finset_lem_43 h_step_702 hT h_step_54506 j).2 hj
  have h_step_51883 : T.boundary.get j ∈ T.boundary := by simp
  exact Set.mem_iUnion₂.2 ⟨T.boundary.get j, h_step_51883, hsub hxC⟩

theorem sheaf_comap_exists_lem (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    ∃ J : (AuxNs4921 (sheafListDef_13 T.ideal T.mult T.boundary)).IdealSheafData,
      ((sheafListDef_13 T.ideal T.mult T.boundary).comap
            (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) ^ T.mult * J =
        T.ideal.comap (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary)) := by
  classical
  have : CharZero T.base := hT.valid.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hT.valid.smooth
  have : AlgebraicGeometry.IsNoetherian T.scheme := hT.valid.aux_lem_606
  have : AlgebraicGeometry.IsNoetherian (AuxNs4921 (sheafListDef_13 T.ideal T.mult T.boundary)) :=
    of_scheme_sheaf_lem_34 (AuxNs4921.of_scheme_sheaf_lem_57 (sheafListDef_13 T.ideal T.mult T.boundary))
  have hle : T.ideal ≤ sheafListDef_13 T.ideal T.mult T.boundary ^ T.mult :=
    le_of_scheme_sheaf_lem_56 T.aux_sym_535 (sheafListDef_13 T.ideal T.mult T.boundary) T.ideal T.boundary
      (aux_lem_18370 h_step_702 hT h) T.mult (aux_subset_lem_113 h_step_702 hT h)
  obtain ⟨J, aux_sym_5952, -⟩ :=
    sheaf_comap_eq_lem_2
      (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))
      (sheafListDef_13 T.ideal T.mult T.boundary) T.ideal T.mult
      (AuxNs4921.of_scheme_sheaf_lem_57 (sheafListDef_13 T.ideal T.mult T.boundary)) hle
  exact ⟨J, aux_sym_5952⟩

theorem sheaf_comap_ne_lem (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    sheafListDef_13 T.ideal T.mult T.boundary ≠ ⊤ ∧
      AlgebraicGeometry.Smooth
        ((sheafListDef_13 T.ideal T.mult T.boundary).subschemeι ≫ T.aux_sym_535) ∧
      AuxNs3933 T.aux_sym_535 (sheafListDef_13 T.ideal T.mult T.boundary) T.boundary ∧
      (↑(sheafListDef_13 T.ideal T.mult T.boundary).support : Set ↥T.scheme) ⊆
        aux_sym_2398 T.ideal T.mult ∧
      (∃ J : (AuxNs4921 (sheafListDef_13 T.ideal T.mult T.boundary)).IdealSheafData,
        ((sheafListDef_13 T.ideal T.mult T.boundary).comap
              (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) ^ T.mult * J =
          T.ideal.comap (AuxNs4921.proj (sheafListDef_13 T.ideal T.mult T.boundary))) :=
  ⟨aux_ne_lem_211 h_step_702 hT h, aux_lem_1751 h_step_702 hT h, aux_lem_18370 h_step_702 hT h,
    aux_subset_lem_113 h_step_702 hT h,
    sheaf_comap_exists_lem h_step_702 hT h⟩

theorem mem_of_scheme_lem_15 {Y : Scheme.{u}} (S : Set ↥Y) (x : ↥Y) (hx : x ∈ S) :
    ∃ C : Set ↥Y, x ∈ C ∧ AuxNs1347 C S := by
  have h_step_29503 : IsPreirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) := by
    intro u v _ _ hu aux_sym_6589
    obtain ⟨p, hp, hpu⟩ := hu
    obtain ⟨q, hq, hqv⟩ := aux_sym_6589
    rw [Set.mem_singleton_iff] at hp hq
    subst hp
    subst hq
    exact ⟨(⟨x, hx⟩ : ↥S), rfl, hpu, hqv⟩
  obtain ⟨t, ht, aux_sym_1270, hmax⟩ := exists_preirreducible ({(⟨x, hx⟩ : ↥S)} : Set ↥S) h_step_29503
  have hxt : (⟨x, hx⟩ : ↥S) ∈ t := aux_sym_1270 (Set.mem_singleton_iff.2 rfl)
  have hxim : x ∈ Subtype.val '' t := ⟨(⟨x, hx⟩ : ↥S), hxt, rfl⟩
  have h_step_44245 : Subtype.val '' t ⊆ S := by
    rintro y ⟨p, -, rfl⟩
    exact p.2
  have hpre : IsPreirreducible (Subtype.val '' t) := by
    intro u v hu aux_sym_6589 hu' hv'
    obtain ⟨p, h_step_48877, hpu⟩ := hu'
    obtain ⟨q, h_step_50273, hqv⟩ := hv'
    obtain ⟨p', h_step_12995, h_step_27697⟩ := h_step_48877
    obtain ⟨q', h_step_13155, h_step_53123⟩ := h_step_50273
    have h_step_6622 : p' ∈ Subtype.val ⁻¹' u := by
      rw [Set.mem_preimage, h_step_27697]
      exact hpu
    have h_step_29390 : q' ∈ Subtype.val ⁻¹' v := by
      rw [Set.mem_preimage, h_step_53123]
      exact hqv
    obtain ⟨r, aux_sym_1417, h_step_36076, hrv⟩ :=
      ht (Subtype.val ⁻¹' u) (Subtype.val ⁻¹' v) (hu.preimage continuous_subtype_val)
        (aux_sym_6589.preimage continuous_subtype_val) ⟨p', h_step_12995, h_step_6622⟩ ⟨q', h_step_13155, h_step_29390⟩
    exact ⟨(r : ↥Y), ⟨r, aux_sym_1417, rfl⟩, h_step_36076, hrv⟩
  have hirr : IsIrreducible (Subtype.val '' t) := ⟨⟨x, hxim⟩, hpre⟩
  have h_step_55567 : ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S →
      C' = Subtype.val '' t := by
    intro C' hC' hle h_step_25089
    have h_step_38705 : IsPreirreducible (Subtype.val ⁻¹' C' : Set ↥S) := by
      intro u v hu aux_sym_6589 hu' hv'
      obtain ⟨u₀, h_step_22970, h_step_5982⟩ : ∃ u₀ : Set ↥Y, IsOpen u₀ ∧ Subtype.val ⁻¹' u₀ = u :=
        isOpen_induced_iff.1 hu
      obtain ⟨v₀, hv₀, h_step_31353⟩ : ∃ v₀ : Set ↥Y, IsOpen v₀ ∧ Subtype.val ⁻¹' v₀ = v :=
        isOpen_induced_iff.1 aux_sym_6589
      subst h_step_5982
      subst h_step_31353
      obtain ⟨p, hp, hpu⟩ := hu'
      obtain ⟨q, hq, hqv⟩ := hv'
      obtain ⟨y, h_step_50458, h_step_241, hyv⟩ :=
        hC'.2 u₀ v₀ h_step_22970 hv₀ ⟨(p : ↥Y), hp, hpu⟩ ⟨(q : ↥Y), hq, hqv⟩
      exact ⟨(⟨y, h_step_25089 h_step_50458⟩ : ↥S), h_step_50458, h_step_241, hyv⟩
    have h_step_41938 : t ⊆ Subtype.val ⁻¹' C' := fun p hp => hle ⟨p, hp, rfl⟩
    have h_step_2030 : Subtype.val ⁻¹' C' = t := hmax _ h_step_38705 h_step_41938
    refine Set.Subset.antisymm ?_ hle
    intro y hy
    refine ⟨(⟨y, h_step_25089 hy⟩ : ↥S), ?_, rfl⟩
    rw [← h_step_2030]
    exact hy
  refine ⟨Subtype.val '' t, hxim, ?_⟩
  show IsIrreducible (Subtype.val '' t) ∧ Subtype.val '' t ⊆ S ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → Subtype.val '' t ⊆ C' → C' ⊆ S → C' = Subtype.val '' t
  exact ⟨hirr, h_step_44245, h_step_55567⟩

theorem mem_of_scheme_sheaf_lem_2 {Y : Scheme.{u}}
    (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) (x : ↥Y)
    (hx : x ∈ (↑(sheafFinsetListDef L J).support : Set ↥Y)) :
    ∃ C : Set ↥Y, x ∈ C ∧ C ∈ aux_decl_433 L J := by
  obtain ⟨C, hxC, hcomp⟩ :=
    mem_of_scheme_lem_15 (↑(sheafFinsetListDef L J).support : Set ↥Y) x hx
  exact ⟨C, hxC, (iff_of_scheme_sheaf_lem_5 L J C).2 hcomp⟩

theorem aux_eq_lem_1664 (h_step_702 : AuxNs4130.{u})
    {T : AuxNs6492.{u}} (hT : AuxNs982.AuxNs526 T)
    (h : sheafFinsetListDef_4 T.ideal T.mult T.boundary = 0) :
    aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme) := by
  classical
  by_contra aux_sym_8036
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 aux_sym_8036
  obtain ⟨U, hxU, a, h_step_16576⟩ := hT.fld_2710 x hx
  have h_step_5457 : 1 ≤ T.mult := hT.valid.one_le_mult
  have h_step_30578 : (T.mult : ℕ∞) ≤ aux_sym_9990 T.ideal x := (iff_of_sheaf_lem_16 _ _ _).1 hx
  have h_step_26621 : aux_sym_9990 T.ideal x
      = ((∑ j ∈ aux_sym_7022 T.boundary x, a j : ℕ) : ℕ∞) :=
    sum_eq_of_list_comap_lem h_step_702 hT x U hxU a h_step_16576
  have h_step_9750 : (aux_sym_7022 T.boundary x).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (aux_sym_7022 T.boundary x) with he | hne'
    · exfalso
      rw [he, Finset.sum_empty] at h_step_26621
      rw [h_step_26621] at h_step_30578
      have hm0 : T.mult ≤ 0 := by exact_mod_cast h_step_30578
      omega
    · exact hne'
  have h_step_24302 : x ∈ (↑(sheafFinsetListDef T.boundary (aux_sym_7022 T.boundary x)).support :
      Set ↥T.scheme) :=
    mem_of_scheme_sheaf_lem_33 T.boundary (aux_sym_7022 T.boundary x) x
      fun j hj => (iff_of_scheme_sheaf_lem_32 T.boundary x j).1 hj
  obtain ⟨C, hxC, hcomp⟩ :=
    mem_of_scheme_lem_15
      (↑(sheafFinsetListDef T.boundary (aux_sym_7022 T.boundary x)).support : Set ↥T.scheme) x h_step_24302
  have h_step_27299 : C ∈ aux_decl_433 T.boundary (aux_sym_7022 T.boundary x) :=
    (iff_of_scheme_sheaf_lem_5 T.boundary (aux_sym_7022 T.boundary x) C).2 hcomp
  have h_step_27376 : sheafDef_15 T.ideal C
      = ((∑ j ∈ aux_sym_7022 T.boundary x, a j : ℕ) : ℕ∞) :=
    sum_eq_of_finset_list_lem_2 h_step_702 hT h_step_27299 hxC U hxU a h_step_16576
  have h_step_12423 : (T.mult : ℕ∞) ≤ sheafDef_15 T.ideal C := by
    rw [h_step_27376, ← h_step_26621]
    exact h_step_30578
  have h_step_30 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary
      (aux_sym_7022 T.boundary x).card (aux_sym_7022 T.boundary x) C := by
    unfold sheafFinsetCardDef_4
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · assumption
    · assumption
  have h_step_9397 : ¬ ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      sheafFinsetCardDef_4 T.ideal T.mult T.boundary r J C := (finset_iff_of_scheme_sheaf_lem _ _ _).1 h
  have hcard : 1 ≤ (aux_sym_7022 T.boundary x).card := by
    have hpos := Finset.card_pos.2 h_step_9750
    omega
  exact h_step_9397 ⟨(aux_sym_7022 T.boundary x).card, hcard,
    aux_sym_7022 T.boundary x, C, h_step_30⟩

theorem aux_eq_zero_lem_1784 {T : AuxNs6492.{u}} (hT : T.AuxNs91)
    (h : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    sheafFinsetListDef_4 T.ideal T.mult T.boundary = 0 := by
  rw [finset_iff_of_scheme_sheaf_lem]
  rintro ⟨r, hr, J, C, h_step_30⟩
  have hC : C ∈ aux_decl_433 T.boundary J := by
    unfold sheafFinsetCardDef_4 at h_step_30
    tauto
  have h_step_26621 : (T.mult : ℕ∞) ≤ sheafDef_15 T.ideal C := by
    unfold sheafFinsetCardDef_4 at h_step_30
    exact h_step_30.2.2
  have hsub : C ⊆ aux_sym_2398 T.ideal T.mult :=
    subset_of_finset_lem_12 hT hC T.mult h_step_26621
  obtain ⟨x, hx⟩ := (of_scheme_sheaf_lem_231 hC).1
  rw [h] at hsub
  exact (Set.mem_empty_iff_false x).mp (hsub hx)

def schemeSheafFinsetDef_6 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : Set (Finset (Fin L.length) × Set ↥Y) :=
  {p : Finset (Fin L.length) × Set ↥Y |
    sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) p.1 p.2 ∧ sheafDef_15 I p.2 = auxDef_4097 I m L}

theorem iff_of_scheme_sheaf_lem_4 {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (p : Finset (Fin L.length) × Set ↥Y) :
    p ∈ schemeSheafFinsetDef_6 I m L ↔
      sheafFinsetCardDef_4 I m L (sheafFinsetListDef_4 I m L) p.1 p.2 ∧ sheafDef_15 I p.2 = auxDef_4097 I m L :=
  Iff.rfl

theorem aux_lem_24821 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) :
    (schemeSheafFinsetDef_6 T.ideal T.mult T.boundary).Finite := by
  refine (finset_exists_lem_18 h_step_702 hT).subset ?_
  rintro ⟨J, C⟩ ⟨h_step_30, -⟩
  exact ⟨sheafFinsetListDef_4 T.ideal T.mult T.boundary, h_step_30⟩

theorem aux_lem_14944 (h_step_702 : AuxNs4130.{u}) {T : AuxNs6492.{u}}
    (hT : AuxNs982.AuxNs526 T) :
    (schemeSheafListDef_46 T.ideal T.mult T.boundary).Finite :=
  (h_step_702.aux_sym_3284 T hT.valid (sheafFinsetListDef_2 T.ideal T.mult T.boundary)).subset
    (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary)

end AuxNs6572

end
