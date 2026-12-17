import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafList35
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList52
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList27
import Reductions.Scheme.SchemeSheafList48
import Reductions.Scheme.SchemeSheafListEq16
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq12
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafRingHom21
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem comap_eq_of_scheme_sheaf_lem_111 (k : Type u) [Field k] {P Y : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) :
    sheafDef_2 k (g ≫ p) (A.comap g) μ = (sheafDef_2 k p A μ).comap g := by
  unfold sheafDef_2
  exact comap_eq_of_scheme_sheaf_lem_13 k p g (μ - 1) A

private theorem comap_of_scheme_sheaf_lem_33 {P Y : Scheme.{u}} (g : Y ⟶ P) (J : P.IdealSheafData)
    (U : P.Opens) (V : Y.Opens) (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) :
    schemeSheafComapDef_13 (J.comap g) V =
      (schemeSheafComapDef_13 J U).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  have key : V.ι ≫ g = (Y.homOfLE hVU ≫ morphismRestrict g U) ≫ U.ι := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  unfold AuxNs6572.schemeSheafComapDef_13
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, key]

private theorem comap_of_scheme_lem_2 {k : Type u} [Field k] {P Y : Scheme.{u}}
    {p : P ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    {U : P.Opens} {V : Y.Opens} (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) {n : ℕ}
    (c : AuxNs4495 p U n) (j : Fin n) :
    ((AuxNs4495.schemeDef_226 g c).aux_decl_105 hVU).finsetDef_119 {j} =
      (c.finsetDef_119 {j}).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  unfold AuxNs6572.AuxNs4495.finsetDef_119
  simp [AuxNs4495.aux_lem_442, AuxNs4495.eq_of_scheme_lem_173]

theorem AuxNs4589.comap_of_scheme_sheaf_lem_13 (k : Type u) [Field k] [CharZero k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A H : P.IdealSheafData) (μ : ℕ)
    (h : AuxNs4589 k p A μ H) :
    AuxNs4589 k (g ≫ p) (A.comap g) μ (H.comap g) := by
  rw [iff_of_sheaf_lem_10] at h ⊢
  intro y
  obtain ⟨U, h_step_32797, hyU, h_step_49023⟩ := h (g.base y)
  have h_step_56008 : y ∈ (TopologicalSpace.Opens.map g.base).obj U := hyU
  obtain ⟨V, h_step_24819, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset h_step_56008
  refine ⟨V, h_step_24819, hyV, ?_⟩
  rcases h_step_49023 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_40667, aux_sym_2239⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [aux_sym_2465 k p g A μ, Set.disjoint_left]
      intro a ha h_step_34449
      have ha' : g.base a ∈ aux_sym_2398 A μ := ha
      exact Set.disjoint_left.mp hdisj ha' (hVU h_step_34449)
    · rw [comap_of_scheme_sheaf_lem_33 g H U V hVU, htop, Scheme.IdealSheafData.comap_top]
  · refine Or.inr ⟨n, (AuxNs4495.schemeDef_226 g c).aux_decl_105 hVU, j, ?_, ?_⟩
    · rw [comap_of_scheme_sheaf_lem_33 g H U V hVU, h_step_40667, comap_of_scheme_lem_2 g hVU c j]
    · refine (iff_of_sheaf_lem_12 _ _ _ _ _ j).mpr ?_
      rw [comap_eq_of_scheme_sheaf_lem_111 k p g A μ,
        comap_of_scheme_sheaf_lem_33 g (sheafDef_2 k p A μ) U V hVU,
        comap_of_scheme_lem_2 g hVU c j]
      exact Scheme.IdealSheafData.comap_mono _ ((iff_of_sheaf_lem_12 _ _ _ _ c j).mp aux_sym_2239)

namespace SchemeSheafNs17

def schemeSheafDef_17 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ → SheafStruct A μ →
      AuxNs5816 k p (schemeSheafDef_39 k p A μ) (auxDef_11915 μ)

def schemeSheafComapDef_26 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (Y : Scheme.{u}) (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
      ∀ H : P.IdealSheafData, AuxNs4589 k p A μ H →
        AuxNs4589 k (g ≫ p) (A.comap g) μ (H.comap g)

theorem aux_sym_9691 (h_step_20403 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) :
    ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro i hi
  have h_step_16721 : AlgebraicGeometry.IsNoetherian (s.auxDef_2183.auxDef_136 i) :=
    AuxNs4161.aux_lem_2317 aux_lem_22218 hV s.auxDef_2183 i
      (s.le_of_scheme_sheaf_lem_31 hi)
  show AlgebraicGeometry.IsLocallyNoetherian (s.auxDef_2183.auxDef_136 i)
  infer_instance

theorem sheaf_list_lem_5 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535)) :
    (AuxNs3509.sheafListDef_2 S s hft ([] : List (s.obj s.length).IdealSheafData) 0).AuxNs91 := by
  refine AuxNs1715.of_sheaf_list_lem_4 h_step_14244 S hV s hft [] 0 ?_
  have h_step_21305 : (S.aux_sym_217 s.auxDef_2183 s.length).AuxNs91 :=
    AuxNs6492.AuxNs91.aux_sym_217 aux_lem_22218 hV s.auxDef_2183 s.length
      (s.le_of_scheme_sheaf_lem_31 (le_refl s.length))
  have h := h_step_21305.aux_sym_2968
  rw [AuxNs6492.aux_eq_lem_4739, AuxNs6492.aux_eq_lem_3343,
    AuxNs4161.aux_eq_lem_10800, AuxNs3839.aux_eq_lem_9523] at h
  exact h

theorem aux_eq_lem_2588 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) :
    ∀ D ∈ (s.boundary s.length).take 0,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  simp at hD

private theorem list_lt_lem_14 {α : Type*} :
    ∀ (L : List α) (n : ℕ) (D : α), D ∈ L.take n →
      ∃ i, ∃ hi : i < L.length, i < n ∧ L.get ⟨i, hi⟩ = D := by
  intro L
  induction L with
  | nil =>
    intro n D hD
    simp at hD
  | cons a t ih =>
    intro n D hD
    cases n with
    | zero => simp at hD
    | succ m =>
      have hD' : D ∈ a :: t.take m := hD
      rcases List.mem_cons.mp hD' with rfl | h_step_24322
      · exact ⟨0, by simp, Nat.succ_pos m, rfl⟩
      · obtain ⟨i, hi, aux_sym_7472, h_step_29053⟩ := ih m D h_step_24322
        exact ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ aux_sym_7472, h_step_29053⟩

theorem aux_eq_lem_3191 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (n : ℕ)
    (h : AuxNs1715.auxDef_10641 S s n) :
    ∀ D ∈ (s.boundary s.length).take n,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  obtain ⟨i, hi, aux_sym_7472, h_step_29053⟩ := list_lt_lem_14 (s.boundary s.length) n D hD
  have key := h i aux_sym_7472 hi
  rw [h_step_29053] at key
  exact key

theorem sheaf_list_lt_lem (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h1 : s.aux_sym_5934 S.boundary s.length = s.boundary s.length :=
    AuxNs3839.aux_eq_lem_5159 s s.length le_rfl
  have h2 : s.aux_sym_5934 S.boundary s.length
      = S.boundary.map (s.toAuxStruct155.aux_sym_166 s.length) ++
        s.aux_sym_5934 ([] : List S.scheme.IdealSheafData) s.length :=
    AuxStruct155.sheaf_list_eq_of_scheme_lem_12 s.toAuxStruct155 S.boundary s.length
  have h5 : S.boundary.length ≤ (s.boundary s.length).length := by
    rw [← h1, h2]
    simp only [List.length_append, List.length_map]
    omega
  simp only [List.nil_append, List.drop_zero]
  omega

theorem le_of_scheme_lem_28 (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    [AlgebraicGeometry.Smooth q] (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞)) :
    ∀ x : ↥(AuxNs1396.schemeDef_183 S q).scheme,
      aux_sym_9990 (AuxNs1396.schemeDef_183 S q).ideal x ≤ (((AuxNs1396.schemeDef_183 S q).mult : ℕ) : ℕ∞) := by
  have : CharZero S.base := hV.charZero
  have : AlgebraicGeometry.Smooth S.aux_sym_535 := hV.smooth
  intro x
  have h : aux_sym_9990 (S.ideal.comap q) x = aux_sym_9990 S.ideal (q x) :=
    aux_sym_7727 S.base S.aux_sym_535 q S.ideal x
  exact le_trans (le_of_eq h) (hO (q x))

abbrev auxDef_12949 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (A : ℕ → AuxNs588.{u}) (S : AuxNs6492.{u}) (n : ℕ) :
    AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary :=
  AuxNs2495.auxDef_1477 hinv T (fun S' _ i => A i S') S n

theorem aux_lem_10635 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞)) (h_step_30676 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : AuxNs918 S.aux_sym_535 [H])
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    AuxNs1715.AuxNs3540 S H (auxDef_12949 hinv T A S j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      show AuxNs1715.AuxNs3540 S H (auxDef_12949 hinv T A S 0) 0
      have h0 : auxDef_12949 hinv T A S 0
          = schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary :=
        AuxNs3509.aux_lem_2755 hinv T (fun S' _ i => A i S') S
      have h1 : (auxDef_12949 hinv T A S 0).toAuxStruct155 = AuxStruct155.empty S.scheme :=
        Eq.trans
          (congrArg
            (fun s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary => s.toAuxStruct155) h0)
          (eq_of_scheme_sheaf_lem_359 S.aux_sym_535 S.ideal S.mult S.boundary)
      have hlen : (auxDef_12949 hinv T A S 0).length = 0 :=
        Eq.trans (congrArg (fun d : AuxStruct155 S.scheme => d.length) h1)
          (AuxStruct155.eq_zero_of_scheme_lem_2 S.scheme)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i hi
        exact absurd hi (by omega)
      · exact AuxNs1715.of_sheaf_lem_26 S (auxDef_12949 hinv T A S 0) H hH
  | succ n ih =>
      intro hj
      show AuxNs1715.AuxNs3540 S H (auxDef_12949 hinv T A S (n + 1)) (n + 1)
      have hjn : n < S.boundary.length := Nat.lt_of_succ_le hj
      have key : AuxNs1715.AuxNs3540 S H
          (AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') S
            (auxDef_12949 hinv T A S n) [] 0 n) (n + 1) :=
        AuxNs1715.of_sheaf_lem_39 h_step_14244 hinv P hmono A B hspec T h_step_44540 S hV hO
          h_step_30676 H hH (auxDef_12949 hinv T A S n) n hjn (ih (Nat.le_of_succ_le hj))
      have aux_sym_5024 : auxDef_12949 hinv T A S (n + 1)
          = AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') S
              (auxDef_12949 hinv T A S n) [] 0 n :=
        AuxNs3509.aux_lem_18004 hinv T (fun S' _ i => A i S') S n
      rw [aux_sym_5024]
      exact key

private theorem of_scheme_lem_54 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : AuxStruct71 X') (s : AuxStruct71 X) (ht : t.length = 0) (hs : s.length = 0) :
    AuxNs1146 g t s :=
  AuxNs3524.aux_sym_4903
    { comp := fun i hi =>
        eqToHom (congrArg t.auxDef_136 (by omega : i = 0)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.auxDef_136 (by omega : (0 : ℕ) = i))
      comp_zero := by simp
      pullback := fun i hi => absurd hi (by omega)
      length_eq := by rw [ht, hs]
      center_eq := fun i hi => absurd hi (by omega) }

private theorem aux_eq_zero_lem_1506 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (A : ℕ → AuxNs588.{u}) (S : AuxNs6492.{u}) :
    (auxDef_12949 hinv T A S 0).auxDef_2183.toAuxStruct71.length = 0 := by
  have h0 : auxDef_12949 hinv T A S 0 = schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary :=
    AuxNs3509.aux_lem_2755 hinv T (fun S' _ i => A i S') S
  have h1 : (auxDef_12949 hinv T A S 0).toAuxStruct155 = AuxStruct155.empty S.scheme :=
    Eq.trans
      (congrArg
        (fun s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary => s.toAuxStruct155) h0)
      (eq_of_scheme_sheaf_lem_359 S.aux_sym_535 S.ideal S.mult S.boundary)
  have hlen : (auxDef_12949 hinv T A S 0).length = 0 :=
    Eq.trans (congrArg (fun d : AuxStruct155 S.scheme => d.length) h1)
      (AuxStruct155.eq_zero_of_scheme_lem_2 S.scheme)
  exact hlen

private theorem le_of_sheaf_list_lem (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u})
    (hV : S.AuxNs91) (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (AuxNs3509.sheafListDef_2 S s hft extra keep).dim ≤ S.dim := by
  have h : schemeDef_59 (s.auxDef_2183.auxDef_136 s.length) ≤ S.dim :=
    h_step_14244.h_step_36805 S hV s.auxDef_2183 s.length
      (s.le_of_scheme_sheaf_lem_31 (le_refl s.length))
  show schemeDef_59 (AuxNs3509.sheafListDef_2 S s hft extra keep).scheme ≤ S.dim
  rw [AuxNs3509.eq_of_sheaf_list_lem_7]
  exact h

private theorem eq_of_scheme_lem_49 (S : AuxNs6492.{u}) {X' : Scheme.{u}}
    (g : X' ⟶ S.scheme) : (AuxNs1396.schemeDef_183 S g).boundary.length = S.boundary.length := by
  show (List.map (fun D : S.scheme.IdealSheafData => D.comap g) S.boundary).length
      = S.boundary.length
  simp

private theorem comap_eq_of_scheme_sheaf_lem_190 (U : AuxNs6492.{u}) {Y : Scheme.{u}}
    (qq : Y ⟶ Spec (CommRingCat.of U.base)) (h : Y ⟶ U.scheme)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) :
    (U.aux_sym_1880 Y qq h).boundary = L.map (fun aux_sym_4569 => aux_sym_4569.comap h) := by
  subst hL
  rfl

private theorem of_sheaf_list_lem_48 (U : AuxNs6492.{u}) (hU : U.AuxNs91)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) : (U.aux_sym_5079 L).AuxNs91 := by
  subst hL
  exact hU

private theorem eq_zero_of_scheme_sheaf_lem {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (b : AuxStruct71 X) (h : (AuxStruct155.auxDef_8343 b).AuxNs5738 p I m E) (hb : b.length = 0) :
    ((AuxStruct155.auxDef_8343 b).schemeSheafListDef_44 p I m E h).length = 0 := hb

private theorem aux_le_lem_4926 (T : AuxNs6492.{u}) (h : T.auxDef_7325) :
    ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞) := h

private theorem of_sheaf_list_lem_27 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (E : (s.obj s.length).IdealSheafData)
    (inst : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.sheafListDef_2 S s hft extra keep).aux_sym_535)
    (h : @AuxNs4589 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.aux_sym_535) hft (AuxNs1396.sheafDef_21 S s hft) (auxDef_11915 S.mult) E) :
    @AuxNs4589 (AuxNs3509.sheafListDef_2 S s hft extra keep).base
      (AuxNs3509.sheafListDef_2 S s hft extra keep).instField
      (AuxNs3509.sheafListDef_2 S s hft extra keep).scheme
      (AuxNs3509.sheafListDef_2 S s hft extra keep).aux_sym_535 inst
      (AuxNs3509.sheafListDef_2 S s hft extra keep).ideal
      (AuxNs3509.sheafListDef_2 S s hft extra keep).mult E := h

private theorem of_sheaf_lem_17 (h_step_14244 : AuxNs2545.{u})
    (S : AuxNs6492.{u})
    (hV : S.AuxNs91) (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (aux_sym_4240 : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult aux_sym_4240)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535)) :
    @AuxNs4589 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.aux_sym_535) hft (AuxNs1396.sheafDef_21 S s hft) (auxDef_11915 S.mult)
      (AuxNs2495.sheafDef_29 s aux_sym_4240) := by
  have := hV.charZero
  have := hV.smooth
  have := hV.fld_2769
  have := AuxNs1715.aux_lem_25327 h_step_14244 S hV s s.length (le_refl s.length)
  have := hft
  have h1 : AuxNs4589 S.base (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length)
      S.mult (AuxNs2495.sheafComapDef_15 s aux_sym_4240 s.length) :=
    of_sheaf_lem_21 h_step_14244 S hV hO aux_sym_4240 hH s s.length (le_refl s.length)
  rw [AuxNs1396.aux_lem_24933, AuxNs2495.eq_of_sheaf_lem_16]
  exact AuxNs1715.of_scheme_sheaf_lem_62 h_step_14244 S.base
    (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult hV.one_le_mult
    (fun x => AuxNs1396.aux_le_lem_3601 h_step_14244 S hV hO s x)
    (AuxNs2495.sheafComapDef_15 s aux_sym_4240 s.length) h1

private theorem comap_of_scheme_sheaf_lem_63 (h_step_12497 : schemeSheafComapDef_26.{u})
    (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (t : AuxNs3839 (AuxNs1396.schemeDef_183 S g).aux_sym_535 (AuxNs1396.schemeDef_183 S g).ideal
      (AuxNs1396.schemeDef_183 S g).mult (AuxNs1396.schemeDef_183 S g).boundary)
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (AuxNs1396.schemeDef_183 S g).aux_sym_535))
    (aux_sym_4240 : (s.obj s.length).IdealSheafData)
    (h : @AuxNs4589 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.aux_sym_535) h_step_37070 (AuxNs1396.sheafDef_21 S s h_step_37070) (auxDef_11915 S.mult) aux_sym_4240)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).AuxNs91) :
    @AuxNs4589 (AuxNs1396.schemeDef_183 S g).base (AuxNs1396.schemeDef_183 S g).instField
      (t.obj t.length) (t.proj t.length ≫ (AuxNs1396.schemeDef_183 S g).aux_sym_535) h_step_18158
      (AuxNs1396.sheafDef_21 (AuxNs1396.schemeDef_183 S g) t h_step_18158)
      (auxDef_11915 (AuxNs1396.schemeDef_183 S g).mult) (aux_sym_4240.comap D.auxDef_109) := by
  have := hV.charZero
  have := AuxNs1715.aux_lem_25327 h_step_14244 S hV s s.length (le_refl s.length)
  have := h_step_37070
  have aux_sym_4595 : AlgebraicGeometry.Smooth (AuxNs1396.auxDef_11176 S g s t D) :=
    AuxNs1396.aux_lem_22701 S g s t D
  have h_step_48690 : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs1396.auxDef_11176 S g s t D ≫ (s.proj s.length ≫ S.aux_sym_535)) := by
    rw [AuxNs1396.aux_lem_27279 S g s t D]
    exact h_step_18158
  have key := h_step_12497 S.base (s.obj s.length) (s.proj s.length ≫ S.aux_sym_535) (t.obj t.length)
    (AuxNs1396.auxDef_11176 S g s t D) (AuxNs1396.sheafDef_21 S s h_step_37070) (auxDef_11915 S.mult)
    (aux_le_lem_7100 S.mult) aux_sym_4240 h
  exact @of_scheme_sheaf_lem_118 S.base S.instField (t.obj t.length)
    (AuxNs1396.auxDef_11176 S g s t D ≫ (s.proj s.length ≫ S.aux_sym_535))
    (t.proj t.length ≫ (AuxNs1396.schemeDef_183 S g).aux_sym_535) h_step_48690 h_step_18158
    ((AuxNs1396.sheafDef_21 S s h_step_37070).comap (AuxNs1396.auxDef_11176 S g s t D))
    (AuxNs1396.sheafDef_21 (AuxNs1396.schemeDef_183 S g) t h_step_18158)
    (aux_sym_4240.comap (AuxNs1396.auxDef_11176 S g s t D)) (aux_sym_4240.comap (AuxNs1396.auxDef_11176 S g s t D))
    (auxDef_11915 S.mult)
    (AuxNs1396.aux_lem_27279 S g s t D)
    (AuxNs1396.comap_eq_of_sheaf_list_lem_2 S g s t D h_step_37070 h_step_18158 extra keep hVc) rfl key

private theorem of_scheme_sheaf_lem_84 (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (S : AuxNs6492.{u}) {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] (hV' : (AuxNs1396.schemeDef_183 S g).AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (t : AuxNs3839 (AuxNs1396.schemeDef_183 S g).aux_sym_535 (AuxNs1396.schemeDef_183 S g).ideal
      (AuxNs1396.schemeDef_183 S g).mult (AuxNs1396.schemeDef_183 S g).boundary)
    (D : AuxNs3524 g t.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (h_step_38299 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (h_step_41961 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (AuxNs1396.schemeDef_183 S g).aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).AuxNs91) :
    (AuxNs3509.sheafListDef_2 (AuxNs1396.schemeDef_183 S g) t h_step_18158
      (AuxNs1396.sheafListComapDef_4 S g s t D extra) keep).AuxNs91 := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth (AuxNs1396.auxDef_11176 S g s t D) :=
    AuxNs1396.aux_lem_22701 S g s t D
  have h_step_21305 : ((AuxNs1396.schemeDef_183 S g).aux_sym_217 t.auxDef_2183 t.length).AuxNs91 :=
    AuxNs6492.AuxNs91.aux_sym_217 aux_lem_22218 hV' t.auxDef_2183 t.length
      (t.le_of_scheme_sheaf_lem_31 (le_refl t.length))
  have h_step_20566 := h_step_21305.fld_16
  rw [AuxNs6492.aux_eq_lem_4739, AuxNs4161.aux_eq_lem_10800,
    AuxNs3839.aux_eq_lem_9523] at h_step_20566
  have h_step_2004 : AlgebraicGeometry.QuasiCompact
      (AuxNs1396.auxDef_11176 S g s t D ≫ (s.proj s.length ≫ S.aux_sym_535)) := by
    rw [AuxNs1396.aux_lem_27279 S g s t D]
    exact h_step_20566
  have hpb := @AuxNs6528.AuxNs1972.scheme_fld_9 aux_sym_7472
    (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep) hVc (t.obj t.length)
    (AuxNs1396.auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
    (AuxNs1396.auxDef_11176 S g s t D) aux_sym_4595 h_step_2004 rfl
  have h_step_38113 : ((AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_1880 (t.obj t.length)
      (AuxNs1396.auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
      (AuxNs1396.auxDef_11176 S g s t D)).boundary
      = (extra ++ (s.boundary s.length).drop keep).map
          (fun aux_sym_4569 => aux_sym_4569.comap (AuxNs1396.auxDef_11176 S g s t D)) :=
    comap_eq_of_scheme_sheaf_lem_190 (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep)
      (AuxNs1396.auxDef_11176 S g s t D ≫ (AuxNs3509.sheafListDef_2 S s h_step_37070 extra keep).aux_sym_535)
      (AuxNs1396.auxDef_11176 S g s t D) _
      (AuxNs3509.eq_of_sheaf_list_lem S s h_step_37070 extra keep)
  have h_step_17937 : (extra ++ (s.boundary s.length).drop keep).map
        (fun aux_sym_4569 => aux_sym_4569.comap (AuxNs1396.auxDef_11176 S g s t D))
      = AuxNs1396.sheafListComapDef_4 S g s t D extra ++ (t.boundary t.length).drop keep := by
    rw [List.map_append, List.map_drop, AuxNs1396.comap_lem_36 S g s t D h_step_38299 h_step_41961]
  rw [← AuxNs1396.sheaf_list_lem_8 S g s t D h_step_37070 h_step_18158 extra keep hVc]
  exact of_sheaf_list_lem_48 _ hpb _ (h_step_38113.trans h_step_17937)

private theorem of_sheaf_lem_9 (h_step_14244 : AuxNs2545.{u})
    (aux_sym_7472 : AuxNs6528.AuxNs1972.{u}) (h_step_366 : schemeSheafDef_17.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞)) (h_step_30676 : S.dim ≤ T.dim)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (keep : ℕ) (aux_sym_10280 E2 : (s.obj s.length).IdealSheafData)
    (hV1 : (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).AuxNs91)
    (hV2 : (AuxNs3509.sheafListDef_2 S s hft [E2] keep).AuxNs91)
    (hR1 : @AuxNs4589 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.aux_sym_535) hft (AuxNs1396.sheafDef_21 S s hft) (auxDef_11915 S.mult) aux_sym_10280)
    (h_step_2433 : @AuxNs4589 S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.aux_sym_535) hft (AuxNs1396.sheafDef_21 S s hft) (auxDef_11915 S.mult) E2)
    (hsep : ∀ aux_sym_4569 ∈ (s.boundary s.length).take keep,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (aux_sym_4569.support : Set ↥(s.obj s.length)) = ∅) :
    (AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') S s [aux_sym_10280] keep
        0).auxDef_2183.toAuxStruct71.AuxNs202
      (AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') S s [E2] keep
        0).auxDef_2183.toAuxStruct71 := by
  classical
  have h_step_42218 : (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).dim ≤ T.dim :=
    le_trans (le_of_sheaf_list_lem h_step_14244 S hV s hft [aux_sym_10280] keep) h_step_30676
  have h_step_16001 : (AuxNs3509.sheafListDef_2 S s hft [E2] keep).dim ≤ T.dim :=
    le_trans (le_of_sheaf_list_lem h_step_14244 S hV s hft [E2] keep) h_step_30676
  have hj1 : 0 < ([aux_sym_10280] ++ (s.boundary s.length).drop keep).length := by simp
  have hj2 : 0 < ([E2] ++ (s.boundary s.length).drop keep).length := by simp
  obtain ⟨h_step_45975, hc1, -⟩ := AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [aux_sym_10280] keep hft h_step_42218
    (hmono _ _ h_step_42218 h_step_44540) hV1 hj1 hsep
  obtain ⟨h_step_22536, aux_sym_514, -⟩ := AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E2] keep hft h_step_16001
    (hmono _ _ h_step_16001 h_step_44540) hV2 hj2 hsep
  rw [hc1, aux_sym_514]
  by_cases aux_sym_8036 : (aux_sym_2398 (s.ideal s.length) S.mult).Nonempty
  · have := hV.charZero
    have := AuxNs1715.aux_lem_25327 h_step_14244 S hV s s.length (le_refl s.length)
    have := hft
    have hmax : SheafStruct (s.ideal s.length) S.mult :=
      AuxNs1396.aux_lem_19252 h_step_14244 S hV hO s aux_sym_8036
    have h_step_41062 : (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).boundary
        = aux_sym_10280 :: (s.boundary s.length).drop keep :=
      AuxNs3509.eq_of_sheaf_list_lem S s hft [aux_sym_10280] keep
    have hA1 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).aux_sym_535],
        AuxNs4589 (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).base
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).aux_sym_535
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).ideal
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).mult aux_sym_10280 := by
      intro inst
      exact of_sheaf_list_lem_27 S s hft [aux_sym_10280] keep aux_sym_10280 inst hR1
    have hA2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).aux_sym_535],
        AuxNs4589 (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).base
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).aux_sym_535
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).ideal
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).mult E2 := by
      intro inst
      exact of_sheaf_list_lem_27 S s hft [aux_sym_10280] keep E2 inst h_step_2433
    have h_step_42275 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).aux_sym_535],
        AuxNs5816 (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).base
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).aux_sym_535
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).ideal
          (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep).mult := by
      intro inst
      rw [AuxNs3509.eq_of_sheaf_list_lem_9, AuxNs1396.eq_of_sheaf_list_lem_25, AuxNs1396.aux_lem_24933]
      exact h_step_366 S.base (s.obj s.length) (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length)
        S.mult hV.one_le_mult hmax
    have h_step_12015 := SchemeSheafNs30.of_sheaf_list_lem_39 aux_sym_7472 P hmono (A 0) B (hspec 0)
      (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep) hV1 (hmono _ _ h_step_42218 h_step_44540)
      (aux_le_lem_4926 _
        (AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S hV hV.one_le_mult hO s hft [aux_sym_10280] keep hV1))
      (fun _ => AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S hV hV.one_le_mult hO s hft [aux_sym_10280] keep hV1)
      h_step_42275 ((s.boundary s.length).drop keep) aux_sym_10280 E2 h_step_41062 hV2 hA1 hA2
    refine AuxNs3839.of_scheme_lem_79 s _ _ hinv ?_
    exact AuxStruct71.AuxNs202.trans
      (AuxStruct155.of_scheme_lem_515
        (A 0 (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep)).toAuxStruct71)
      (AuxStruct71.AuxNs202.trans h_step_12015
        (AuxStruct71.AuxNs202.symm
          (AuxStruct155.of_scheme_lem_515
            (A 0 (AuxNs3509.sheafListDef_2 S s hft [E2] keep)).toAuxStruct71)))
  · have hempty : aux_sym_2398 (s.ideal s.length) S.mult = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp aux_sym_8036
    have aux_sym_2961 : (A 0 (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep)).length = 0 :=
      AuxNs1396.eq_zero_of_sheaf_list_lem h_step_14244 P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [aux_sym_10280] keep (hmono _ _ h_step_42218 h_step_44540) hV1 hj1 hempty
    have aux_sym_7560 : (A 0 (AuxNs3509.sheafListDef_2 S s hft [E2] keep)).length = 0 :=
      AuxNs1396.eq_zero_of_sheaf_list_lem h_step_14244 P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E2] keep (hmono _ _ h_step_16001 h_step_44540) hV2 hj2 hempty
    have e1 := AuxNs3839.of_scheme_sheaf_lem_251 s _ hinv
      (eq_zero_of_scheme_sheaf_lem (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (AuxNs3509.sheafListDef_2 S s hft [aux_sym_10280] keep)).toAuxStruct71
        h_step_45975 aux_sym_2961)
    have e2 := AuxNs3839.of_scheme_sheaf_lem_251 s _ hinv
      (eq_zero_of_scheme_sheaf_lem (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (AuxNs3509.sheafListDef_2 S s hft [E2] keep)).toAuxStruct71
        h_step_22536 aux_sym_7560)
    exact AuxStruct71.AuxNs202.trans e1 (AuxStruct71.AuxNs202.symm e2)

theorem of_scheme_sheaf_lem_236 (h_step_14244 : AuxNs2545.{u}) (aux_sym_7472 : AuxNs6528.AuxNs1972.{u})
    (h_step_366 : schemeSheafDef_17.{u}) (h_step_12497 : schemeSheafComapDef_26.{u})
    (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞)) (h_step_30676 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.aux_sym_535],
      AuxNs4589 S.base S.aux_sym_535 S.ideal S.mult H)
    (h_step_36233 : AuxNs918 S.aux_sym_535 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Surjective q]
    (hV' : (AuxNs1396.schemeDef_183 S q).AuxNs91) (h_step_302 : (AuxNs1396.schemeDef_183 S q).dim ≤ T.dim)
    (H' : (AuxNs1396.schemeDef_183 S q).scheme.IdealSheafData)
    (h_step_47210 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (AuxNs1396.schemeDef_183 S q).aux_sym_535],
      AuxNs4589 (AuxNs1396.schemeDef_183 S q).base (AuxNs1396.schemeDef_183 S q).aux_sym_535
        (AuxNs1396.schemeDef_183 S q).ideal (AuxNs1396.schemeDef_183 S q).mult H')
    (h_step_54377 : AuxNs918 (AuxNs1396.schemeDef_183 S q).aux_sym_535 [H']) :
    AuxNs1146 q
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') (AuxNs1396.schemeDef_183 S q)
        H').auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_7 hinv T (fun S' _ i => A i S') S H).auxDef_2183.toAuxStruct71 := by
  classical
  have h_step_27837 := le_of_scheme_lem_28 S q hV hO
  have h_step_13245 : (AuxNs1396.schemeDef_183 S q).boundary.length = S.boundary.length :=
    eq_of_scheme_lem_49 S q
  have key : ∀ n : ℕ, n ≤ S.boundary.length →
      AuxNs1146 q
        (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) n).auxDef_2183.toAuxStruct71
        (auxDef_12949 hinv T A S n).auxDef_2183.toAuxStruct71 := by
    intro n
    induction n with
    | zero =>
        intro _
        exact of_scheme_lem_54 q _ _
          (aux_eq_zero_lem_1506 hinv T A (AuxNs1396.schemeDef_183 S q))
          (aux_eq_zero_lem_1506 hinv T A S)
    | succ m ih =>
        intro hm
        have hm' : m < S.boundary.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have D := (ih (le_of_lt hm')).schemeDef_24
        have h_step_37070 := AuxNs1715.aux_lem_32272 h_step_14244 S hV
          (auxDef_12949 hinv T A S m) (auxDef_12949 hinv T A S m).length le_rfl
        have h_step_18158 := AuxNs1715.aux_lem_32272 h_step_14244
          (AuxNs1396.schemeDef_183 S q) hV' (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m)
          (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m).length le_rfl
        have hdim : (AuxNs3509.sheafListDef_2 S (auxDef_12949 hinv T A S m) h_step_37070
            ([] : List ((auxDef_12949 hinv T A S m).obj
              (auxDef_12949 hinv T A S m).length).IdealSheafData) 0).dim ≤ T.dim :=
          le_trans (le_of_sheaf_list_lem h_step_14244 S hV (auxDef_12949 hinv T A S m) h_step_37070 [] 0) h_step_30676
        have h_step_49603 : (AuxNs3509.sheafListDef_2 (AuxNs1396.schemeDef_183 S q)
            (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m) h_step_18158
            ([] : List ((auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m).obj
              (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m).length).IdealSheafData)
            0).dim ≤ T.dim :=
          le_trans (le_of_sheaf_list_lem h_step_14244 (AuxNs1396.schemeDef_183 S q) hV'
            (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m) h_step_18158 [] 0) h_step_302
        have hres := AuxNs1396.sheaf_comap_nonempty_of_list_lem S q (auxDef_12949 hinv T A S m)
          (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m) D h_step_14244 hinv T P A B m (hspec m)
          (fun S' _ i => A i S') (fun _ _ _ => rfl) [] 0 h_step_37070 h_step_18158 hV hV.one_le_mult hO
          (aux_sym_9691 h_step_14244 S hV (auxDef_12949 hinv T A S m)) hV' h_step_27837
          (aux_sym_9691 h_step_14244 (AuxNs1396.schemeDef_183 S q) hV'
            (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m))
          hdim (hmono _ _ hdim h_step_44540)
          (sheaf_list_lem_5 h_step_14244 S hV (auxDef_12949 hinv T A S m) h_step_37070)
          (sheaf_list_lt_lem S (auxDef_12949 hinv T A S m) m hm')
          (aux_eq_lem_2588 S (auxDef_12949 hinv T A S m))
          h_step_49603 (hmono _ _ h_step_49603 h_step_44540)
          (sheaf_list_lem_5 h_step_14244 (AuxNs1396.schemeDef_183 S q) hV'
            (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m) h_step_18158)
          (sheaf_list_lt_lem (AuxNs1396.schemeDef_183 S q)
            (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m) m (by rw [h_step_13245]; exact hm'))
          (aux_eq_lem_2588 (AuxNs1396.schemeDef_183 S q)
            (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m))
        have e1 : auxDef_12949 hinv T A S (m + 1)
            = AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') S
              (auxDef_12949 hinv T A S m) [] 0 m :=
          AuxNs3509.aux_lem_18004 hinv T (fun S' _ i => A i S') S m
        have e2 : auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) (m + 1)
            = AuxNs2495.sheafDef_19 hinv T (fun S' _ i => A i S') (AuxNs1396.schemeDef_183 S q)
              (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) m) [] 0 m :=
          AuxNs3509.aux_lem_18004 hinv T (fun S' _ i => A i S') (AuxNs1396.schemeDef_183 S q) m
        rw [e1, e2]
        exact hres.elim fun D' => D'.aux_sym_4903
  have h_step_49891 := AuxNs1715.aux_lem_32272 h_step_14244 S hV
    (auxDef_12949 hinv T A S S.boundary.length)
    (auxDef_12949 hinv T A S S.boundary.length).length le_rfl
  have h_step_28636 := AuxNs1715.aux_lem_32272 h_step_14244 (AuxNs1396.schemeDef_183 S q) hV'
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length)
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length).length le_rfl
  have hTS := aux_lem_10635 h_step_14244 hinv P hmono A B hspec T h_step_44540 S hV hO
    h_step_30676 H h_step_36233 S.boundary.length le_rfl
  have h_step_29302 := aux_lem_10635 h_step_14244 hinv P hmono A B hspec T h_step_44540
    (AuxNs1396.schemeDef_183 S q) hV' h_step_27837 h_step_302 H' h_step_54377 (AuxNs1396.schemeDef_183 S q).boundary.length le_rfl
  rw [h_step_13245] at h_step_29302
  have h_step_42963 := of_sheaf_lem_16 h_step_14244 S hV hO H
    (@hH hV.fld_2769) (auxDef_12949 hinv T A S S.boundary.length) hTS.2.2
    (auxDef_12949 hinv T A S S.boundary.length).length le_rfl
  rw [← AuxNs2495.eq_of_sheaf_lem_16] at h_step_42963
  have h_step_16191 := AuxNs1715.of_sheaf_list_lem_4 h_step_14244 S hV
    (auxDef_12949 hinv T A S S.boundary.length) h_step_49891
    [AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H]
    S.boundary.length h_step_42963
  have h_step_14842 := of_sheaf_lem_16 h_step_14244 (AuxNs1396.schemeDef_183 S q) hV' h_step_27837 H'
    (@h_step_47210 hV'.fld_2769)
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) h_step_29302.2.2
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length).length le_rfl
  rw [← AuxNs2495.eq_of_sheaf_lem_16, h_step_13245] at h_step_14842
  have h_step_32396 := AuxNs1715.of_sheaf_list_lem_4 h_step_14244 (AuxNs1396.schemeDef_183 S q) hV'
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) h_step_28636
    [AuxNs2495.sheafDef_29
      (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) H']
    S.boundary.length h_step_14842
  rw [AuxNs3509.of_sheaf_lem_10, AuxNs3509.of_sheaf_lem_10, h_step_13245]
  have D := (key S.boundary.length le_rfl).schemeDef_24
  have h_step_54474 : (AuxNs3509.sheafListDef_2 S (auxDef_12949 hinv T A S S.boundary.length) h_step_49891
      [AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    le_trans (le_of_sheaf_list_lem h_step_14244 S hV (auxDef_12949 hinv T A S S.boundary.length) h_step_49891
      [AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H]
      S.boundary.length) h_step_30676
  have h_step_1321 := of_scheme_sheaf_lem_84 aux_sym_7472 S q hV'
    (auxDef_12949 hinv T A S S.boundary.length)
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) D
    (aux_sym_9691 h_step_14244 S hV (auxDef_12949 hinv T A S S.boundary.length))
    (aux_sym_9691 h_step_14244 (AuxNs1396.schemeDef_183 S q) hV'
      (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length))
    h_step_49891 h_step_28636
    [AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H]
    S.boundary.length h_step_16191
  have h_step_19272 : (AuxNs3509.sheafListDef_2 (AuxNs1396.schemeDef_183 S q)
      (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) h_step_28636
      (AuxNs1396.sheafListComapDef_4 S q (auxDef_12949 hinv T A S S.boundary.length)
        (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) D
        [AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H])
      S.boundary.length).dim ≤ T.dim :=
    le_trans (le_of_sheaf_list_lem h_step_14244 (AuxNs1396.schemeDef_183 S q) hV'
      (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) h_step_28636 _
      S.boundary.length) h_step_302
  have h_step_26588 := AuxNs1396.sheaf_comap_nonempty_of_list_lem S q
      (auxDef_12949 hinv T A S S.boundary.length)
      (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) D h_step_14244 hinv T P A B 0
      (hspec 0) (fun S' _ i => A i S') (fun _ _ _ => rfl)
      [AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H]
      S.boundary.length
      h_step_49891 h_step_28636 hV hV.one_le_mult hO
      (aux_sym_9691 h_step_14244 S hV (auxDef_12949 hinv T A S S.boundary.length)) hV' h_step_27837
      (aux_sym_9691 h_step_14244 (AuxNs1396.schemeDef_183 S q) hV'
        (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length))
      h_step_54474 (hmono _ _ h_step_54474 h_step_44540) h_step_16191 (by simp)
      (aux_eq_lem_3191 S (auxDef_12949 hinv T A S S.boundary.length) S.boundary.length hTS.1)
      h_step_19272 (hmono _ _ h_step_19272 h_step_44540) h_step_1321 (by simp)
      (aux_eq_lem_3191 (AuxNs1396.schemeDef_183 S q)
        (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) S.boundary.length
        h_step_29302.1)
  have h_step_43024 := of_sheaf_lem_17 h_step_14244 S hV hO H hH
    (auxDef_12949 hinv T A S S.boundary.length) h_step_49891
  have h_step_1520 := of_sheaf_lem_17 h_step_14244 (AuxNs1396.schemeDef_183 S q) hV' h_step_27837 H' h_step_47210
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) h_step_28636
  have h_step_14592 := comap_of_scheme_sheaf_lem_63 h_step_12497 h_step_14244 S hV q
    (auxDef_12949 hinv T A S S.boundary.length)
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) D h_step_49891 h_step_28636
    (AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H) h_step_43024
    [AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H]
    S.boundary.length h_step_16191
  have he := of_sheaf_lem_9 h_step_14244 aux_sym_7472 h_step_366 hinv P hmono A B hspec T h_step_44540
    (AuxNs1396.schemeDef_183 S q) hV' h_step_27837 h_step_302
    (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) h_step_28636 S.boundary.length
    ((AuxNs2495.sheafDef_29 (auxDef_12949 hinv T A S S.boundary.length) H).comap D.auxDef_109)
    (AuxNs2495.sheafDef_29
      (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) H')
    h_step_1321 h_step_32396 h_step_14592 h_step_1520
    (aux_eq_lem_3191 (AuxNs1396.schemeDef_183 S q)
      (auxDef_12949 hinv T A (AuxNs1396.schemeDef_183 S q) S.boundary.length) S.boundary.length h_step_29302.1)
  exact h_step_26588.elim fun D' => AuxNs1146.of_scheme_lem_298 D'.aux_sym_4903 he

end SchemeSheafNs17

end AuxNs6572

end
