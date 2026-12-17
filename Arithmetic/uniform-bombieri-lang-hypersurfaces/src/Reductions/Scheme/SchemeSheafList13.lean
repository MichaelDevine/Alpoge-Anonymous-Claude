import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafOption2
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListDefs9
import Reductions.Scheme.SchemeSheafList26
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafIdealEq11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListEq12
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def auxDef_9823 {k : Type u} [Field k] (D : AuxNs4521.{u} k) : Prop :=
  AuxNs1066 D.aux_sym_7690 D.aux_sym_535 D.ideal 1 D.auxDef_5353 D.center

theorem aux_lem_12091 (k : Type u) [Field k] :
    schemeDef_99 (fun D : AuxNs4521.{u} k => auxDef_9823 D) := by
  intro D A e hD
  show AuxNs1066 (D.aux_sym_166 e).aux_sym_7690 (D.aux_sym_166 e).aux_sym_535 (D.aux_sym_166 e).ideal 1
      (D.aux_sym_166 e).auxDef_5353 (D.aux_sym_166 e).center
  rw [AuxNs4521.eq_of_scheme_lem_331, AuxNs4521.comap_eq_of_scheme_lem_38, AuxNs4521.comap_eq_of_scheme_lem_15,
    AuxNs4521.eq_of_scheme_lem_380]
  exact AuxNs1066.comap_of_scheme_sheaf_lem_55 e hD

namespace AuxNs1715

def auxDef_12614 (hinv : SchemeSheafListStruct6.{u}) (A : ℕ → AuxNs588.{u}) (P : ℕ → Prop)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T) : Prop :=
  ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535),
    ∀ aux_sym_1068 : (AuxStruct155.auxDef_8343 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).AuxNs5738
        ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
          (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
        ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
        (AuxNs3509.auxDef_9862 T h.valid).mult
        ((auxDef_4966 T h.valid hinv A).boundary (auxDef_4966 T h.valid hinv A).length),
      ∀ i < (A 0 (auxDef_13031 T h.valid hinv A hft)).length,
        auxDef_9823
          ((sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid)
              (auxDef_4966 T h.valid hinv A) hft
              [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
                (AuxNs3509.sheafDef_10 T h.valid)]
              (AuxNs3509.auxDef_9862 T h.valid).boundary.length
              (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068).aux_sym_8607 i)

private theorem mem_of_scheme_sheaf_lem_25 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : AuxNs3839 p I m E) (D : (u.obj 0).IdealSheafData) (C : X.IdealSheafData)
    (hC : C ∈ E) (hD : D = C.comap u.toAuxStruct155.isoZero.hom) :
    D ∈ u.boundary 0 := by
  subst hD
  rw [u.boundary_zero]
  exact List.mem_map.2 ⟨C, hC, rfl⟩

private theorem mem_of_scheme_sheaf_lem_32 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : AuxNs3839 p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    {t : ℕ} (ht : t < u.length) (x : ↥(u.obj (t + 1)))
    (hx : ∃ J ∈ u.boundary t, (u.map t) x ∈ (J.support : Set ↥(u.obj t))) :
    ∃ J ∈ u.boundary (t + 1), x ∈ (J.support : Set ↥(u.obj (t + 1))) := by
  obtain ⟨J, aux_sym_5952, hJx⟩ := hx
  have h1 : x ∈ ⇑(u.map t) ⁻¹' (⋃ C ∈ u.boundary t, (C.support : Set ↥(u.obj t))) := by
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨J, aux_sym_5952, hJx⟩
  have h2 := u.i_union_mem_lem_4 hN ht h1
  simp only [Set.mem_iUnion, exists_prop] at h2
  exact h2

private theorem le_of_scheme_sheaf_lem_72 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : AuxNs3839 p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (aux_sym_5024 : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t))) :
    ∀ t, t ≤ u.length → ∀ x : ↥(u.obj t), x ∈ ((D t).support : Set ↥(u.obj t)) →
      ∃ J ∈ u.boundary t, x ∈ (J.support : Set ↥(u.obj t)) := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      exact ⟨D 0, hD0, hx⟩
  | succ n ih =>
      intro hn x hx
      have hn' : n < u.length := hn
      exact mem_of_scheme_sheaf_lem_32 u hN hn' x (ih (le_of_lt hn') _ (aux_sym_5024 n hn' x hx))

private theorem lt_of_scheme_sheaf_lem_15 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : AuxNs3839 p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (aux_sym_5024 : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t)))
    (aux_sym_4296 : ∀ t, t < u.length →
      ((u.center t).support : Set ↥(u.obj t)) ⊆ ((D t).support : Set ↥(u.obj t))) :
    ∀ i < u.length, auxDef_9823 (u.aux_sym_8607 i) := by
  intro i hi
  refine AuxNs1066.ctorSchemeSheaf_3 ?_
  intro x hx
  have hx' : x ∈ ((u.center i).support : Set ↥(u.obj i)) := hx
  obtain ⟨J, aux_sym_5952, hJx⟩ := le_of_scheme_sheaf_lem_72 u hN D hD0 aux_sym_5024 i (le_of_lt hi) x (aux_sym_4296 i hi hx')
  exact (AuxNs4521.aux_iff_lem_1844 (u.aux_sym_8607 i) x).2 ⟨J, aux_sym_5952, hJx⟩

private theorem aux_lt_lem_673 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (j : ℕ) (hspec : AuxNs6162 P j (A j) B)
    (T S : AuxNs6492.{u}) (hV : S.AuxNs91) (hdim : S.dim ≤ T.dim) (h_step_44540 : P T.dim)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hj : j < S.boundary.length)
    (hs : ∀ i < s.length, auxDef_9823 (s.aux_sym_8607 i)) :
    ∀ i < (AuxNs2495.sheafDef_19 hinv T (AuxNs2242.auxDef_658 A T) S s [] 0 j).length,
      auxDef_9823
        ((AuxNs2495.sheafDef_19 hinv T (AuxNs2242.auxDef_658 A T) S s [] 0
          j).aux_sym_8607 i) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535) :=
    aux_lem_32272 h_step_14244 S hV s s.length le_rfl
  have h_step_42061 : AuxNs918 (s.proj s.length ≫ S.aux_sym_535) (s.boundary s.length) := by
    have h0 := (h_step_14244.h_step_16567 S hV s.auxDef_2183 s.length le_rfl).aux_sym_2968
    rw [AuxNs6492.aux_eq_lem_4739, AuxNs6492.aux_eq_lem_3343,
      AuxNs3839.aux_eq_lem_1919, AuxNs3839.aux_eq_lem_1314] at h0
    exact h0
  have h_step_52795 : AuxNs918 (s.proj s.length ≫ S.aux_sym_535)
      ([] ++ (s.boundary s.length).drop 0) := by
    rw [List.nil_append, List.drop_zero]
    exact h_step_42061
  have hVc : (AuxNs3509.sheafListDef_2 S s hft [] 0).AuxNs91 :=
    of_sheaf_list_lem_4 h_step_14244 S hV s hft [] 0 h_step_52795
  have h_step_49794 : (AuxNs3509.sheafListDef_2 S s hft [] 0).dim ≤ T.dim :=
    h_step_14244.le_of_sheaf_list_lem_5 hV s hft [] 0 hdim
  have h_step_29835 : P (AuxNs3509.sheafListDef_2 S s hft [] 0).dim := hmono _ _ h_step_49794 h_step_44540
  have hbl : (s.boundary s.length).length = S.boundary.length + s.length :=
    AuxNs3839.aux_eq_lem_52 s s.length le_rfl
  have h_step_19445 : j < ([] ++ (s.boundary s.length).drop 0).length := by
    simp only [List.nil_append, List.drop_zero, hbl]
    omega
  have hsep : ∀ C ∈ (s.boundary s.length).take 0,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (C.support : Set ↥(s.obj s.length)) = ∅ := by
    intro C hC
    simp at hC
  have h_step_39395 := AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S hV hV.one_le_mult hO s hft [] 0 hVc
  have h_step_35767 := AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S hV hV.one_le_mult hO s hft [] 0 hVc
  have h_step_47315 : j < (AuxNs3509.sheafListDef_2 S s hft [] 0).boundary.length := by
    rw [AuxNs3509.eq_of_sheaf_list_lem]
    exact h_step_19445
  obtain ⟨aux_sym_4569, bv, -, hD0, aux_sym_4296, hbt, h_step_51513, -, -⟩ :=
    hspec.shape (AuxNs3509.sheafListDef_2 S s hft [] 0) hVc h_step_29835 h_step_39395 h_step_35767 h_step_47315
  obtain ⟨aux_sym_1068, heq, -⟩ :=
    AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P A B j hspec
      (AuxNs2242.auxDef_658 A T) (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [] 0 hft
      h_step_49794 h_step_29835 hVc h_step_19445 hsep
  rw [heq]
  intro i hi
  refine AuxNs3839.aux_lem_3789 s _ hinv (fun aux_sym_4596 => auxDef_9823 aux_sym_4596)
    (aux_lem_12091 S.base) hs ?_ i hi
  have h_step_8698 : (AuxNs3509.sheafListDef_2 S s hft [] 0).boundary = s.boundary s.length := by
    rw [AuxNs3509.eq_of_sheaf_list_lem]
    simp
  have h_step_26774 : (AuxNs3509.sheafListDef_2 S s hft [] 0).boundary.get ⟨j, h_step_47315⟩ ∈
      s.boundary s.length := by
    rw [← h_step_8698]
    exact List.getElem_mem h_step_47315
  refine lt_of_scheme_sheaf_lem_15 _ ?_ aux_sym_4569 ?_ ?_ ?_
  · intro n hn
    exact of_sheaf_list_lem_37 h_step_14244 S hV s hft [] 0 hVc
      (A j (AuxNs3509.sheafListDef_2 S s hft [] 0)) n hn
  · exact mem_of_scheme_sheaf_lem_25
      ((AuxStruct155.auxDef_8343 (A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).toAuxStruct71).schemeSheafListDef_44
        (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult (s.boundary s.length) aux_sym_1068)
      (aux_sym_4569 0) ((AuxNs3509.sheafListDef_2 S s hft [] 0).boundary.get ⟨j, h_step_47315⟩) h_step_26774 hD0
  · intro n hn x hx
    by_cases aux_sym_989 : bv = true ∧ n = 0
    · have h_step_17732 : aux_sym_4569 (n + 1) = (aux_sym_4569 n).comap
          ((A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).aux_sym_1013 n) := by
        obtain ⟨h_step_45816, rfl⟩ := aux_sym_989
        exact (hbt h_step_45816).2.2
      rw [h_step_17732] at hx
      have hx2 : x ∈ ((aux_sym_4569 n).comap
          ((A j (AuxNs3509.sheafListDef_2 S s hft [] 0)).aux_sym_1013 n)).support := hx
      exact (comap_iff_of_scheme_sheaf_lem_3 _ _ x).1 hx2
    · rw [h_step_51513 n hn aux_sym_989] at hx
      exact subset_of_scheme_sheaf_lem_28 _ _ _ hx
  · exact aux_sym_4296

theorem aux_lem_5999 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T)
    (h_step_35614 : auxDef_12614 hinv A P T h) (h_step_609 : T.mult = 1) (t : ℕ)
    (ht : t <
      (AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).length) :
    AuxNs1066
      ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).auxDef_2183.auxDef_136 t)
      ((AuxNs3509.auxDef_5696 T h.valid hinv
          (AuxNs2242.auxDef_658 A T)).auxDef_2183.aux_sym_535 t ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
      ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).auxDef_2183.ideal t) 1
      ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).auxDef_2183.iUnionDef_4 t)
      ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).auxDef_2183.center t) := by
  have hV : (AuxNs3509.auxDef_9862 T h.valid).AuxNs91 := aux_lem_16126 h_step_14244 P T h
  have hO := aux_le_lem_4753 h_step_14244 P T h
  have h_step_30676 : (AuxNs3509.auxDef_9862 T h.valid).dim ≤ T.dim :=
    h_step_14244.aux_le_lem_6586 T h.valid
  have main : ∀ j : ℕ, j ≤ (AuxNs3509.auxDef_9862 T h.valid).boundary.length →
      ∀ i < (AuxNs2495.auxDef_1477 hinv T (AuxNs2242.auxDef_658 A T)
          (AuxNs3509.auxDef_9862 T h.valid) j).length,
        auxDef_9823 ((AuxNs2495.auxDef_1477 hinv T (AuxNs2242.auxDef_658 A T)
          (AuxNs3509.auxDef_9862 T h.valid) j).aux_sym_8607 i) := by
    intro j
    induction j with
    | zero =>
        intro _ i hi
        rw [AuxNs3509.aux_lem_2755] at hi
        exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
        intro hn
        have hnlt : n < (AuxNs3509.auxDef_9862 T h.valid).boundary.length := hn
        rw [AuxNs3509.aux_lem_18004]
        exact aux_lt_lem_673 h_step_14244 hinv P hmono A B n (hspec n) T
          (AuxNs3509.auxDef_9862 T h.valid) hV h_step_30676 h.fld_1950 hO _ hnlt
          (ih (le_of_lt hnlt))
  obtain ⟨hft, -, -, aux_sym_1068, heq, -⟩ := aux_le_lem_5160 h_step_14244 hinv P hmono A B hspec T h
  have key : ∀ i < (AuxNs3509.auxDef_5696 T h.valid hinv
      (AuxNs2242.auxDef_658 A T)).length,
      auxDef_9823 ((AuxNs3509.auxDef_5696 T h.valid hinv
        (AuxNs2242.auxDef_658 A T)).aux_sym_8607 i) := by
    rw [heq]
    intro i hi
    exact AuxNs3839.aux_lem_3789 _ _ hinv (fun aux_sym_4596 => auxDef_9823 aux_sym_4596)
      (aux_lem_12091 (AuxNs3509.auxDef_9862 T h.valid).base)
      (main _ le_rfl) (h_step_35614 hft aux_sym_1068) i hi
  have hk := key t ht
  unfold auxDef_9823 at hk
  rw [AuxNs3839.aux_eq_lem_13431] at hk
  rw [AuxNs3839.aux_eq_lem_9523]
  exact hk

end AuxNs1715

end AuxNs6572

end
