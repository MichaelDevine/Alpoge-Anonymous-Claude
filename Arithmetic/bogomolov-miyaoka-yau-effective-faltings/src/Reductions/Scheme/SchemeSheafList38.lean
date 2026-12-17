import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafComapLe
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListEq26
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem of_scheme_sheaf_lem_220 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ μ' : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : μ = μ')
    (c : AuxNs1066 W p N μ Mem Z) : AuxNs1066 W p N μ' Mem Z := by
  subst h
  exact c

private theorem of_scheme_sheaf_lem_224 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : p = p')
    (c : AuxNs1066 W p N μ Mem Z) : AuxNs1066 W p' N μ Mem Z := by
  subst h
  exact c

private theorem i_union_eq_of_scheme_sheaf_lem_2 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs4161 p I m E) (t : ℕ) :
    AuxNs4161.iUnionDef_4 s t
      = ⋃ D ∈ s.boundary t, (↑D.support : Set ↥(s.auxDef_136 t)) := by
  ext x
  rw [AuxNs4161.aux_iff_lem_1651]
  constructor
  · rintro ⟨D, hD, hx⟩
    exact Set.mem_iUnion₂.2 ⟨D, hD, hx⟩
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hx⟩

private theorem list_comap_eq_of_scheme_lem_10 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : AuxStruct155 X}
    (hf : AlgebraicGeometry.Flat g)
    (s : AuxNs3839 q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : AuxNs3524 g s.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (h_step_3918 : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (h_step_41961 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (i : ℕ) (hi : i ≤ s.length) :
    s.boundary i = List.map (fun A => A.comap (s.comapDef_16 D i hi)) (d.aux_sym_5934 E i) := by
  have := hf
  exact AuxNs3839.comap_eq_lem_18 s D h_step_3918 h_step_41961 i hi

private theorem surjective_of_scheme_sheaf_lem_2 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : AuxStruct155 X}
    (hf : AlgebraicGeometry.Flat g) (hs : AlgebraicGeometry.Surjective g)
    (s : AuxNs3839 q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : AuxNs3524 g s.auxDef_2183.toAuxStruct71 d.auxDef_203)
    (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Surjective (s.comapDef_16 D i hi) := by
  have := hf
  have := hs
  exact AuxNs3839.surjective_of_comap_lem s D i hi

theorem comap_i_union_mem_of_scheme_lem {X Y : Scheme.{u}} (f : X ⟶ Y)
    (l : List Y.IdealSheafData) :
    (⋃ J ∈ l.map (fun D => D.comap f), (↑J.support : Set ↥X)) =
      (⇑f) ⁻¹' (⋃ J ∈ l, (↑J.support : Set ↥Y)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, aux_sym_5952, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 aux_sym_5952
    exact Set.mem_preimage.2 (Set.mem_iUnion₂.2
      ⟨D, hD, (AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).mp hx⟩)
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx)
    exact Set.mem_iUnion₂.2
      ⟨D.comap f, List.mem_map.2 ⟨D, hD, rfl⟩,
        (AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).mpr hx⟩

namespace AuxNs2242

private theorem sheaf_mem_of_scheme_list_lem {X : Scheme.{u}} (d : AuxStruct155 X)
    (E E' : List X.IdealSheafData) (h_step_266 : ∀ D ∈ E, D ∈ E') :
    ∀ (t : ℕ) (D : (d.obj t).IdealSheafData), D ∈ d.aux_sym_5934 E t → D ∈ d.aux_sym_5934 E' t := by
  intro t
  induction t with
  | zero =>
      intro D hD
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88] at hD ⊢
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hD
      exact List.mem_map.2 ⟨A, h_step_266 A hA, rfl⟩
  | succ t ih =>
      intro D hD
      rw [AuxStruct155.of_scheme_sheaf_lem_39] at hD ⊢
      rcases List.mem_append.1 hD with hmem | hmem
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hmem
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨A, ih A hA, rfl⟩))
      · exact List.mem_append.2 (Or.inr hmem)

theorem mem_of_sheaf_lem_3 (T : AuxNs6492.{u}) (d : AuxStruct155 T.scheme) (t : ℕ)
    (D : (d.obj t).IdealSheafData)
    (hD : D ∈ d.aux_sym_5934 (AuxNs2495.aux_decl_30 T).boundary t) :
    D ∈ d.aux_sym_5934 T.boundary t := by
  refine sheaf_mem_of_scheme_list_lem d _ _ ?_ t D hD
  intro A hA
  rw [AuxNs2495.aux_ne_lem_35] at hA
  exact (List.mem_filter.1 hA).1

section

variable (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop) (A : ℕ → AuxNs588.{u})
  (B : AuxNs588.{u})

theorem aux_lem_24112 (h_step_14244 : AuxNs2545 hinv P A) (hd : SchemeSheafRingHomStruct4 hinv P A B)
    (T : AuxNs6492.{u}) (h : AuxNs327 P T) (aux_sym_3753 : T.mult = 1)
    (d : AuxStruct155 T.scheme)
    (aux_sym_1068 : d.AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hpb : AuxNs1146 (AuxNs3509.auxDef_11962 T h.valid)
      (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_203 d.auxDef_203)
    (t : ℕ) (ht : t < d.length) :
    AuxNs1066 ((d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183.auxDef_136 t)
      (AuxNs4161.schemeDef_142
        (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183 t)
      ((d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183.ideal t)
      T.mult
      (AuxNs4161.iUnionDef_4
        (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183 t)
      ((d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183.center t) := by
  classical
  have aux_sym_10493 := hd.fld_1475 T h
  have h_step_34953 := hd.aux_sym_3461 T h
  have h_step_36056 : AuxNs3509.auxDef_710 T h.valid = T.ideal :=
    hd.fld_1994 T h.valid aux_sym_3753
  have hmul : AuxNs3509.auxDef_11811 T = T.mult := by
    show auxDef_11915 T.mult = T.mult
    rw [aux_sym_3753]
    exact aux_eq_lem_10377
  have h_step_9309 : AuxNs3524 (AuxNs3509.auxDef_11962 T h.valid)
      (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.toAuxStruct71
      d.auxDef_203 := hpb.schemeDef_24
  have hlen : (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).length = d.length :=
    AuxNs3839.eq_of_comap_lem_6 _ h_step_9309
  have htu : t ≤ (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).length := by omega
  have h_step_40283 : t < (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).length := by omega
  have hN := hd.fld_2806 T h d hpb
  have aux_sym_2075 : ∀ i < d.length, ∃ B',
      schemeSheafComapDef_21 (d.map i) (d.center i) ^ (AuxNs3509.auxDef_11811 T) * B' =
        (d.schemeSheafComapDef_4 (AuxNs3509.auxDef_710 T h.valid) (AuxNs3509.auxDef_11811 T) i).comap
          (d.map i) := by
    rw [h_step_36056, hmul]
    exact aux_sym_1068.1
  have aux_sym_8526 := AuxNs3839.comap_eq_of_sheaf_lem_8
    (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)) h_step_9309 aux_sym_2075 t htu
  have h_step_46732 := AuxNs3839.comap_eq_lem_13
    (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)) h_step_9309 t h_step_40283
  have aux_sym_7917 := list_comap_eq_of_scheme_lem_10 aux_sym_10493
    (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)) h_step_9309 hN.1 hN.2 t htu
  have h_step_33749 := le_of_scheme_lem_16 (AuxNs3509.auxDef_11962 T h.valid)
    (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.toAuxStruct71 d.auxDef_203
    (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.toAuxStruct71.length
    (fun i hi => h_step_9309.comp i hi) h_step_9309.comp_zero (fun i hi => h_step_9309.pullback i hi) t
    (AuxNs3839.le_of_scheme_sheaf_lem_31 _ htu)
  have hw : (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.aux_sym_535 t ≫
      AuxNs3509.auxDef_11962 T h.valid =
      h_step_9309.comp t (AuxNs3839.le_of_scheme_sheaf_lem_31 _ htu) ≫ d.proj t := by
    rw [← AuxStruct155.aux_eq_lem_9420]
    exact h_step_33749.w.symm
  have hw' : (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.aux_sym_535 t ≫
      AuxNs3509.auxDef_11962 T h.valid =
      ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).comapDef_16 h_step_9309 t htu) ≫
        d.proj t := hw
  have hcs := AuxNs3509.aux_eq_lem_633 T h.valid
  have e1 : (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.aux_sym_535 t ≫
      (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535 =
      ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).comapDef_16 h_step_9309 t htu) ≫
        (d.proj t ≫ T.aux_sym_535) :=
    (congrArg (fun φ =>
        (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.aux_sym_535 t ≫ φ)
        hcs).trans
      (((Category.assoc _ _ _).symm).trans
        ((congrArg (fun φ => φ ≫ T.aux_sym_535) hw').trans (Category.assoc _ _ _)))
  have hci : d.schemeSheafComapDef_4 (AuxNs3509.auxDef_710 T h.valid)
      (AuxNs3509.auxDef_9862 T h.valid).mult t = d.schemeSheafComapDef_4 T.ideal T.mult t := by
    rw [h_step_36056, AuxNs3509.aux_eq_lem_7430, hmul]
  have e2 : (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.ideal t =
      (((d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183.ideal t).comap
        ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).comapDef_16 h_step_9309 t htu)) := by
    simp only [AuxNs3839.aux_eq_lem_8688, AuxStruct155.aux_eq_lem_14326]
    exact aux_sym_8526.trans (congrArg (fun J => J.comap
      ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).comapDef_16 h_step_9309 t htu)) hci)
  have aux_sym_7858 : (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.center t =
      (((d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183.center t).comap
        ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).comapDef_16 h_step_9309 t htu)) := by
    simp only [AuxNs3839.aux_eq_lem_8556, AuxStruct155.aux_eq_lem_13487]
    exact h_step_46732
  have aux_sym_755 : AuxNs4161.iUnionDef_4
      (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183 t =
      ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).comapDef_16 h_step_9309 t htu) ⁻¹'
        AuxNs4161.iUnionDef_4
          (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183 t := by
    simp only [i_union_eq_of_scheme_sheaf_lem_2, AuxNs3839.aux_eq_lem_1314,
      AuxStruct155.aux_eq_lem_11184]
    rw [aux_sym_7917]
    exact comap_i_union_mem_of_scheme_lem _ _
  have hp : AuxNs4161.schemeDef_142
      (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183 t
      = d.proj t ≫ T.aux_sym_535 := by
    simp only [AuxNs4161.aux_eq_lem_10800, AuxNs3839.aux_eq_lem_9523,
      AuxStruct155.aux_eq_lem_5325]
    rfl
  refine of_scheme_sheaf_lem_224 hp.symm ?_
  refine hd.scheme_fld_26 T.base
      ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).obj t) _ _
      ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).comapDef_16 h_step_9309 t htu) ?_ ?_
      _ _ _ _ ?_
  · exact hd.fld_525 T h d h_step_9309 t htu
  · exact surjective_of_scheme_sheaf_lem_2 aux_sym_10493 h_step_34953
      (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)) h_step_9309 t htu
  · have hc : AuxNs1066
        ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.auxDef_136 t)
        ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.aux_sym_535 t ≫
          (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535)
        ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.ideal t) 1
        (AuxNs4161.iUnionDef_4
          (AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183 t)
        ((AuxNs3509.auxDef_5696 T h.valid hinv (auxDef_658 A T)).auxDef_2183.center t) :=
      h_step_14244.cert T h aux_sym_3753 t h_step_40283
    rw [e1, e2, aux_sym_7858, aux_sym_755] at hc
    exact of_scheme_sheaf_lem_220 aux_sym_3753.symm hc

theorem aux_lem_939 (h_step_14244 : AuxNs2545 hinv P A) (hd : SchemeSheafRingHomStruct4 hinv P A B)
    (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) (hdim : P T.dim)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (t : ℕ) (ht : t < (auxDef_12531 hinv A T).length) :
    AuxNs1066 ((auxDef_12531 hinv A T).auxDef_136 t)
      (AuxNs4161.schemeDef_142 (auxDef_12531 hinv A T) t)
      ((auxDef_12531 hinv A T).ideal t)
      T.mult
      (AuxNs4161.iUnionDef_4 (auxDef_12531 hinv A T) t)
      ((auxDef_12531 hinv A T).center t) := by
  classical
  rcases Nat.lt_or_ge T.mult 2 with aux_sym_3668 | aux_sym_3668
  · have aux_sym_3753 : T.mult = 1 := le_antisymm (by omega) aux_sym_6589.one_le_mult
    by_cases hemp : aux_sym_2398 T.ideal T.mult = ∅
    · have h0 := aux_eq_zero_lem_1807 hinv P A T aux_sym_6589 hdim h_step_26621 hemp
      omega
    · have hyp : AuxNs327 P T := ⟨hdim, h_step_26621, Set.nonempty_iff_ne_empty.2 hemp, aux_sym_6589⟩
      obtain ⟨d, hm', h_step_55771, heq⟩ := aux_exists_lem_171 hinv P A B h_step_14244 hd T hyp
      have h_step_30126 : (AuxNs2495.aux_decl_30 T).mult = 1 := by
        rw [AuxNs2495.aux_eq_lem_3789]; exact aux_sym_3753
      have h_step_29143 : AuxNs327 P (AuxNs2495.aux_decl_30 T) := hyp.aux_decl_30 hd
      have h_step_40862 := hd.aux_sym_8225 (AuxNs2495.aux_decl_30 T) h_step_29143 d h_step_55771
      have h_step_36056 : AuxNs3509.auxDef_710 (AuxNs2495.aux_decl_30 T) h_step_29143.valid =
          (AuxNs2495.aux_decl_30 T).ideal :=
        hd.fld_1994 (AuxNs2495.aux_decl_30 T) h_step_29143.valid h_step_30126
      have hmul : AuxNs3509.auxDef_11811 (AuxNs2495.aux_decl_30 T)
          = (AuxNs2495.aux_decl_30 T).mult := by
        show auxDef_11915 (AuxNs2495.aux_decl_30 T).mult = (AuxNs2495.aux_decl_30 T).mult
        rw [h_step_30126]
        exact aux_eq_lem_10377
      rw [h_step_36056, hmul] at h_step_40862
      have h_step_6761 : t < d.length := by
        rw [heq] at ht
        rw [AuxNs3839.aux_eq_lem_10399, AuxStruct155.aux_eq_lem_13671] at ht
        exact ht
      have h_step_35614 := aux_lem_24112 hinv P A B h_step_14244 hd (AuxNs2495.aux_decl_30 T) h_step_29143 h_step_30126 d
        h_step_40862 h_step_55771 t h_step_6761
      have hsub : AuxNs4161.iUnionDef_4
          (d.schemeSheafListDef_44 (AuxNs2495.aux_decl_30 T).aux_sym_535 (AuxNs2495.aux_decl_30 T).ideal
            (AuxNs2495.aux_decl_30 T).mult (AuxNs2495.aux_decl_30 T).boundary h_step_40862).auxDef_2183 t ⊆
          AuxNs4161.iUnionDef_4
            (d.schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary hm').auxDef_2183 t := by
        simp only [i_union_eq_of_scheme_sheaf_lem_2, AuxNs3839.aux_eq_lem_1314,
          AuxStruct155.aux_eq_lem_11184]
        intro x hx
        obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨D, mem_of_sheaf_lem_3 T d t D hD, hxD⟩
      have hfin := of_scheme_sheaf_lem_126 hsub h_step_35614
      rw [heq]
      exact of_scheme_sheaf_lem_220 (AuxNs2495.aux_eq_lem_3789 T) hfin
  · exact AuxNs1066.of_scheme_sheaf_lem_303 _ _ _ _ _ _ aux_sym_3668

end

end AuxNs2242

end AuxNs6572
