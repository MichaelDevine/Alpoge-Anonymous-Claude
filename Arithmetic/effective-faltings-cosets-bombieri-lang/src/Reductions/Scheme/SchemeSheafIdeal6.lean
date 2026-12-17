import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList54
import Reductions.Scheme.SchemeSheafComapEq15
import Reductions.Scheme.SchemeISupMem
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset8
import Reductions.Scheme.SchemeSheafIdeal20
import Reductions.Scheme.SchemeSheafComapEq17
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

abbrev schemeSheafDef_68 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) : AuxNs6492.{u} :=
  { base := k, scheme := Y, aux_sym_535 := q, ideal := J, mult := 1, boundary := [] }

@[simp] theorem eq_of_scheme_sheaf_lem_132 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (schemeSheafDef_68 k Y q J).scheme = Y := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_319 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (schemeSheafDef_68 k Y q J).aux_sym_535 = q := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_315 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (schemeSheafDef_68 k Y q J).ideal = J := rfl

def schemeDef_8 {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ x : X', ∃ (W : X'.Opens) (_ : x ∈ W) (n : ℕ), Nonempty (AuxNs4495 p W n)

private theorem scheme_sheaf_le_of_ideal_lem {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop J := by
  intro U
  exact Ideal.map_mono h

theorem AuxNs4495.le_of_scheme_finset_lem {Y : Scheme.{u}} {k : Type u} [Field k]
    {p : Y ⟶ Spec (CommRingCat.of k)} {U : Y.Opens} {m : ℕ} (ch : AuxNs4495 p U m)
    {S S' : Finset (Fin m)} (h : S ⊆ S') :
    ch.finsetDef_119 S ≤ ch.finsetDef_119 S' := by
  simp only [AuxNs4495.comap_eq_of_scheme_finset_lem_2, scheme_sheaf_of_finset_lem]
  apply Scheme.IdealSheafData.comap_mono
  apply scheme_sheaf_le_of_ideal_lem
  apply Ideal.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.mpr (h (Finset.mem_coe.mp hi)), rfl⟩

private theorem scheme_eq_lem_52 {X X' : Scheme.{u}} (τ : X ⟶ X') [IsClosedImmersion τ] :
    (↑(Scheme.Hom.ker τ).support : Set X') = Set.range τ.base := by
  have h1 : ∀ z, ((AuxNs6572.schemeDef_78 τ).hom ≫ τ).base z
      = (Scheme.Hom.ker τ).subschemeι.base z := by
    intro z
    rw [AuxNs6572.scheme_eq_lem_87 τ]
  have h2 : ∀ x, ((AuxNs6572.schemeDef_78 τ).inv ≫ (Scheme.Hom.ker τ).subschemeι).base x
      = τ.base x := by
    intro x
    rw [AuxNs6572.scheme_eq_lem_51 τ]
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact ⟨(AuxNs6572.schemeDef_78 τ).hom.base z, h1 z⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨(AuxNs6572.schemeDef_78 τ).inv.base x, h2 x⟩

theorem eq_of_scheme_lem_153 {X X' : Scheme.{u}} (τ : X ⟶ X')
    [IsClosedImmersion τ] (U : X'.Opens) (h : ∀ x : X, τ.base x ∉ U) :
    schemeSheafComapDef_13 τ.ker U = ⊤ := by
  rw [comap_eq_of_scheme_sheaf_lem_196, Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10, comap_eq_of_scheme_sheaf_lem_187,
    scheme_eq_lem_52 τ]
  refine Set.subset_empty_iff.mp ?_
  rintro y ⟨x, hx⟩
  refine absurd ?_ (h x)
  rw [hx]
  exact y.2

structure SchemeFinsetCardStruct {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Type u where
  fld_601 : X'.Opens
  fld_2854 : IsAffineOpen fld_601
  fld_433 : ℕ
  aux_sym_7565 : AuxNs4495 p fld_601 fld_433
  finset_fld_3 : Finset (Fin fld_433)
  card_fld_7 : finset_fld_3.card = c
  coord : Fin fld_433
  aux_sym_4821 : coord ∈ finset_fld_3
  fld_2824 : schemeSheafComapDef_13 τ.ker fld_601 = aux_sym_7565.finsetDef_119 finset_fld_3

private theorem comap_eq_of_finset_lem_6 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (ch : AuxNs4495 p U m)
    (h : V ≤ U) (S : Finset (Fin m)) :
    (ch.aux_decl_105 h).finsetDef_119 S = (ch.finsetDef_119 S).comap (X.homOfLE h) := by
  simp only [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.aux_lem_442]
  rw [Scheme.IdealSheafData.comap_comp]

theorem mem_of_scheme_lem_28 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) (hc : 1 ≤ c)
    (hcodim : schemeFinsetCardDef p τ c) :
    ∀ x : X, ∃ A : SchemeFinsetCardStruct p τ c, τ.base x ∈ A.fld_601 := by
  intro x
  obtain ⟨U, hxU, m, ch, S, hcard, aux_sym_5181⟩ := hcodim x
  obtain ⟨V, hxV, hVU⟩ := AlgebraicGeometry.Scheme.le_of_scheme_lem_33 hxU
  have h_step_50788 : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j, hj⟩ := h_step_50788
  refine ⟨⟨(V : X'.Opens), V.2, m, ch.aux_decl_105 hVU, S, hcard, j, hj, ?_⟩, hxV⟩
  rw [comap_eq_of_scheme_sheaf_lem_30 (Scheme.Hom.ker τ) hVU, aux_sym_5181,
    comap_eq_of_finset_lem_6 ch hVU S]

structure SchemeStruct11 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') : Type u where
  fld_601 : X'.Opens
  fld_2854 : IsAffineOpen fld_601
  fld_433 : ℕ
  aux_sym_7565 : AuxNs4495 p fld_601 fld_433
  not_mem : ∀ x : X, τ.base x ∉ fld_601

theorem mem_of_scheme_lem_12 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') [IsClosedImmersion τ]
    (h_step_56079 : schemeDef_8 p) (y : X') (hy : ∀ x : X, τ.base x ≠ y) :
    ∃ F : SchemeStruct11 p τ, y ∈ F.fld_601 := by
  obtain ⟨W, h_step_4077, n, ⟨ch⟩⟩ := h_step_56079 y
  have hclosed : IsClosed (Set.range τ.base) := by
    rw [← scheme_eq_lem_52 τ]
    exact (Scheme.Hom.ker τ).support.2
  have hopen : IsOpen ((W : Set X') ∩ (Set.range τ.base)ᶜ) :=
    W.isOpen.inter hclosed.isOpen_compl
  have h_step_121 : y ∉ Set.range τ.base := by
    rintro ⟨x, hx⟩
    exact hy x hx
  set O : X'.Opens := ⟨(W : Set X') ∩ (Set.range τ.base)ᶜ, hopen⟩
  have h_step_33697 : y ∈ O := Set.mem_inter h_step_4077 h_step_121
  obtain ⟨U, hyU, h_step_38500⟩ := AlgebraicGeometry.Scheme.le_of_scheme_lem_33 h_step_33697
  have hUW : (U : X'.Opens) ≤ W := by
    intro z hz
    exact (h_step_38500 hz).1
  refine ⟨⟨(U : X'.Opens), U.2, n, ch.aux_decl_105 hUW, ?_⟩, hyU⟩
  intro x hx
  exact (h_step_38500 hx).2 ⟨x, rfl⟩

def schemeDef_248 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeFinsetCardStruct p τ c) (B : β → SchemeStruct11 p τ) : α ⊕ β → X'.Opens
  | Sum.inl a => (A a).fld_601
  | Sum.inr b => (B b).fld_601

@[simp] theorem eq_of_scheme_lem_32 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeFinsetCardStruct p τ c) (B : β → SchemeStruct11 p τ) (a : α) :
    schemeDef_248 A B (Sum.inl a) = (A a).fld_601 := rfl

@[simp] theorem eq_of_scheme_lem_319 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeFinsetCardStruct p τ c) (B : β → SchemeStruct11 p τ) (b : β) :
    schemeDef_248 A B (Sum.inr b) = (B b).fld_601 := rfl

def schemeSheafDef_73 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeFinsetCardStruct p τ c) (B : β → SchemeStruct11 p τ) :
    (i : α ⊕ β) → (schemeDef_248 A B i).toScheme.IdealSheafData
  | Sum.inl a => (A a).aux_sym_7565.finsetDef_119 {(A a).coord}
  | Sum.inr _ => ⊤

theorem eq_of_scheme_lem_230 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeFinsetCardStruct p τ c) (B : β → SchemeStruct11 p τ) (a : α) :
    schemeSheafDef_73 A B (Sum.inl a) = (A a).aux_sym_7565.finsetDef_119 {(A a).coord} := rfl

theorem eq_of_scheme_lem_101 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeFinsetCardStruct p τ c) (B : β → SchemeStruct11 p τ) (b : β) :
    schemeSheafDef_73 A B (Sum.inr b) = ⊤ := rfl

structure AuxNs3876 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (I : X.IdealSheafData) (c : ℕ) :
    Type (u + 1) where
  fld_1085 : AuxNs2495.AuxNs2538 (schemeSheafDef_68 k X' p (schemeSheafDef_75 τ I))
  covers : iSup fld_1085.fld_601 = ⊤
  fld_2854 : ∀ i : fld_1085.idx, IsAffineOpen (fld_1085.fld_601 i)
  fld_1158 : ∀ i : fld_1085.idx, ∃ n : ℕ,
    Nonempty (AuxNs4495 p (fld_1085.fld_601 i) n)
  aux_sym_10294 : ∀ i : fld_1085.idx, fld_1085.aux_sym_1279 i = ⊤ ∨
    ∃ (n : ℕ) (ch : AuxNs4495 p (fld_1085.fld_601 i) n) (j : Fin n),
      fld_1085.aux_sym_1279 i = ch.finsetDef_119 {j}
  adapted : ∀ i : fld_1085.idx,
    (fld_1085.aux_sym_1279 i = ⊤ ∧ ∀ x : X, τ.base x ∉ fld_1085.fld_601 i) ∨
    ∃ (n : ℕ) (ch : AuxNs4495 p (fld_1085.fld_601 i) n) (S : Finset (Fin n)) (j : Fin n),
      S.card = c ∧ j ∈ S ∧
        schemeSheafComapDef_13 τ.ker (fld_1085.fld_601 i) = ch.finsetDef_119 S ∧
        fld_1085.aux_sym_1279 i = ch.finsetDef_119 {j}

theorem nonempty_of_scheme_sheaf_lem_9 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : schemeFinsetCardDef p τ c) (h_step_56079 : schemeDef_8 p) :
    Nonempty (AuxNs3876 p τ I c) := by
  classical
  have h_step_28924 : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of k))) := by
    have h := (AlgebraicGeometry.isAffineOpen_top (Spec (CommRingCat.of k))).isCompact
    rwa [TopologicalSpace.Opens.coe_top] at h
  have h_step_37113 : IsCompact (Set.univ : Set ↥X') := by
    have h := AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ h_step_28924
    rwa [Set.preimage_univ] at h
  have hcover : ∀ y : ↥X', ∃ q : SchemeFinsetCardStruct p τ c ⊕ SchemeStruct11 p τ,
      y ∈ schemeDef_248 (fun a : SchemeFinsetCardStruct p τ c => a) (fun b : SchemeStruct11 p τ => b) q := by
    intro y
    by_cases hy : ∃ x : ↥X, τ.base x = y
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨A, hA⟩ := mem_of_scheme_lem_28 p τ c hc hcodim x
      refine ⟨Sum.inl A, ?_⟩
      rw [← hx]
      exact hA
    · push Not at hy
      obtain ⟨F, hF⟩ := mem_of_scheme_lem_12 p τ h_step_56079 y hy
      exact ⟨Sum.inr F, hF⟩
  have hsub : (Set.univ : Set ↥X') ⊆
      ⋃ q : SchemeFinsetCardStruct p τ c ⊕ SchemeStruct11 p τ,
        ((schemeDef_248 (fun a : SchemeFinsetCardStruct p τ c => a) (fun b : SchemeStruct11 p τ => b) q :
          X'.Opens) : Set ↥X') := by
    intro y _
    obtain ⟨q, hq⟩ := hcover y
    exact Set.mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht⟩ := h_step_37113.elim_finite_subcover
    (fun q : SchemeFinsetCardStruct p τ c ⊕ SchemeStruct11 p τ =>
      ((schemeDef_248 (fun a : SchemeFinsetCardStruct p τ c => a) (fun b : SchemeStruct11 p τ => b) q :
        X'.Opens) : Set ↥X'))
    (fun q => (schemeDef_248 (fun a : SchemeFinsetCardStruct p τ c => a) (fun b : SchemeStruct11 p τ => b) q).isOpen)
    hsub
  refine ⟨⟨⟨{ q : SchemeFinsetCardStruct p τ c ⊕ SchemeStruct11 p τ // q ∈ t }, inferInstance,
    fun q => schemeDef_248 (fun a : SchemeFinsetCardStruct p τ c => a) (fun b : SchemeStruct11 p τ => b) q.1,
    fun q => schemeSheafDef_73 (fun a : SchemeFinsetCardStruct p τ c => a)
      (fun b : SchemeStruct11 p τ => b) q.1⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨q, hqt, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨q, hqt⟩, hq⟩
  · rintro ⟨A | F, _⟩
    · exact A.fld_2854
    · exact F.fld_2854
  · rintro ⟨A | F, _⟩
    · exact ⟨A.fld_433, ⟨A.aux_sym_7565⟩⟩
    · exact ⟨F.fld_433, ⟨F.aux_sym_7565⟩⟩
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.fld_433, A.aux_sym_7565, A.coord, rfl⟩
    · exact Or.inl rfl
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.fld_433, A.aux_sym_7565, A.finset_fld_3, A.coord, A.card_fld_7, A.aux_sym_4821,
        A.fld_2824, rfl⟩
    · exact Or.inl ⟨rfl, F.not_mem⟩

def schemeSheafDef_77 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : schemeFinsetCardDef p τ c) (h_step_56079 : schemeDef_8 p) :
    AuxNs3876 p τ I c :=
  (nonempty_of_scheme_sheaf_lem_9 p τ I c hc hcodim h_step_56079).some

namespace AuxNs3876

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev proj (C : AuxNs3876 p τ I c) : C.fld_1085.aux_sym_134 ⟶ X' :=
  C.fld_1085.auxDef_6827

@[simp] theorem aux_eq_lem_51 (C : AuxNs3876 p τ I c) :
    C.proj = C.fld_1085.auxDef_6827 := rfl

theorem aux_lem_17819 (C : AuxNs3876 p τ I c) : IsAffine C.fld_1085.aux_sym_134 :=
  AuxNs2495.AuxNs2538.aux_lem_17819 C.fld_1085 C.fld_2854

instance h_step_23294 (C : AuxNs3876 p τ I c) : IsAffine C.fld_1085.aux_sym_134 :=
  C.aux_lem_17819

theorem aux_lem_33489 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  AuxNs2495.AuxNs2538.aux_lem_1900 C.fld_1085 C.fld_2854

instance h_step_30503 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  C.aux_lem_33489

theorem aux_lem_25327 (C : AuxNs3876 p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) := by
  have h : AlgebraicGeometry.Smooth C.fld_1085.auxDef_6827 :=
    AuxNs2495.AuxNs2538.aux_lem_30030 C.fld_1085
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) C.fld_1085.auxDef_6827 p h
    inferInstance

instance h_step_28474 (C : AuxNs3876 p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) :=
  C.aux_lem_25327

theorem aux_lem_32272 (C : AuxNs3876 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := by
  have h1 : AlgebraicGeometry.LocallyOfFiniteType C.proj :=
    AuxNs2495.AuxNs2538.aux_lem_27059 C.fld_1085
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.LocallyOfFiniteType) C.proj p h1
    inferInstance

instance h_step_1811 (C : AuxNs3876 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) :=
  C.aux_lem_32272

theorem aux_lem_33384 (C : AuxNs3876 p τ I c) :
    schemeSheafDef_14 (C.proj ≫ p) C.fld_1085.sheafIInfDef :=
  AuxNs2495.AuxNs2538.aux_lem_33384 C.fld_1085 C.aux_sym_10294 C.fld_1158

theorem aux_surjective_lem_2 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.Surjective C.proj :=
  AuxNs2495.AuxNs2538.surjective_of_i_sup_lem C.fld_1085 C.covers

abbrev schemeDef_67 (C : AuxNs3876 p τ I c) : Scheme.{u} :=
  Limits.pullback τ C.proj

abbrev auxDef_634 (C : AuxNs3876 p τ I c) : C.schemeDef_67 ⟶ C.fld_1085.aux_sym_134 :=
  Limits.pullback.snd τ C.proj

abbrev auxDef_10964 (C : AuxNs3876 p τ I c) : C.schemeDef_67 ⟶ X :=
  Limits.pullback.fst τ C.proj

theorem aux_lem_15039 (C : AuxNs3876 p τ I c) :
    IsPullback C.auxDef_10964 C.auxDef_634 τ C.proj :=
  IsPullback.of_hasPullback τ C.proj

theorem aux_lem_15125 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.auxDef_634 := by
  have h : IsClosedImmersion τ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.IsClosedImmersion) C.aux_lem_15039 h

instance h_step_42096 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.auxDef_634 :=
  C.aux_lem_15125

theorem aux_lem_15990 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.Flat C.auxDef_10964 := by
  have h : AlgebraicGeometry.Flat C.proj :=
    AuxNs2495.AuxNs2538.aux_lem_32917 C.fld_1085
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) C.aux_lem_15039.flip h

instance h_step_10990 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.Flat C.auxDef_10964 :=
  C.aux_lem_15990

theorem aux_lem_786 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.Smooth C.auxDef_10964 := by
  have h : AlgebraicGeometry.Smooth C.proj :=
    AuxNs2495.AuxNs2538.aux_lem_30030 C.fld_1085
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) C.aux_lem_15039.flip h

instance h_step_35977 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.Smooth C.auxDef_10964 :=
  C.aux_lem_786

theorem aux_surjective_lem_29 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.Surjective C.auxDef_10964 := by
  have h : AlgebraicGeometry.Surjective C.proj := C.aux_surjective_lem_2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) C.aux_lem_15039.flip h

instance h_step_23214 (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.Surjective C.auxDef_10964 :=
  C.aux_surjective_lem_29

theorem scheme_comap_eq_lem_6 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.auxDef_634 = τ.ker.comap C.proj := by
  have hq : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hq' : AlgebraicGeometry.QuasiCompact C.auxDef_634 :=
    of_scheme_lem_446 C.aux_lem_15039
  have hf : AlgebraicGeometry.Flat C.proj :=
    AuxNs2495.AuxNs2538.aux_lem_32917 C.fld_1085
  exact comap_eq_of_scheme_lem_39 C.aux_lem_15039

theorem aux_eq_lem_13775 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    ∃ f : C.schemeDef_67 ⟶ C.fld_1085.sheafIInfDef.subscheme,
      f ≫ C.fld_1085.sheafIInfDef.subschemeι = C.auxDef_634 := by
  have hle : C.fld_1085.sheafIInfDef ≤ Scheme.Hom.ker C.auxDef_634 := by
    have aux_sym_5181 : Scheme.Hom.ker C.auxDef_634
        = (Scheme.Hom.ker τ).comap C.fld_1085.auxDef_6827 := C.scheme_comap_eq_lem_6
    rw [aux_sym_5181]
    refine AuxNs2495.AuxNs2538.le_of_sheaf_comap_lem_2 C.fld_1085 ?_
    intro i
    have e1 : C.fld_1085.sheafIInfDef.comap (C.fld_1085.auxDef_6144 i)
        = C.fld_1085.aux_sym_1279 i :=
      AuxNs2495.AuxNs2538.comap_eq_lem_28 C.fld_1085 i
    have e2 : ((Scheme.Hom.ker τ).comap C.fld_1085.auxDef_6827).comap
          (C.fld_1085.auxDef_6144 i)
        = schemeSheafComapDef_13 (Scheme.Hom.ker τ) (C.fld_1085.fld_601 i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        AuxNs2495.AuxNs2538.aux_eq_lem_9484, comap_eq_of_scheme_sheaf_lem_196]
    rw [e1, e2]
    rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, h_step_47315, h_step_38834, hloc⟩
    · exact le_of_eq (htop.trans (eq_of_scheme_lem_153 τ _ hnot).symm)
    · rw [hloc, h_step_38834]
      exact ch.le_of_scheme_finset_lem (Finset.singleton_subset_iff.mpr h_step_47315)
  have hle' : Scheme.Hom.ker C.fld_1085.sheafIInfDef.subschemeι
      ≤ Scheme.Hom.ker C.auxDef_634 := by
    rwa [Scheme.IdealSheafData.ker_subschemeι]
  exact ⟨IsClosedImmersion.lift C.fld_1085.sheafIInfDef.subschemeι C.auxDef_634 hle',
    IsClosedImmersion.lift_fac C.fld_1085.sheafIInfDef.subschemeι C.auxDef_634 hle'⟩

def auxDef_11190 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    C.schemeDef_67 ⟶ C.fld_1085.sheafIInfDef.subscheme :=
  (C.aux_eq_lem_13775).choose

theorem aux_eq_lem_11400 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    C.auxDef_11190 ≫ C.fld_1085.sheafIInfDef.subschemeι = C.auxDef_634 :=
  (C.aux_eq_lem_13775).choose_spec

theorem eq_of_scheme_lem_376 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ]
    {Z : Scheme.{u}} (h : C.fld_1085.aux_sym_134 ⟶ Z) :
    C.auxDef_11190 ≫ C.fld_1085.sheafIInfDef.subschemeι ≫ h = C.auxDef_634 ≫ h := by
  rw [← Category.assoc, C.aux_eq_lem_11400]

private theorem aux_lem_16707 (C : AuxNs3876 p τ I c)
    [IsClosedImmersion τ] :
    IsClosedImmersion (C.auxDef_11190 ≫ C.fld_1085.sheafIInfDef.subschemeι) := by
  rw [C.aux_eq_lem_11400]
  infer_instance

theorem aux_lem_27004 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.auxDef_11190 := by
  have := aux_lem_16707 C
  exact AlgebraicGeometry.IsClosedImmersion.of_comp C.auxDef_11190
    C.fld_1085.sheafIInfDef.subschemeι

instance h_step_50326 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.auxDef_11190 :=
  C.aux_lem_27004

def sheafComapDef_16 (C : AuxNs3876 p τ I c) : C.fld_1085.aux_sym_134.IdealSheafData :=
  (schemeSheafDef_75 τ I).comap C.proj

theorem comap_eq_lem_3 (C : AuxNs3876 p τ I c) :
    C.sheafComapDef_16 = (schemeSheafDef_75 τ I).comap C.proj := rfl

def sheafComapDef_8 (C : AuxNs3876 p τ I c) :
    C.fld_1085.sheafIInfDef.subscheme.IdealSheafData :=
  C.sheafComapDef_16.comap C.fld_1085.sheafIInfDef.subschemeι

theorem comap_eq_lem_5 (C : AuxNs3876 p τ I c) :
    C.sheafComapDef_8 = C.sheafComapDef_16.comap C.fld_1085.sheafIInfDef.subschemeι := rfl

private theorem scheme_le_lem_10 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ]
    (i : C.fld_1085.idx) :
    C.fld_1085.aux_sym_1279 i ≤ schemeSheafComapDef_13 (Scheme.Hom.ker τ) (C.fld_1085.fld_601 i) := by
  rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, h_step_47315, aux_sym_5181, hloc⟩
  · have h1 := eq_of_scheme_lem_153 τ (C.fld_1085.fld_601 i) hnot
    rw [htop]
    exact h1.ge
  · rw [hloc, aux_sym_5181]
    exact ch.le_of_scheme_finset_lem (Finset.singleton_subset_iff.mpr h_step_47315)

private theorem scheme_comap_le_lem (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    C.fld_1085.sheafIInfDef ≤ (Scheme.Hom.ker τ).comap C.fld_1085.auxDef_6827 := by
  refine AuxNs2495.AuxNs2538.le_of_sheaf_comap_lem_2 C.fld_1085 ?_
  intro i
  rw [AuxNs2495.AuxNs2538.comap_eq_lem_28,
    ← Scheme.IdealSheafData.comap_comp,
    AuxNs2495.AuxNs2538.aux_eq_lem_9484]
  exact scheme_le_lem_10 C i

theorem aux_eq_lem_11860 (C : AuxNs3876 p τ I c)
    [IsClosedImmersion τ] :
    C.sheafComapDef_16 = schemeSheafDef_75 C.fld_1085.sheafIInfDef.subschemeι C.sheafComapDef_8 := by
  have hG : Scheme.Hom.ker C.fld_1085.sheafIInfDef.subschemeι = C.fld_1085.sheafIInfDef := by
    simp
  have hle : Scheme.Hom.ker C.fld_1085.sheafIInfDef.subschemeι ≤ C.sheafComapDef_16 := by
    rw [hG, C.comap_eq_lem_3]
    exact le_trans (scheme_comap_le_lem C)
      (Scheme.IdealSheafData.comap_mono C.proj (le_of_scheme_sheaf_lem_59 τ I))
  have h2 := scheme_eq_of_sheaf_comap_lem_2 C.fld_1085.sheafIInfDef.subschemeι C.sheafComapDef_16 hle
    C.sheafComapDef_8 C.comap_eq_lem_5
  exact h2.symm

theorem comap_eq_lem_40 (C : AuxNs3876 p τ I c)
    [IsClosedImmersion τ] :
    C.sheafComapDef_8 = schemeSheafDef_75 C.auxDef_11190 (I.comap C.auxDef_10964) := by
  have hqc : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have aux_sym_10493 : AlgebraicGeometry.Flat C.proj :=
    AuxNs2495.AuxNs2538.aux_lem_32917 C.fld_1085
  have h1 : (schemeSheafDef_75 τ I).comap C.proj
      = schemeSheafDef_75 C.auxDef_634 (I.comap C.auxDef_10964) :=
    comap_eq_of_scheme_sheaf_lem_211 C.aux_lem_15039 I
  have h2 : schemeSheafDef_75 C.auxDef_634 (I.comap C.auxDef_10964)
      = schemeSheafDef_75 C.fld_1085.sheafIInfDef.subschemeι
          (schemeSheafDef_75 C.auxDef_11190 (I.comap C.auxDef_10964)) := by
    have h := Scheme.IdealSheafData.map_comp (I.comap C.auxDef_10964) C.auxDef_11190
      C.fld_1085.sheafIInfDef.subschemeι
    rw [C.aux_eq_lem_11400] at h
    exact h
  have h3 : (schemeSheafDef_75 C.fld_1085.sheafIInfDef.subschemeι
        (schemeSheafDef_75 C.auxDef_11190 (I.comap C.auxDef_10964))).comap
        C.fld_1085.sheafIInfDef.subschemeι
      = schemeSheafDef_75 C.auxDef_11190 (I.comap C.auxDef_10964) :=
    comap_eq_of_scheme_sheaf_lem_158
      C.fld_1085.sheafIInfDef.subschemeι (schemeSheafDef_75 C.auxDef_11190 (I.comap C.auxDef_10964))
  rw [C.comap_eq_lem_5, C.comap_eq_lem_3, h1, h2, h3]

end AuxNs3876

end AuxNs6572

end
