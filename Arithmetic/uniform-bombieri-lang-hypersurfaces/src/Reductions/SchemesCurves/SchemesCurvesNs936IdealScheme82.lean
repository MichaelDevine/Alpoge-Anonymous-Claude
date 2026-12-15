import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart3
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart2
import Reductions.SchemesCurves.SchemesCurvesNs936AbsExists108Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

abbrev idealSchemeDef_82 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) : SchemesCurvesNs932.{u} :=
  { base := k, scheme := Y, schemesCurvesDef_52 := q, ideal := J, mult := 1, boundary := [] }

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_398 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (idealSchemeDef_82 k Y q J).scheme = Y := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_928 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (idealSchemeDef_82 k Y q J).schemesCurvesDef_52 = q := rfl

@[simp] theorem schemes_curves_eq_of_ideal_scheme_lem_920 (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (idealSchemeDef_82 k Y q J).ideal = J := rfl

def IsSchemePropPred {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ x : X', ∃ (W : X'.Opens) (_ : x ∈ W) (n : ℕ), Nonempty (SchemesCurvesNs632 p W n)

private theorem ideal_scheme_le_lem_6 {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop J := by
  intro U
  exact Ideal.map_mono h

theorem SchemesCurvesNs632.schemes_curves_le_of_scheme_lem_10 {Y : Scheme.{u}} {k : Type u} [Field k]
    {p : Y ⟶ Spec (CommRingCat.of k)} {U : Y.Opens} {m : ℕ} (ch : SchemesCurvesNs632 p U m)
    {S S' : Finset (Fin m)} (h : S ⊆ S') :
    ch.mvpolyPolyIdealDef_54 S ≤ ch.mvpolyPolyIdealDef_54 S' := by
  simp only [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, ideal_scheme_eq_lem_48]
  apply Scheme.IdealSheafData.comap_mono
  apply ideal_scheme_le_lem_6
  apply Ideal.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.mpr (h (Finset.mem_coe.mp hi)), rfl⟩

private theorem supp_scheme_eq_of_closed_lem_4 {X X' : Scheme.{u}} (τ : X ⟶ X') [IsClosedImmersion τ] :
    (↑(Scheme.Hom.ker τ).support : Set X') = Set.range τ.base := by
  have h1 : ∀ z, ((SchemesCurvesNs936.schemeClosedSchemeDef τ).hom ≫ τ).base z
      = (Scheme.Hom.ker τ).subschemeι.base z := by
    intro z
    rw [SchemesCurvesNs936.scheme_eq_of_closed_lem_30 τ]
  have h2 : ∀ x, ((SchemesCurvesNs936.schemeClosedSchemeDef τ).inv ≫ (Scheme.Hom.ker τ).subschemeι).base x
      = τ.base x := by
    intro x
    rw [SchemesCurvesNs936.scheme_eq_of_closed_lem_12 τ]
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact ⟨(SchemesCurvesNs936.schemeClosedSchemeDef τ).hom.base z, h1 z⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨(SchemesCurvesNs936.schemeClosedSchemeDef τ).inv.base x, h2 x⟩

theorem schemes_curves_eq_of_closed_scheme_lem_6 {X X' : Scheme.{u}} (τ : X ⟶ X')
    [IsClosedImmersion τ] (U : X'.Opens) (h : ∀ x : X, τ.base x ∉ U) :
    idealSchemeIdealDef_4 τ.ker U = ⊤ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10, supp_eq_of_ideal_scheme_lem_34,
    supp_scheme_eq_of_closed_lem_4 τ]
  refine Set.subset_empty_iff.mp ?_
  rintro y ⟨x, hx⟩
  refine absurd ?_ (h x)
  rw [hx]
  exact y.2

structure SchemeStruct88 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Type u where
  val_fld_1310 : X'.Opens
  prop_fld_2292 : IsAffineOpen val_fld_1310
  val_fld_938 : ℕ
  artin_galois_eq_lem_7100 : SchemesCurvesNs632 p val_fld_1310 val_fld_938
  val_fld_3350 : Finset (Fin val_fld_938)
  card_fld_2 : val_fld_3350.card = c
  coord : Fin val_fld_938
  matrix_linear_mem_lem_1166 : coord ∈ val_fld_3350
  val_fld_6374 : idealSchemeIdealDef_4 τ.ker val_fld_1310 = artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 val_fld_3350

private theorem schemes_curves_eq_of_scheme_lem_564 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (ch : SchemesCurvesNs632 p U m)
    (h : V ≤ U) (S : Finset (Fin m)) :
    (ch.core_arithmetic_prop_of_inj_lem h).mvpolyPolyIdealDef_54 S = (ch.mvpolyPolyIdealDef_54 S).comap (X.homOfLE h) := by
  simp only [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.matrix_linear_eq_of_submodule_matrix_lem]
  rw [Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_mem_of_scheme_lem_28 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) (hc : 1 ≤ c)
    (hcodim : IsSchemePropPred12 p τ c) :
    ∀ x : X, ∃ A : SchemeStruct88 p τ c, τ.base x ∈ A.val_fld_1310 := by
  intro x
  obtain ⟨U, hxU, m, ch, S, hcard, det_exists_lem_30⟩ := hcodim x
  obtain ⟨V, hxV, hVU⟩ := AlgebraicGeometry.Scheme.schemes_curves_le_of_scheme_lem_50 hxU
  have h_nonempty_hyp_44 : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j, hj⟩ := h_nonempty_hyp_44
  refine ⟨⟨(V : X'.Opens), V.2, m, ch.core_arithmetic_prop_of_inj_lem hVU, S, hcard, j, hj, ?_⟩, hxV⟩
  rw [schemes_curves_eq_of_ideal_scheme_lem_158 (Scheme.Hom.ker τ) hVU, det_exists_lem_30,
    schemes_curves_eq_of_scheme_lem_564 ch hVU S]

structure SchemeStruct66 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') : Type u where
  val_fld_1310 : X'.Opens
  prop_fld_2292 : IsAffineOpen val_fld_1310
  val_fld_938 : ℕ
  artin_galois_eq_lem_7100 : SchemesCurvesNs632 p val_fld_1310 val_fld_938
  not_mem : ∀ x : X, τ.base x ∉ val_fld_1310

theorem schemes_curves_mem_of_closed_scheme_lem {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') [IsClosedImmersion τ]
    (h_step_hyp_63328 : IsSchemePropPred p) (y : X') (hy : ∀ x : X, τ.base x ≠ y) :
    ∃ F : SchemeStruct66 p τ, y ∈ F.val_fld_1310 := by
  obtain ⟨W, h_step_hyp_4652, n, ⟨ch⟩⟩ := h_step_hyp_63328 y
  have hclosed : IsClosed (Set.range τ.base) := by
    rw [← supp_scheme_eq_of_closed_lem_4 τ]
    exact (Scheme.Hom.ker τ).support.2
  have hopen : IsOpen ((W : Set X') ∩ (Set.range τ.base)ᶜ) :=
    W.isOpen.inter hclosed.isOpen_compl
  have h_step_hyp_162 : y ∉ Set.range τ.base := by
    rintro ⟨x, hx⟩
    exact hy x hx
  set O : X'.Opens := ⟨(W : Set X') ∩ (Set.range τ.base)ᶜ, hopen⟩
  have h_mem_hyp_2612 : y ∈ O := Set.mem_inter h_step_hyp_4652 h_step_hyp_162
  obtain ⟨U, hyU, h_mem_hyp_2976⟩ := AlgebraicGeometry.Scheme.schemes_curves_le_of_scheme_lem_50 h_mem_hyp_2612
  have hUW : (U : X'.Opens) ≤ W := by
    intro z hz
    exact (h_mem_hyp_2976 hz).1
  refine ⟨⟨(U : X'.Opens), U.2, n, ch.core_arithmetic_prop_of_inj_lem hUW, ?_⟩, hyU⟩
  intro x hx
  exact (h_mem_hyp_2976 hx).2 ⟨x, rfl⟩

def absSchemeSchemeDef_2 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeStruct88 p τ c) (B : β → SchemeStruct66 p τ) : α ⊕ β → X'.Opens
  | Sum.inl a => (A a).val_fld_1310
  | Sum.inr b => (B b).val_fld_1310

@[simp] theorem schemes_curves_eq_of_scheme_lem_56 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeStruct88 p τ c) (B : β → SchemeStruct66 p τ) (a : α) :
    absSchemeSchemeDef_2 A B (Sum.inl a) = (A a).val_fld_1310 := rfl

@[simp] theorem schemes_curves_eq_of_scheme_lem_690 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeStruct88 p τ c) (B : β → SchemeStruct66 p τ) (b : β) :
    absSchemeSchemeDef_2 A B (Sum.inr b) = (B b).val_fld_1310 := rfl

def idealAbsSchemeDef_2 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeStruct88 p τ c) (B : β → SchemeStruct66 p τ) :
    (i : α ⊕ β) → (absSchemeSchemeDef_2 A B i).toScheme.IdealSheafData
  | Sum.inl a => (A a).artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {(A a).coord}
  | Sum.inr _ => ⊤

theorem schemes_curves_eq_of_scheme_lem_502 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeStruct88 p τ c) (B : β → SchemeStruct66 p τ) (a : α) :
    idealAbsSchemeDef_2 A B (Sum.inl a) = (A a).artin_galois_eq_lem_7100.mvpolyPolyIdealDef_54 {(A a).coord} := rfl

theorem schemes_curves_eq_of_scheme_lem_206 {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → SchemeStruct88 p τ c) (B : β → SchemeStruct66 p τ) (b : β) :
    idealAbsSchemeDef_2 A B (Sum.inr b) = ⊤ := rfl

structure SchemesCurvesNs552 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (I : X.IdealSheafData) (c : ℕ) :
    Type (u + 1) where
  val_fld_2428 : SchemesCurvesNs346.SchemesCurvesNs352 (idealSchemeDef_82 k X' p (idealSchemeIdealDef_14 τ I))
  covers : iSup val_fld_2428.val_fld_1310 = ⊤
  prop_fld_2292 : ∀ i : val_fld_2428.idx, IsAffineOpen (val_fld_2428.val_fld_1310 i)
  prop_fld_888 : ∀ i : val_fld_2428.idx, ∃ n : ℕ,
    Nonempty (SchemesCurvesNs632 p (val_fld_2428.val_fld_1310 i) n)
  ideal_exists_of_mvpoly_poly_lem_16 : ∀ i : val_fld_2428.idx, val_fld_2428.polyIdealDef i = ⊤ ∨
    ∃ (n : ℕ) (ch : SchemesCurvesNs632 p (val_fld_2428.val_fld_1310 i) n) (j : Fin n),
      val_fld_2428.polyIdealDef i = ch.mvpolyPolyIdealDef_54 {j}
  adapted : ∀ i : val_fld_2428.idx,
    (val_fld_2428.polyIdealDef i = ⊤ ∧ ∀ x : X, τ.base x ∉ val_fld_2428.val_fld_1310 i) ∨
    ∃ (n : ℕ) (ch : SchemesCurvesNs632 p (val_fld_2428.val_fld_1310 i) n) (S : Finset (Fin n)) (j : Fin n),
      S.card = c ∧ j ∈ S ∧
        idealSchemeIdealDef_4 τ.ker (val_fld_2428.val_fld_1310 i) = ch.mvpolyPolyIdealDef_54 S ∧
        val_fld_2428.polyIdealDef i = ch.mvpolyPolyIdealDef_54 {j}

theorem schemes_curves_nonempty_of_ideal_closed_lem {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : IsSchemePropPred12 p τ c) (h_step_hyp_63328 : IsSchemePropPred p) :
    Nonempty (SchemesCurvesNs552 p τ I c) := by
  classical
  have h_eq_hyp_4994 : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of k))) := by
    have h := (AlgebraicGeometry.isAffineOpen_top (Spec (CommRingCat.of k))).isCompact
    rwa [TopologicalSpace.Opens.coe_top] at h
  have h_cont_hyp_172 : IsCompact (Set.univ : Set ↥X') := by
    have h := AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ h_eq_hyp_4994
    rwa [Set.preimage_univ] at h
  have hcover : ∀ y : ↥X', ∃ q : SchemeStruct88 p τ c ⊕ SchemeStruct66 p τ,
      y ∈ absSchemeSchemeDef_2 (fun a : SchemeStruct88 p τ c => a) (fun b : SchemeStruct66 p τ => b) q := by
    intro y
    by_cases hy : ∃ x : ↥X, τ.base x = y
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨A, hA⟩ := schemes_curves_mem_of_scheme_lem_28 p τ c hc hcodim x
      refine ⟨Sum.inl A, ?_⟩
      rw [← hx]
      exact hA
    · push Not at hy
      obtain ⟨F, hF⟩ := schemes_curves_mem_of_closed_scheme_lem p τ h_step_hyp_63328 y hy
      exact ⟨Sum.inr F, hF⟩
  have hsub : (Set.univ : Set ↥X') ⊆
      ⋃ q : SchemeStruct88 p τ c ⊕ SchemeStruct66 p τ,
        ((absSchemeSchemeDef_2 (fun a : SchemeStruct88 p τ c => a) (fun b : SchemeStruct66 p τ => b) q :
          X'.Opens) : Set ↥X') := by
    intro y _
    obtain ⟨q, hq⟩ := hcover y
    exact Set.mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht⟩ := h_cont_hyp_172.elim_finite_subcover
    (fun q : SchemeStruct88 p τ c ⊕ SchemeStruct66 p τ =>
      ((absSchemeSchemeDef_2 (fun a : SchemeStruct88 p τ c => a) (fun b : SchemeStruct66 p τ => b) q :
        X'.Opens) : Set ↥X'))
    (fun q => (absSchemeSchemeDef_2 (fun a : SchemeStruct88 p τ c => a) (fun b : SchemeStruct66 p τ => b) q).isOpen)
    hsub
  refine ⟨⟨⟨{ q : SchemeStruct88 p τ c ⊕ SchemeStruct66 p τ // q ∈ t }, inferInstance,
    fun q => absSchemeSchemeDef_2 (fun a : SchemeStruct88 p τ c => a) (fun b : SchemeStruct66 p τ => b) q.1,
    fun q => idealAbsSchemeDef_2 (fun a : SchemeStruct88 p τ c => a)
      (fun b : SchemeStruct66 p τ => b) q.1⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨q, hqt, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨q, hqt⟩, hq⟩
  · rintro ⟨A | F, _⟩
    · exact A.prop_fld_2292
    · exact F.prop_fld_2292
  · rintro ⟨A | F, _⟩
    · exact ⟨A.val_fld_938, ⟨A.artin_galois_eq_lem_7100⟩⟩
    · exact ⟨F.val_fld_938, ⟨F.artin_galois_eq_lem_7100⟩⟩
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.val_fld_938, A.artin_galois_eq_lem_7100, A.coord, rfl⟩
    · exact Or.inl rfl
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.val_fld_938, A.artin_galois_eq_lem_7100, A.val_fld_3350, A.coord, A.card_fld_2, A.matrix_linear_mem_lem_1166,
        A.val_fld_6374, rfl⟩
    · exact Or.inl ⟨rfl, F.not_mem⟩

def idealClosedDef_4 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : IsSchemePropPred12 p τ c) (h_step_hyp_63328 : IsSchemePropPred p) :
    SchemesCurvesNs552 p τ I c :=
  (schemes_curves_nonempty_of_ideal_closed_lem p τ I c hc hcodim h_step_hyp_63328).some

namespace SchemesCurvesNs552

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev proj (C : SchemesCurvesNs552 p τ I c) : C.val_fld_2428.matrix_linear_eq_lem_60 ⟶ X' :=
  C.val_fld_2428.schemeDef_122

@[simp] theorem schemes_curves_eq_lem_12 (C : SchemesCurvesNs552 p τ I c) :
    C.proj = C.val_fld_2428.schemeDef_122 := rfl

theorem schemes_curves_eq_lem_2210 (C : SchemesCurvesNs552 p τ I c) : IsAffine C.val_fld_2428.matrix_linear_eq_lem_60 :=
  SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2210 C.val_fld_2428 C.prop_fld_2292

instance h_step_hyp_26350 (C : SchemesCurvesNs552 p τ I c) : IsAffine C.val_fld_2428.matrix_linear_eq_lem_60 :=
  C.schemes_curves_eq_lem_2210

theorem schemes_curves_prop_lem_1684 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_prop_lem_84 C.val_fld_2428 C.prop_fld_2292

instance h_step_hyp_34616 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  C.schemes_curves_prop_lem_1684

theorem schemes_curves_prop_lem_1256 (C : SchemesCurvesNs552 p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) := by
  have h : AlgebraicGeometry.Smooth C.val_fld_2428.schemeDef_122 :=
    SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_3686 C.val_fld_2428
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) C.val_fld_2428.schemeDef_122 p h
    inferInstance

instance h_step_hyp_32298 (C : SchemesCurvesNs552 p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) :=
  C.schemes_curves_prop_lem_1256

theorem schemes_curves_finite_lem_52 (C : SchemesCurvesNs552 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := by
  have h1 : AlgebraicGeometry.LocallyOfFiniteType C.proj :=
    SchemesCurvesNs346.SchemesCurvesNs352.SchemesCurvesStruct240 C.val_fld_2428
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.LocallyOfFiniteType) C.proj p h1
    inferInstance

instance h_step_hyp_2090 (C : SchemesCurvesNs552 p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) :=
  C.schemes_curves_finite_lem_52

theorem schemes_curves_prop_lem_1682 (C : SchemesCurvesNs552 p τ I c) :
    IsIdealSchemePropPred2 (C.proj ≫ p) C.val_fld_2428.idealDef_22 :=
  SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_prop_lem_1682 C.val_fld_2428 C.ideal_exists_of_mvpoly_poly_lem_16 C.prop_fld_888

theorem surj_prop_lem_2 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.Surjective C.proj :=
  SchemesCurvesNs346.SchemesCurvesNs352.surj_prop_lem_70 C.val_fld_2428 C.covers

abbrev schemeDef_62 (C : SchemesCurvesNs552 p τ I c) : Scheme.{u} :=
  Limits.pullback τ C.proj

abbrev schemesCurvesDef_66 (C : SchemesCurvesNs552 p τ I c) : C.schemeDef_62 ⟶ C.val_fld_2428.matrix_linear_eq_lem_60 :=
  Limits.pullback.snd τ C.proj

abbrev schemesCurvesDef_682 (C : SchemesCurvesNs552 p τ I c) : C.schemeDef_62 ⟶ X :=
  Limits.pullback.fst τ C.proj

theorem schemes_curves_prop_lem_718 (C : SchemesCurvesNs552 p τ I c) :
    IsPullback C.schemesCurvesDef_682 C.schemesCurvesDef_66 τ C.proj :=
  IsPullback.of_hasPullback τ C.proj

theorem closed_prop_lem_16 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.schemesCurvesDef_66 := by
  have h : IsClosedImmersion τ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.IsClosedImmersion) C.schemes_curves_prop_lem_718 h

instance h_step_hyp_47608 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.schemesCurvesDef_66 :=
  C.closed_prop_lem_16

theorem schemes_curves_prop_lem_774 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.Flat C.schemesCurvesDef_682 := by
  have h : AlgebraicGeometry.Flat C.proj :=
    SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_4044 C.val_fld_2428
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) C.schemes_curves_prop_lem_718.flip h

instance h_step_hyp_12460 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.Flat C.schemesCurvesDef_682 :=
  C.schemes_curves_prop_lem_774

theorem schemes_curves_prop_lem_38 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.Smooth C.schemesCurvesDef_682 := by
  have h : AlgebraicGeometry.Smooth C.proj :=
    SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_3686 C.val_fld_2428
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) C.schemes_curves_prop_lem_718.flip h

instance h_step_hyp_40722 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.Smooth C.schemesCurvesDef_682 :=
  C.schemes_curves_prop_lem_38

theorem surj_prop_lem_36 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.Surjective C.schemesCurvesDef_682 := by
  have h : AlgebraicGeometry.Surjective C.proj := C.surj_prop_lem_2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) C.schemes_curves_prop_lem_718.flip h

instance h_step_hyp_26268 (C : SchemesCurvesNs552 p τ I c) :
    AlgebraicGeometry.Surjective C.schemesCurvesDef_682 :=
  C.surj_prop_lem_36

theorem scheme_eq_of_closed_lem_24 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.schemesCurvesDef_66 = τ.ker.comap C.proj := by
  have hq : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hq' : AlgebraicGeometry.QuasiCompact C.schemesCurvesDef_66 :=
    schemes_curves_prop_of_scheme_lem_746 C.schemes_curves_prop_lem_718
  have hf : AlgebraicGeometry.Flat C.proj :=
    SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_4044 C.val_fld_2428
  exact schemes_curves_eq_of_scheme_lem_1090 C.schemes_curves_prop_lem_718

theorem schemes_curves_eq_of_closed_lem_8 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    ∃ f : C.schemeDef_62 ⟶ C.val_fld_2428.idealDef_22.subscheme,
      f ≫ C.val_fld_2428.idealDef_22.subschemeι = C.schemesCurvesDef_66 := by
  have hle : C.val_fld_2428.idealDef_22 ≤ Scheme.Hom.ker C.schemesCurvesDef_66 := by
    have det_exists_lem_30 : Scheme.Hom.ker C.schemesCurvesDef_66
        = (Scheme.Hom.ker τ).comap C.val_fld_2428.schemeDef_122 := C.scheme_eq_of_closed_lem_24
    rw [det_exists_lem_30]
    refine SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_le_of_ideal_lem_24 C.val_fld_2428 ?_
    intro i
    have e1 : C.val_fld_2428.idealDef_22.comap (C.val_fld_2428.schemeDef_110 i)
        = C.val_fld_2428.polyIdealDef i :=
      SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2000 C.val_fld_2428 i
    have e2 : ((Scheme.Hom.ker τ).comap C.val_fld_2428.schemeDef_122).comap
          (C.val_fld_2428.schemeDef_110 i)
        = idealSchemeIdealDef_4 (Scheme.Hom.ker τ) (C.val_fld_2428.val_fld_1310 i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2356, schemes_curves_eq_of_ideal_scheme_lem_962]
    rw [e1, e2]
    rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, h_mem_hyp_3684, h_step_hyp_43960, hloc⟩
    · exact le_of_eq (htop.trans (schemes_curves_eq_of_closed_scheme_lem_6 τ _ hnot).symm)
    · rw [hloc, h_step_hyp_43960]
      exact ch.schemes_curves_le_of_scheme_lem_10 (Finset.singleton_subset_iff.mpr h_mem_hyp_3684)
  have hle' : Scheme.Hom.ker C.val_fld_2428.idealDef_22.subschemeι
      ≤ Scheme.Hom.ker C.schemesCurvesDef_66 := by
    rwa [Scheme.IdealSheafData.ker_subschemeι]
  exact ⟨IsClosedImmersion.lift C.val_fld_2428.idealDef_22.subschemeι C.schemesCurvesDef_66 hle',
    IsClosedImmersion.lift_fac C.val_fld_2428.idealDef_22.subschemeι C.schemesCurvesDef_66 hle'⟩

def closedDef (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    C.schemeDef_62 ⟶ C.val_fld_2428.idealDef_22.subscheme :=
  (C.schemes_curves_eq_of_closed_lem_8).choose

theorem schemes_curves_eq_of_closed_lem_2 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    C.closedDef ≫ C.val_fld_2428.idealDef_22.subschemeι = C.schemesCurvesDef_66 :=
  (C.schemes_curves_eq_of_closed_lem_8).choose_spec

theorem schemes_curves_eq_of_closed_scheme_lem_20 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ]
    {Z : Scheme.{u}} (h : C.val_fld_2428.matrix_linear_eq_lem_60 ⟶ Z) :
    C.closedDef ≫ C.val_fld_2428.idealDef_22.subschemeι ≫ h = C.schemesCurvesDef_66 ≫ h := by
  rw [← Category.assoc, C.schemes_curves_eq_of_closed_lem_2]

private theorem closed_prop_lem_20 (C : SchemesCurvesNs552 p τ I c)
    [IsClosedImmersion τ] :
    IsClosedImmersion (C.closedDef ≫ C.val_fld_2428.idealDef_22.subschemeι) := by
  rw [C.schemes_curves_eq_of_closed_lem_2]
  infer_instance

theorem closed_prop_lem_38 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.closedDef := by
  have := closed_prop_lem_20 C
  exact AlgebraicGeometry.IsClosedImmersion.of_comp C.closedDef
    C.val_fld_2428.idealDef_22.subschemeι

instance h_step_hyp_56850 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.closedDef :=
  C.closed_prop_lem_38

def idealDef_240 (C : SchemesCurvesNs552 p τ I c) : C.val_fld_2428.matrix_linear_eq_lem_60.IdealSheafData :=
  (idealSchemeIdealDef_14 τ I).comap C.proj

theorem schemes_curves_eq_lem_100 (C : SchemesCurvesNs552 p τ I c) :
    C.idealDef_240 = (idealSchemeIdealDef_14 τ I).comap C.proj := rfl

def idealDef_156 (C : SchemesCurvesNs552 p τ I c) :
    C.val_fld_2428.idealDef_22.subscheme.IdealSheafData :=
  C.idealDef_240.comap C.val_fld_2428.idealDef_22.subschemeι

theorem schemes_curves_eq_lem_284 (C : SchemesCurvesNs552 p τ I c) :
    C.idealDef_156 = C.idealDef_240.comap C.val_fld_2428.idealDef_22.subschemeι := rfl

private theorem scheme_le_of_closed_lem_4 (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ]
    (i : C.val_fld_2428.idx) :
    C.val_fld_2428.polyIdealDef i ≤ idealSchemeIdealDef_4 (Scheme.Hom.ker τ) (C.val_fld_2428.val_fld_1310 i) := by
  rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, h_mem_hyp_3684, det_exists_lem_30, hloc⟩
  · have h1 := schemes_curves_eq_of_closed_scheme_lem_6 τ (C.val_fld_2428.val_fld_1310 i) hnot
    rw [htop]
    exact h1.ge
  · rw [hloc, det_exists_lem_30]
    exact ch.schemes_curves_le_of_scheme_lem_10 (Finset.singleton_subset_iff.mpr h_mem_hyp_3684)

private theorem scheme_le_of_closed_lem (C : SchemesCurvesNs552 p τ I c) [IsClosedImmersion τ] :
    C.val_fld_2428.idealDef_22 ≤ (Scheme.Hom.ker τ).comap C.val_fld_2428.schemeDef_122 := by
  refine SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_le_of_ideal_lem_24 C.val_fld_2428 ?_
  intro i
  rw [SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2000,
    ← Scheme.IdealSheafData.comap_comp,
    SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_2356]
  exact scheme_le_of_closed_lem_4 C i

theorem schemes_curves_eq_of_closed_lem_4 (C : SchemesCurvesNs552 p τ I c)
    [IsClosedImmersion τ] :
    C.idealDef_240 = idealSchemeIdealDef_14 C.val_fld_2428.idealDef_22.subschemeι C.idealDef_156 := by
  have hG : Scheme.Hom.ker C.val_fld_2428.idealDef_22.subschemeι = C.val_fld_2428.idealDef_22 := by
    simp
  have hle : Scheme.Hom.ker C.val_fld_2428.idealDef_22.subschemeι ≤ C.idealDef_240 := by
    rw [hG, C.schemes_curves_eq_lem_100]
    exact le_trans (scheme_le_of_closed_lem C)
      (Scheme.IdealSheafData.comap_mono C.proj (schemes_curves_le_of_ideal_scheme_lem_106 τ I))
  have h2 := scheme_eq_of_ideal_closed_lem_12 C.val_fld_2428.idealDef_22.subschemeι C.idealDef_240 hle
    C.idealDef_156 C.schemes_curves_eq_lem_284
  exact h2.symm

theorem schemes_curves_eq_of_closed_lem_6 (C : SchemesCurvesNs552 p τ I c)
    [IsClosedImmersion τ] :
    C.idealDef_156 = idealSchemeIdealDef_14 C.closedDef (I.comap C.schemesCurvesDef_682) := by
  have hqc : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat C.proj :=
    SchemesCurvesNs346.SchemesCurvesNs352.schemes_curves_eq_lem_4044 C.val_fld_2428
  have h1 : (idealSchemeIdealDef_14 τ I).comap C.proj
      = idealSchemeIdealDef_14 C.schemesCurvesDef_66 (I.comap C.schemesCurvesDef_682) :=
    schemes_curves_eq_of_ideal_scheme_lem_1066 C.schemes_curves_prop_lem_718 I
  have h2 : idealSchemeIdealDef_14 C.schemesCurvesDef_66 (I.comap C.schemesCurvesDef_682)
      = idealSchemeIdealDef_14 C.val_fld_2428.idealDef_22.subschemeι
          (idealSchemeIdealDef_14 C.closedDef (I.comap C.schemesCurvesDef_682)) := by
    have h := Scheme.IdealSheafData.map_comp (I.comap C.schemesCurvesDef_682) C.closedDef
      C.val_fld_2428.idealDef_22.subschemeι
    rw [C.schemes_curves_eq_of_closed_lem_2] at h
    exact h
  have h3 : (idealSchemeIdealDef_14 C.val_fld_2428.idealDef_22.subschemeι
        (idealSchemeIdealDef_14 C.closedDef (I.comap C.schemesCurvesDef_682))).comap
        C.val_fld_2428.idealDef_22.subschemeι
      = idealSchemeIdealDef_14 C.closedDef (I.comap C.schemesCurvesDef_682) :=
    schemes_curves_eq_of_ideal_closed_lem_22
      C.val_fld_2428.idealDef_22.subschemeι (idealSchemeIdealDef_14 C.closedDef (I.comap C.schemesCurvesDef_682))
  rw [C.schemes_curves_eq_lem_284, C.schemes_curves_eq_lem_100, h1, h2, h3]

end SchemesCurvesNs552

end SchemesCurvesNs936

end
