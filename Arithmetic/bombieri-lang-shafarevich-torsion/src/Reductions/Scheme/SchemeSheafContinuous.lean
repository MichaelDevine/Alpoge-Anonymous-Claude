import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafOptionLe

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572.AuxNs2584

abbrev schemeSheafDef_34 := ∀ X : Scheme.{u}, Closeds ↥X → X.IdealSheafData

structure SchemeStruct3 (W : Scheme.{u}) where
  S1 : Set ↥W
  aux_sym_7370 : Set ↥W
  fld_72 : ↥W
  aux_sym_5675 : ↥W
  pt : ↥W
  fld_756 : IsClosed S1
  fld_2695 : IsClosed aux_sym_7370
  fld_2168 : IsIrreducible S1
  fld_2109 : IsIrreducible aux_sym_7370
  fld_1471 : IsGenericPoint fld_72 S1
  fld_233 : IsGenericPoint aux_sym_5675 aux_sym_7370
  fld_962 : pt ∈ S1
  fld_626 : pt ∈ aux_sym_7370

def schemeSheafComapDef_15 {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) : Prop :=
  ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι

theorem comap_iff_of_scheme_sheaf_lem_9 {W : Scheme.{u}} (I J : W.IdealSheafData) (x : ↥W) :
    schemeSheafComapDef_15 I J x ↔ ∃ U : W.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := Iff.rfl

theorem of_scheme_sheaf_lem_142 {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W}
    (h : schemeSheafComapDef_15 I J x) : schemeSheafComapDef_15 J I x := by
  obtain ⟨U, hU, h_step_12015⟩ := h
  exact ⟨U, hU, h_step_12015.symm⟩

structure SchemeSheafComapStruct3 (V : schemeSheafDef_34.{u}) : Prop where
  scheme_sheaf_fld_6 : ∀ (W : Scheme.{u}) (U : W.Opens) (I J : W.IdealSheafData)
      (y : ↥(U.toScheme)), schemeSheafComapDef_15 I J (U.ι.base y) →
      schemeSheafComapDef_15 (I.comap U.ι) (J.comap U.ι) y
  scheme_sheaf_fld_5 : ∀ (W : Scheme.{u}) (I J K : W.IdealSheafData) (x : ↥W),
      schemeSheafComapDef_15 I J x → schemeSheafComapDef_15 J K x → schemeSheafComapDef_15 I K x
  aux_sym_10190 : ∀ (W X : Scheme.{u}) (f : X ⟶ W) (I J : W.IdealSheafData),
      (I * J).comap f = I.comap f * J.comap f
  base_comp : ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X),
      (f ≫ g).base x = g.base (f.base x)
  isClosed_support : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      IsClosed (I.support : Set ↥W)
  scheme_sheaf_fld : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Topology.IsClosedEmbedding ⇑I.subschemeι.base
  scheme_fld_19 : ∀ (W : Scheme.{u}) (U : W.Opens), Topology.IsEmbedding ⇑U.ι.base
  scheme_fld_8 : ∀ (W : Scheme.{u}) (U : W.Opens), IsOpen (U : Set ↥W)
  aux_sym_7727 : ∀ (W : Scheme.{u}) (U : W.Opens) (I : W.IdealSheafData)
      (y : ↥(U.toScheme)), aux_sym_9990 (I.comap U.ι) y = aux_sym_9990 I (U.ι.base y)
  scheme_sheaf_fld_4 : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData) (x : ↥W),
      schemeSheafComapDef_15 I J x → aux_sym_9990 I x = aux_sym_9990 J x
  scheme_fld_11 : ∀ (k : Type u) [Field k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (D : (U.toScheme).IdealSheafData),
      schemeSheafDef_14 (U.ι ≫ p) D →
      ∀ (T : Closeds ↥(D.subscheme)) (y : ↥(D.subscheme)),
        IsGenericPoint y (T : Set ↥(D.subscheme)) →
        (T : Set ↥(D.subscheme)) ∉ irreducibleComponents ↥(D.subscheme) →
        aux_sym_9990 (V D.subscheme T) y = 1
  range_ι : ∀ (W : Scheme.{u}) (U : W.Opens), Set.range ⇑U.ι.base = (U : Set ↥W)
  range_subschemeι : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      Set.range ⇑I.subschemeι.base = (I.support : Set ↥W)
  support_mul : ∀ (W : Scheme.{u}) (I J : W.IdealSheafData),
      ((I * J).support : Set ↥W) = (I.support : Set ↥W) ∪ (J.support : Set ↥W)
  scheme_sheaf_fld_2 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData),
      AuxNs2963 I →
      ∀ T ∈ irreducibleComponents ↥W, ¬ T ⊆ (I.support : Set ↥W)
  scheme_fld_22 : ∀ (W : Scheme.{u}) (T : Closeds ↥W),
      ((V W T).support : Set ↥W) = (T : Set ↥W)
  top_mul : ∀ (W : Scheme.{u}) (I : W.IdealSheafData), (⊤ : W.IdealSheafData) * I = I
  scheme_sheaf_fld_3 : ∀ (W : Scheme.{u}) (I : W.IdealSheafData) (U : W.Opens)
      (D : (U.toScheme).IdealSheafData) (T : Closeds ↥W) (T' : Closeds ↥(D.subscheme))
      (y : ↥(D.subscheme)),
      (T' : Set ↥(D.subscheme)) = (D.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
      (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (D.support : Set ↥(U.toScheme)) →
      schemeSheafComapDef_15 I (V W T) ((D.subschemeι ≫ U.ι).base y) →
      schemeSheafComapDef_15 ((I.comap U.ι).comap D.subschemeι) (V D.subscheme T') y
  scheme_fld_21 : ∀ (W : Scheme.{u}) (T : Closeds ↥W) (U : W.Opens)
      (T' : Closeds ↥(U.toScheme)),
      (T' : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      (V W T).comap U.ι = V U.toScheme T'

theorem iff_of_scheme_sheaf_lem_13 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {W : Scheme.{u}} {I J : W.IdealSheafData} {x : ↥W} (h : schemeSheafComapDef_15 I J x) :
    x ∈ (I.support : Set ↥W) ↔ x ∈ (J.support : Set ↥W) := by
  have h1 := hV.scheme_sheaf_fld_4 W I J x h
  constructor
  · intro hx
    have hx' : (1 : ℕ∞) ≤ aux_sym_9990 I x := (iff_of_sheaf_lem_11 I x).2 hx
    refine (iff_of_sheaf_lem_11 J x).1 ?_
    rw [← h1]
    exact hx'
  · intro hx
    have hx' : (1 : ℕ∞) ≤ aux_sym_9990 J x := (iff_of_sheaf_lem_11 J x).2 hx
    refine (iff_of_sheaf_lem_11 I x).1 ?_
    rw [h1]
    exact hx'

def AuxNs3282 (V : schemeSheafDef_34.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (_p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ C : SchemeStruct3 W, m = 1 → C.S1 ⊆ (Z.support : Set ↥W) →
    C.aux_sym_5675 ∉ (Z.support : Set ↥W) → C.fld_72 ∉ Mem → C.aux_sym_5675 ∉ Mem →
    schemeSheafComapDef_15 I (V W ⟨C.S1, C.fld_756⟩) C.fld_72 → aux_sym_9990 I C.fld_72 = 1 →
    C.aux_sym_5675 ∈ (I.support : Set ↥W) → False

def schemeSheafDef_4 (V : schemeSheafDef_34.{u}) {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  AuxNs3282 V W p N μ Mem Z

theorem iff_of_scheme_sheaf_lem_33 (V : schemeSheafDef_34.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) :
    schemeSheafDef_4 V W p N μ Mem Z ↔ AuxNs3282 V W p N μ Mem Z := Iff.rfl

theorem of_scheme_sheaf_lem_147 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) :
    Topology.IsInducing ⇑(D.subschemeι ≫ U.ι).base := by
  have h1 : Topology.IsInducing ⇑D.subschemeι.base :=
    (hV.scheme_sheaf_fld U.toScheme D).toIsEmbedding.toIsInducing
  have h2 : Topology.IsInducing ⇑U.ι.base := (hV.scheme_fld_19 W U).toIsInducing
  have h_step_55675 : ⇑(D.subschemeι ≫ U.ι).base = ⇑U.ι.base ∘ ⇑D.subschemeι.base := by
    funext y
    exact hV.base_comp _ _ _ D.subschemeι U.ι y
  rw [h_step_55675]
  exact h2.comp h1

theorem of_scheme_sheaf_lem_140 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (ξ : ↥W) (hξ : IsGenericPoint ξ T) (y : ↥(D.subscheme))
    (hy : (D.subschemeι ≫ U.ι).base y = ξ) :
    IsGenericPoint y ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  aux_lem_6185 (of_scheme_sheaf_lem_147 hV W U D) hξ hy

theorem of_scheme_sheaf_lem_262 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : IsClosed T) :
    IsClosed ((D.subschemeι ≫ U.ι).base ⁻¹' T) :=
  hT.preimage (of_scheme_sheaf_lem_147 hV W U D).continuous

theorem aux_lem_20060 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (W : Scheme.{u}) (U : W.Opens) (D : (U.toScheme).IdealSheafData) (T : Set ↥W)
    (hT : U.ι.base ⁻¹' T ⊆ (D.support : Set ↥(U.toScheme)))
    (x : ↥W) (hxU : x ∈ (U : Set ↥W)) (h_step_14262 : x ∈ T) :
    ∃ y : ↥(D.subscheme), (D.subschemeι ≫ U.ι).base y = x := by
  have hx : x ∈ Set.range ⇑U.ι.base := by
    rw [hV.range_ι W U]
    exact hxU
  obtain ⟨y₀, hy₀⟩ := hx
  have h_step_50149 : y₀ ∈ (D.support : Set ↥(U.toScheme)) := by
    refine hT ?_
    have h' : U.ι.base y₀ ∈ T := by
      rw [hy₀]
      exact h_step_14262
    exact h'
  have h_step_15117 : y₀ ∈ Set.range ⇑D.subschemeι.base := by
    rw [hV.range_subschemeι U.toScheme D]
    exact h_step_50149
  obtain ⟨y, hy⟩ := h_step_15117
  refine ⟨y, ?_⟩
  rw [hV.base_comp _ _ _ D.subschemeι U.ι y, hy, hy₀]

theorem of_scheme_sheaf_lem_96 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (W : Scheme.{u}) (N Z : W.IdealSheafData) (C : SchemeStruct3 W) (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (h_step_40562 : C.pt ∈ (U : Set ↥W)) (h_step_2232 : C.pt ∈ (Z.support : Set ↥W))
    (h_step_11640 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (h_step_3066 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hopen : IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (h_step_36058 : C.aux_sym_5675 ∉ (Z.support : Set ↥W))
    (h_step_27506 : C.aux_sym_5675 ∈ (N.support : Set ↥W)) : False := by
  have h_step_14775 : IsOpen ((U : Set ↥W)) := hV.scheme_fld_8 W U
  have h_step_54596 : C.aux_sym_5675 ∈ (U : Set ↥W) :=
    (C.fld_233.mem_open_set_iff h_step_14775).mpr ⟨C.pt, C.fld_626, h_step_40562⟩
  have h_step_6584 : ⇑U.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← comap_eq_of_scheme_sheaf_lem_187]
    exact h_step_11640
  have h_step_48412 : ⇑U.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H.support : Set ↥(U.toScheme)) := by
    rw [← comap_eq_of_scheme_sheaf_lem_187]
    exact h_step_3066
  obtain ⟨aux_sym_3129, hy0⟩ := aux_lem_20060 hV W U H (Z.support : Set ↥W) h_step_6584 C.pt h_step_40562 h_step_2232
  obtain ⟨y2, hy2⟩ := aux_lem_20060 hV W U H (N.support : Set ↥W) h_step_48412 C.aux_sym_5675 h_step_54596 h_step_27506
  have h_step_14454 : IsGenericPoint y2 ((H.subschemeι ≫ U.ι).base ⁻¹' C.aux_sym_7370) :=
    of_scheme_sheaf_lem_140 hV W U H C.aux_sym_7370 C.aux_sym_5675 C.fld_233 y2 hy2
  have h_step_9633 : IsClosed (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) :=
    (hV.isClosed_support U.toScheme (Z.comap U.ι)).preimage
      (hV.scheme_sheaf_fld U.toScheme H).continuous
  have hA : IsClopen (⇑H.subschemeι.base ⁻¹'
      ((Z.comap U.ι).support : Set ↥(U.toScheme))) := ⟨h_step_9633, hopen⟩
  have hirr : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.aux_sym_7370) := by
    rw [← h_step_14454.def]
    exact isIrreducible_singleton.closure
  have h_step_1584 : aux_sym_3129 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
    rw [comap_eq_of_scheme_sheaf_lem_187]
    show U.ι.base (H.subschemeι.base aux_sym_3129) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H.subschemeι U.ι aux_sym_3129, hy0]
    exact h_step_2232
  have h_step_36054 : aux_sym_3129 ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.aux_sym_7370 := by
    show (H.subschemeι ≫ U.ι).base aux_sym_3129 ∈ C.aux_sym_7370
    rw [hy0]
    exact C.fld_626
  have hsub := hirr.isPreirreducible.isPreconnected.subset_isClopen hA ⟨aux_sym_3129, h_step_36054, h_step_1584⟩
  have h_step_49779 : y2 ∈ ⇑H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme)) :=
    hsub h_step_14454.mem
  apply h_step_36058
  rw [comap_eq_of_scheme_sheaf_lem_187] at h_step_49779
  have h' : U.ι.base (H.subschemeι.base y2) ∈ (Z.support : Set ↥W) := h_step_49779
  rw [← hV.base_comp _ _ _ H.subschemeι U.ι y2, hy2] at h'
  exact h'

private theorem of_scheme_sheaf_lem_8 {V : schemeSheafDef_34.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : (Z.support : Set ↥W) ⊆ Mem) :
    AuxNs3282 V W p I m Mem Z := by
  intro C _ hS1 _ h_step_22308 _ _ _ _
  exact h_step_22308 (h (hS1 C.fld_1471.mem))

private theorem of_scheme_sheaf_lem_66 {V : schemeSheafDef_34.{u}} {k : Type u} [Field k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (I : W.IdealSheafData) (m : ℕ)
    {Mem : Set ↥W} {Z : W.IdealSheafData} (hm : 2 ≤ m) :
    AuxNs3282 V W p I m Mem Z := by
  intro _ hm1 _ _ _ _ _ _ _
  omega

private theorem of_scheme_sheaf_lem_244 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (h_step_53620 : m ≤ μ)
    (aux_sym_5944 : (Z.support : Set ↥W) ⊆ aux_sym_2398 N μ)
    (ih : AuxNs3282 V W p N μ Mem Z) : AuxNs3282 V W p I m Mem Z := by
  intro C hm1 hS1 h_step_36058 h_step_22308 h_step_29331 h_step_43093 h_step_26621 h_step_41539
  have h_step_51009 : C.fld_72 ∈ C.S1 := C.fld_1471.mem
  have hM1 : C.fld_72 ∉ (M.support : Set ↥W) := fun hh => h_step_22308 (hM hh)
  have hM2 : C.aux_sym_5675 ∉ (M.support : Set ↥W) := fun hh => h_step_29331 (hM hh)
  obtain ⟨Uc, h_step_36226, h_step_6525⟩ : ∃ Uc : W.Opens, C.fld_72 ∈ Uc ∧ M.comap Uc.ι = ⊤ :=
    ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, hM1,
      comap_eq_of_scheme_sheaf_lem_174 M _ disjoint_compl_left⟩
  have h_step_16742 : schemeSheafComapDef_15 I N C.fld_72 :=
    ⟨Uc, h_step_36226, by rw [hI, hV.aux_sym_10190, h_step_6525, hV.top_mul]⟩
  have hAN : schemeSheafComapDef_15 N (V W ⟨C.S1, C.fld_756⟩) C.fld_72 :=
    hV.scheme_sheaf_fld_5 W N I (V W ⟨C.S1, C.fld_756⟩) C.fld_72 (of_scheme_sheaf_lem_142 h_step_16742) h_step_43093
  have aux_sym_7333 : aux_sym_9990 M C.fld_72 = 0 := (iff_of_sheaf_lem_6 M C.fld_72).2 hM1
  have hle : aux_sym_9990 N C.fld_72 ≤ 1 := by
    have h2 := le_of_sheaf_lem_30 M N C.fld_72
    rw [aux_sym_7333, zero_add, ← hI, h_step_26621] at h2
    exact h2
  have h_step_31372 : (μ : ℕ∞) ≤ aux_sym_9990 N C.fld_72 := (iff_of_sheaf_lem_16 N μ C.fld_72).1 (aux_sym_5944 (hS1 h_step_51009))
  have h_step_793 : μ ≤ 1 := by exact_mod_cast le_trans h_step_31372 hle
  have hμ1 : μ = 1 := by omega
  have h_step_37533 : aux_sym_9990 N C.fld_72 = 1 := by
    refine le_antisymm hle ?_
    rw [hμ1] at h_step_31372
    exact_mod_cast h_step_31372
  have h_step_20111 : C.aux_sym_5675 ∈ (N.support : Set ↥W) := by
    rw [hI, hV.support_mul] at h_step_41539
    rcases (Set.mem_union _ _ _).1 h_step_41539 with h' | h'
    · exact absurd h' hM2
    · exact h'
  exact ih C hμ1 hS1 h_step_36058 h_step_22308 h_step_29331 hAN h_step_37533 h_step_20111

private theorem of_scheme_sheaf_lem_296 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U₀ : W.Opens) (C : SchemeStruct3 W) (h_step_40562 : C.pt ∈ (U₀ : Set ↥W))
    (key : AuxNs3282 V U₀.toScheme (U₀.ι ≫ p) (I.comap U₀.ι) m (⇑U₀.ι.base ⁻¹' Mem)
      (Z.comap U₀.ι))
    (hm1 : m = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (h_step_36058 : C.aux_sym_5675 ∉ (Z.support : Set ↥W))
    (h_step_22308 : C.fld_72 ∉ Mem) (h_step_29331 : C.aux_sym_5675 ∉ Mem)
    (h_step_43093 : schemeSheafComapDef_15 I (V W ⟨C.S1, C.fld_756⟩) C.fld_72) (h_step_26621 : aux_sym_9990 I C.fld_72 = 1)
    (h_step_41539 : C.aux_sym_5675 ∈ (I.support : Set ↥W)) : False := by
  have h_step_14775 : IsOpen ((U₀ : Set ↥W)) := hV.scheme_fld_8 W U₀
  have h_step_5388 : C.fld_72 ∈ (U₀ : Set ↥W) :=
    (C.fld_1471.mem_open_set_iff h_step_14775).mpr ⟨C.pt, C.fld_962, h_step_40562⟩
  have h_step_54596 : C.aux_sym_5675 ∈ (U₀ : Set ↥W) :=
    (C.fld_233.mem_open_set_iff h_step_14775).mpr ⟨C.pt, C.fld_626, h_step_40562⟩
  have hrange : Set.range ⇑U₀.ι.base = (U₀ : Set ↥W) := hV.range_ι W U₀
  obtain ⟨x1, hx1⟩ : ∃ y, U₀.ι.base y = C.fld_72 := by
    rw [← Set.mem_range, hrange]; exact h_step_5388
  obtain ⟨aux_sym_9368, hx2⟩ : ∃ y, U₀.ι.base y = C.aux_sym_5675 := by
    rw [← Set.mem_range, hrange]; exact h_step_54596
  obtain ⟨x0, hx0⟩ : ∃ y, U₀.ι.base y = C.pt := by
    rw [← Set.mem_range, hrange]; exact h_step_40562
  have hcont : Continuous ⇑U₀.ι.base := (hV.scheme_fld_19 W U₀).continuous
  have hg1 : IsGenericPoint x1 (⇑U₀.ι.base ⁻¹' C.S1) :=
    aux_lem_6185 (hV.scheme_fld_19 W U₀).toIsInducing C.fld_1471 hx1
  have hg2 : IsGenericPoint aux_sym_9368 (⇑U₀.ι.base ⁻¹' C.aux_sym_7370) :=
    aux_lem_6185 (hV.scheme_fld_19 W U₀).toIsInducing C.fld_233 hx2
  refine key
    { S1 := ⇑U₀.ι.base ⁻¹' C.S1
      aux_sym_7370 := ⇑U₀.ι.base ⁻¹' C.aux_sym_7370
      fld_72 := x1
      aux_sym_5675 := aux_sym_9368
      pt := x0
      fld_756 := C.fld_756.preimage hcont
      fld_2695 := C.fld_2695.preimage hcont
      fld_2168 := by
        rw [← hg1.def]
        exact isIrreducible_singleton.closure
      fld_2109 := by
        rw [← hg2.def]
        exact isIrreducible_singleton.closure
      fld_1471 := hg1
      fld_233 := hg2
      fld_962 := by
        show U₀.ι.base x0 ∈ C.S1
        rw [hx0]; exact C.fld_962
      fld_626 := by
        show U₀.ι.base x0 ∈ C.aux_sym_7370
        rw [hx0]; exact C.fld_626 }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [comap_eq_of_scheme_sheaf_lem_187]
    exact Set.preimage_mono hS1
  · rw [comap_eq_of_scheme_sheaf_lem_187]
    intro hcon
    apply h_step_36058
    have h' : U₀.ι.base aux_sym_9368 ∈ (Z.support : Set ↥W) := hcon
    rwa [hx2] at h'
  · intro hcon
    apply h_step_22308
    have h' : U₀.ι.base x1 ∈ Mem := hcon
    rwa [hx1] at h'
  · intro hcon
    apply h_step_29331
    have h' : U₀.ι.base aux_sym_9368 ∈ Mem := hcon
    rwa [hx2] at h'
  · have h1 : schemeSheafComapDef_15 I (V W ⟨C.S1, C.fld_756⟩) (U₀.ι.base x1) := by
      rw [hx1]; exact h_step_43093
    have h2 := hV.scheme_sheaf_fld_6 W U₀ I (V W ⟨C.S1, C.fld_756⟩) x1 h1
    rw [hV.scheme_fld_21 W ⟨C.S1, C.fld_756⟩ U₀
      ⟨⇑U₀.ι.base ⁻¹' C.S1, C.fld_756.preimage hcont⟩ rfl] at h2
    exact h2
  · show aux_sym_9990 (I.comap U₀.ι) x1 = 1
    rw [hV.aux_sym_7727 W U₀ I x1, hx1]
    exact h_step_26621
  · show aux_sym_9368 ∈ ((I.comap U₀.ι).support : Set ↥(U₀.toScheme))
    rw [comap_eq_of_scheme_sheaf_lem_187]
    show U₀.ι.base aux_sym_9368 ∈ (I.support : Set ↥W)
    rw [hx2]
    exact h_step_41539

private theorem of_scheme_sheaf_lem_282 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      AuxNs3282 V (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    AuxNs3282 V W p I m Mem Z := by
  intro C hm1 hS1 h_step_36058 h_step_22308 h_step_29331 h_step_43093 h_step_26621 h_step_41539
  have hz : C.pt ∈ Z.support := hS1 C.fld_962
  exact of_scheme_sheaf_lem_296 hV (U C.pt hz) C (hU C.pt hz) (ih C.pt hz) hm1 hS1 h_step_36058
    h_step_22308 h_step_29331 h_step_43093 h_step_26621 h_step_41539

private theorem of_scheme_sheaf_lem_120 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (C : SchemeStruct3 W) (U₀ : W.Opens) (H₀ : (U₀.toScheme).IdealSheafData)
    (aux_sym_1383 : (H₀.subscheme).IdealSheafData)
    (h_step_40562 : C.pt ∈ (U₀ : Set ↥W))
    (hH : schemeSheafDef_14 (U₀.ι ≫ p) H₀)
    (h_step_3066 : ((N.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (h_step_11640 : ((Z.comap U₀.ι).support : Set ↥(U₀.toScheme)) ⊆
      (H₀.support : Set ↥(U₀.toScheme)))
    (hcomp : AuxNs2963 aux_sym_1383)
    (hloc : ∀ x : ↥(H₀.subscheme), (H₀.subschemeι ≫ U₀.ι).base x ∉ Mem →
      ∃ V' : (H₀.subscheme).Opens, x ∈ V' ∧
        aux_sym_1383.comap V'.ι = ((N.comap U₀.ι).comap H₀.subschemeι).comap V'.ι)
    (key : AuxNs3282 V H₀.subscheme (H₀.subschemeι ≫ (U₀.ι ≫ p)) aux_sym_1383 μ
      (⇑(H₀.subschemeι ≫ U₀.ι).base ⁻¹' Mem) ((Z.comap U₀.ι).comap H₀.subschemeι))
    (hm1 : μ = 1) (hS1 : C.S1 ⊆ (Z.support : Set ↥W)) (h_step_36058 : C.aux_sym_5675 ∉ (Z.support : Set ↥W))
    (h_step_22308 : C.fld_72 ∉ Mem) (h_step_29331 : C.aux_sym_5675 ∉ Mem)
    (h_step_43093 : schemeSheafComapDef_15 N (V W ⟨C.S1, C.fld_756⟩) C.fld_72) (h_step_37313 : aux_sym_9990 N C.fld_72 = 1)
    (h_step_27506 : C.aux_sym_5675 ∈ (N.support : Set ↥W)) : False := by
  have h_step_2232 : C.pt ∈ (Z.support : Set ↥W) := hS1 C.fld_962
  have h_step_14775 : IsOpen ((U₀ : Set ↥W)) := hV.scheme_fld_8 W U₀
  have h_step_5388 : C.fld_72 ∈ (U₀ : Set ↥W) :=
    (C.fld_1471.mem_open_set_iff h_step_14775).mpr ⟨C.pt, C.fld_962, h_step_40562⟩
  have h_step_54596 : C.aux_sym_5675 ∈ (U₀ : Set ↥W) :=
    (C.fld_233.mem_open_set_iff h_step_14775).mpr ⟨C.pt, C.fld_626, h_step_40562⟩
  have h_step_6584 : ⇑U₀.ι.base ⁻¹' (Z.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← comap_eq_of_scheme_sheaf_lem_187]
    exact h_step_11640
  have h_step_48412 : ⇑U₀.ι.base ⁻¹' (N.support : Set ↥W) ⊆ (H₀.support : Set ↥(U₀.toScheme)) := by
    rw [← comap_eq_of_scheme_sheaf_lem_187]
    exact h_step_3066
  obtain ⟨aux_sym_2778, hy1⟩ := aux_lem_20060 hV W U₀ H₀ (Z.support : Set ↥W) h_step_6584 C.fld_72 h_step_5388
    (hS1 C.fld_1471.mem)
  obtain ⟨aux_sym_3129, hy0⟩ := aux_lem_20060 hV W U₀ H₀ (Z.support : Set ↥W) h_step_6584 C.pt h_step_40562 h_step_2232
  obtain ⟨y2, hy2⟩ := aux_lem_20060 hV W U₀ H₀ (N.support : Set ↥W) h_step_48412 C.aux_sym_5675 h_step_54596
    h_step_27506
  have h_step_5188 : IsGenericPoint aux_sym_2778 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    of_scheme_sheaf_lem_140 hV W U₀ H₀ C.S1 C.fld_72 C.fld_1471 aux_sym_2778 hy1
  have h_step_14454 : IsGenericPoint y2 ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.aux_sym_7370) :=
    of_scheme_sheaf_lem_140 hV W U₀ H₀ C.aux_sym_7370 C.aux_sym_5675 C.fld_233 y2 hy2
  have h_step_21150 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) :=
    of_scheme_sheaf_lem_262 hV W U₀ H₀ C.S1 C.fld_756
  have h_step_8237 : IsClosed ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.aux_sym_7370) :=
    of_scheme_sheaf_lem_262 hV W U₀ H₀ C.aux_sym_7370 C.fld_2695
  have hA1 : schemeSheafComapDef_15 aux_sym_1383 ((N.comap U₀.ι).comap H₀.subschemeι) aux_sym_2778 := by
    refine hloc aux_sym_2778 ?_
    rw [hy1]
    exact h_step_22308
  have hA2 : schemeSheafComapDef_15 ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_step_21150⟩) aux_sym_2778 := by
    refine hV.scheme_sheaf_fld_3 W N U₀ H₀ ⟨C.S1, C.fld_756⟩
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_step_21150⟩ aux_sym_2778 rfl ?_ ?_
    · exact fun a ha => h_step_6584 (Set.preimage_mono hS1 ha)
    · rw [hy1]
      exact h_step_43093
  have aux_sym_5044 : schemeSheafComapDef_15 aux_sym_1383 (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_step_21150⟩) aux_sym_2778 :=
    hV.scheme_sheaf_fld_5 H₀.subscheme aux_sym_1383 ((N.comap U₀.ι).comap H₀.subschemeι)
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_step_21150⟩) aux_sym_2778 hA1 hA2
  have h_step_20617 : aux_sym_2778 ∈ (aux_sym_1383.support : Set ↥(H₀.subscheme)) := by
    refine (iff_of_scheme_sheaf_lem_13 hV aux_sym_5044).2 ?_
    rw [hV.scheme_fld_22]
    exact h_step_5188.mem
  have h_step_47993 : ((H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1) ∉
      irreducibleComponents ↥(H₀.subscheme) := by
    intro hmem
    refine hV.scheme_sheaf_fld_2 H₀.subscheme aux_sym_1383 hcomp _ hmem ?_
    rw [← h_step_5188.def]
    exact (hV.isClosed_support H₀.subscheme aux_sym_1383).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr h_step_20617)
  have h_step_18590 : aux_sym_9990 (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_step_21150⟩) aux_sym_2778 = 1 :=
    hV.scheme_fld_11 k W p U₀ H₀ hH
      ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_step_21150⟩ aux_sym_2778 h_step_5188 h_step_47993
  have h_step_34989 : aux_sym_9990 aux_sym_1383 aux_sym_2778 = 1 := by
    rw [hV.scheme_sheaf_fld_4 H₀.subscheme aux_sym_1383
      (V H₀.subscheme ⟨(H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1, h_step_21150⟩) aux_sym_2778 aux_sym_5044]
    exact h_step_18590
  have h_step_25448 : schemeSheafComapDef_15 aux_sym_1383 ((N.comap U₀.ι).comap H₀.subschemeι) y2 := by
    refine hloc y2 ?_
    rw [hy2]
    exact h_step_29331
  have h_step_31631 : y2 ∈ (aux_sym_1383.support : Set ↥(H₀.subscheme)) := by
    refine (iff_of_scheme_sheaf_lem_13 hV h_step_25448).2 ?_
    rw [comap_eq_of_scheme_sheaf_lem_187, comap_eq_of_scheme_sheaf_lem_187]
    show U₀.ι.base (H₀.subschemeι.base y2) ∈ (N.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2]
    exact h_step_27506
  refine key
    { S1 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.S1
      aux_sym_7370 := (H₀.subschemeι ≫ U₀.ι).base ⁻¹' C.aux_sym_7370
      fld_72 := aux_sym_2778
      aux_sym_5675 := y2
      pt := aux_sym_3129
      fld_756 := h_step_21150
      fld_2695 := h_step_8237
      fld_2168 := by
        rw [← h_step_5188.def]
        exact isIrreducible_singleton.closure
      fld_2109 := by
        rw [← h_step_14454.def]
        exact isIrreducible_singleton.closure
      fld_1471 := h_step_5188
      fld_233 := h_step_14454
      fld_962 := by
        show (H₀.subschemeι ≫ U₀.ι).base aux_sym_3129 ∈ C.S1
        rw [hy0]; exact C.fld_962
      fld_626 := by
        show (H₀.subschemeι ≫ U₀.ι).base aux_sym_3129 ∈ C.aux_sym_7370
        rw [hy0]; exact C.fld_626 }
    hm1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [comap_eq_of_scheme_sheaf_lem_187, comap_eq_of_scheme_sheaf_lem_187]
    intro a ha
    show U₀.ι.base (H₀.subschemeι.base a) ∈ (Z.support : Set ↥W)
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι a]
    exact hS1 ha
  · rw [comap_eq_of_scheme_sheaf_lem_187, comap_eq_of_scheme_sheaf_lem_187]
    intro hcon
    apply h_step_36058
    have h' : U₀.ι.base (H₀.subschemeι.base y2) ∈ (Z.support : Set ↥W) := hcon
    rw [← hV.base_comp _ _ _ H₀.subschemeι U₀.ι y2, hy2] at h'
    exact h'
  · intro hcon
    apply h_step_22308
    have h' : (H₀.subschemeι ≫ U₀.ι).base aux_sym_2778 ∈ Mem := hcon
    rwa [hy1] at h'
  · intro hcon
    apply h_step_29331
    have h' : (H₀.subschemeι ≫ U₀.ι).base y2 ∈ Mem := hcon
    rwa [hy2] at h'
  · exact aux_sym_5044
  · exact h_step_34989
  · exact h_step_31631

private theorem of_scheme_sheaf_lem_109 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), ((U z hz).toScheme).IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), schemeSheafDef_14 ((U z hz).ι ≫ p) (H z hz))
    (h_step_3066 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (h_step_11640 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme)) ⊆
        ((H z hz).support : Set ↥((U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (((H z hz)).subscheme).IdealSheafData)
    (h_step_55074 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥((U z hz).toScheme))))
    (h_step_53375 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some aux_sym_1383 → AuxNs2963 aux_sym_1383)
    (h_step_12252 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some aux_sym_1383 → ∀ x : ↥((H z hz).subscheme),
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V' : ((H z hz).subscheme).Opens, x ∈ V' ∧
          aux_sym_1383.comap V'.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V'.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : ((H z hz).subscheme).IdealSheafData),
      J z hz = some aux_sym_1383 →
      AuxNs3282 V ((H z hz).subscheme) ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) aux_sym_1383 μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    AuxNs3282 V W p N μ Mem Z := by
  intro C hm1 hS1 h_step_36058 h_step_22308 h_step_29331 h_step_43093 h_step_26621 h_step_27506
  have hz : C.pt ∈ Z.support := hS1 C.fld_962
  have h_step_2232 : C.pt ∈ (Z.support : Set ↥W) := hS1 C.fld_962
  rcases h_step_16957 : J C.pt hz with _ | aux_sym_1383
  · exact of_scheme_sheaf_lem_96 hV W N Z C (U C.pt hz) (H C.pt hz) (hU C.pt hz) h_step_2232
      (h_step_11640 C.pt hz) (h_step_3066 C.pt hz) (h_step_55074 C.pt hz h_step_16957) h_step_36058 h_step_27506
  · exact of_scheme_sheaf_lem_120 hV C (U C.pt hz) (H C.pt hz) aux_sym_1383 (hU C.pt hz) (hH C.pt hz)
      (h_step_3066 C.pt hz) (h_step_11640 C.pt hz) (h_step_53375 C.pt hz aux_sym_1383 h_step_16957) (h_step_12252 C.pt hz aux_sym_1383 h_step_16957)
      (ih C.pt hz aux_sym_1383 h_step_16957) hm1 hS1 h_step_36058 h_step_22308 h_step_29331 h_step_43093 h_step_26621 h_step_27506

theorem of_scheme_sheaf_lem_245 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : AuxNs3813 W p I m Mem Z) : AuxNs3282 V W p I m Mem Z := by
  refine AuxNs3813.rec
    (motive_1 := fun W' p' I' m' h_step_8331 Z' _ => AuxNs3282 V W' p' I' m' h_step_8331 Z')
    (motive_2 := fun W' p' N' μ' h_step_8331 Z' _ => AuxNs3282 V W' p' N' μ' h_step_8331 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' h_step_8331 Z' hmem
    exact of_scheme_sheaf_lem_8 I' m' hmem
  · intro W' p' I' m' h_step_8331 Z' hm
    exact of_scheme_sheaf_lem_66 I' m' hm
  · intro W' p' I' m' h_step_8331 Z' M' N' μ' hI' hM' h_step_25950 hZ' h_step_55208 h_step_33523
    exact of_scheme_sheaf_lem_244 hV M' N' μ' hI' hM' h_step_25950 hZ' h_step_33523
  · intro W' p' I' m' h_step_8331 Z' U' hU' h_step_55208 h_step_33523
    exact of_scheme_sheaf_lem_282 hV U' hU' h_step_33523
  · intro W' p' N' μ' h_step_8331 Z' hmem
    exact of_scheme_sheaf_lem_8 N' μ' hmem
  · intro W' p' N' μ' h_step_8331 Z' h_step_53620
    exact of_scheme_sheaf_lem_66 N' μ' h_step_53620
  · intro W' p' N' μ' h_step_8331 Z' U' hU' h_step_55208 h_step_33523
    exact of_scheme_sheaf_lem_282 hV U' hU' h_step_33523
  · intro W' p' N' μ' h_step_8331 Z' U' hU' H' h_step_47210 h_step_50599 h_step_36019 J' h_step_49408 h_step_17560 h_step_54022 h_step_53118 h_step_33523
    exact of_scheme_sheaf_lem_109 hV U' hU' H' h_step_47210 h_step_50599 h_step_36019 J' h_step_49408 h_step_17560 h_step_54022 h_step_33523

theorem of_scheme_sheaf_lem_288 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    {k : Type u} [Field k] {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (h : AuxNs1066 W p N μ Mem Z) : schemeSheafDef_4 V W p N μ Mem Z := by
  show AuxNs3282 V W p N μ Mem Z
  refine AuxNs1066.rec
    (motive_1 := fun W' p' I' m' h_step_8331 Z' _ => AuxNs3282 V W' p' I' m' h_step_8331 Z')
    (motive_2 := fun W' p' N' μ' h_step_8331 Z' _ => AuxNs3282 V W' p' N' μ' h_step_8331 Z')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W' p' I' m' h_step_8331 Z' hmem
    exact of_scheme_sheaf_lem_8 I' m' hmem
  · intro W' p' I' m' h_step_8331 Z' hm
    exact of_scheme_sheaf_lem_66 I' m' hm
  · intro W' p' I' m' h_step_8331 Z' M' N' μ' hI' hM' h_step_25950 hZ' h_step_55208 h_step_33523
    exact of_scheme_sheaf_lem_244 hV M' N' μ' hI' hM' h_step_25950 hZ' h_step_33523
  · intro W' p' I' m' h_step_8331 Z' U' hU' h_step_55208 h_step_33523
    exact of_scheme_sheaf_lem_282 hV U' hU' h_step_33523
  · intro W' p' N' μ' h_step_8331 Z' hmem
    exact of_scheme_sheaf_lem_8 N' μ' hmem
  · intro W' p' N' μ' h_step_8331 Z' h_step_53620
    exact of_scheme_sheaf_lem_66 N' μ' h_step_53620
  · intro W' p' N' μ' h_step_8331 Z' U' hU' h_step_55208 h_step_33523
    exact of_scheme_sheaf_lem_282 hV U' hU' h_step_33523
  · intro W' p' N' μ' h_step_8331 Z' U' hU' H' h_step_47210 h_step_50599 h_step_36019 J' h_step_49408 h_step_17560 h_step_54022 h_step_53118 h_step_33523
    exact of_scheme_sheaf_lem_109 hV U' hU' H' h_step_47210 h_step_50599 h_step_36019 J' h_step_49408 h_step_17560 h_step_54022 h_step_33523

end AuxNs6572.AuxNs2584
