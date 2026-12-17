import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafContinuous
import Reductions.Scheme.SchemeSheafOptionLe

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572.AuxNs2584

structure SchemeStruct5 (W : Scheme.{u}) where
  S : Set ↥W
  aux_sym_6817 : ↥W
  pt : ↥W
  fld_2380 : IsClosed S
  fld_622 : IsIrreducible S
  fld_620 : IsGenericPoint aux_sym_6817 S
  fld_839 : pt ∈ S

structure SchemeSheafStruct (V : schemeSheafDef_34.{u}) : Prop where
  scheme_fld_11 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), aux_sym_9990 (V W T) x = 1
  scheme_fld_3 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p)
  scheme_fld_4 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      schemeSheafDef_14 (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((V W T).subschemeι ≫ p) →
        Smooth ((V H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p)))
  scheme_fld_24 : ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((V W T).subschemeι ≫ p) →
      Smooth ((V U.toScheme S).subschemeι ≫ (U.ι ≫ p))

def schemeSheafDef_38 (V : schemeSheafDef_34.{u}) {k : Type u} [Field k] [CharZero k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) : Prop :=
  ∀ C : SchemeStruct5 W, Smooth p → m = 1 →
    Smooth ((V W ⟨C.S, C.fld_2380⟩).subschemeι ≫ p) →
    (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S) →
    C.aux_sym_6817 ∉ (Z.support : Set ↥W) →
    Disjoint C.S Mem →
    (∀ x ∈ C.S, schemeSheafComapDef_15 I (V W ⟨C.S, C.fld_2380⟩) x) →
    C.pt ∈ (Z.support : Set ↥W) → False

theorem subset_of_scheme_sheaf_lem_34 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (W : Scheme.{u}) (N : W.IdealSheafData) (T : Set ↥W) (hT : IsClosed T)
    (h_step_43093 : ∀ x ∈ T, schemeSheafComapDef_15 N (V W ⟨T, hT⟩) x) :
    T ⊆ (N.support : Set ↥W) := by
  intro x hx
  rw [iff_of_scheme_sheaf_lem_13 hV (h_step_43093 x hx), hV.scheme_fld_22 W ⟨T, hT⟩]
  exact hx

private theorem mem_of_scheme_lem_16 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (W : Scheme.{u}) (U : W.Opens) (T : Set ↥W) (hT : IsClosed T)
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T) :
    ∀ E ∈ irreducibleComponents ↥(U.toScheme), ¬ E ⊆ U.ι.base ⁻¹' T := by
  intro E hE hsub
  have h_step_14945 : IsIrreducible E := hE.1
  have hrange := hV.range_ι W U
  have hcont : Continuous ⇑U.ι.base := (hV.scheme_fld_19 W U).continuous
  have h_step_43743 : ∀ y : ↥(U.toScheme), U.ι.base y ∈ (U : Set ↥W) := by
    intro y
    rw [← hrange]
    exact Set.mem_range_self y
  obtain ⟨aux_sym_3129, hy0⟩ := h_step_14945.nonempty
  have h_step_5657 : IsIrreducible (U.ι.base '' E) := h_step_14945.image _ hcont.continuousOn
  obtain ⟨aux_sym_1100, h_step_35550, h_step_7981, h_step_31666⟩ :=
    exists_preirreducible (closure (U.ι.base '' E)) h_step_5657.closure.2
  have h_step_3324 : IsIrreducible aux_sym_1100 := ⟨h_step_5657.closure.1.mono h_step_7981, h_step_35550⟩
  have h_step_12919 : aux_sym_1100 ∈ irreducibleComponents ↥W :=
    ⟨h_step_3324, fun u hu h_step_18853 => (h_step_31666 u hu.2 h_step_18853).le⟩
  have h_step_26938 : E ⊆ U.ι.base ⁻¹' aux_sym_1100 := by
    intro y hy
    exact h_step_7981 (subset_closure ⟨y, hy, rfl⟩)
  have hZU : (aux_sym_1100 ∩ (U : Set ↥W)).Nonempty := ⟨U.ι.base aux_sym_3129, h_step_26938 hy0, h_step_43743 aux_sym_3129⟩
  have h_step_4551 : IsIrreducible (aux_sym_1100 ∩ (U : Set ↥W)) :=
    AuxNs6572.aux_lem_32559 h_step_3324 (hV.scheme_fld_8 W U) hZU
  have h_step_16799 : (aux_sym_1100 ∩ (U : Set ↥W)) ⊆ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact Set.inter_subset_right
  have hPirr : IsIrreducible (U.ι.base ⁻¹' (aux_sym_1100 ∩ (U : Set ↥W))) :=
    AuxNs6572.aux_lem_15791 (hV.scheme_fld_19 W U) h_step_4551 h_step_16799
  have h_step_44488 : U.ι.base ⁻¹' (aux_sym_1100 ∩ (U : Set ↥W)) = U.ι.base ⁻¹' aux_sym_1100 := by
    ext y
    constructor
    · intro hy
      exact hy.1
    · intro hy
      exact ⟨hy, h_step_43743 y⟩
  rw [h_step_44488] at hPirr
  have h_step_36498 : U.ι.base ⁻¹' aux_sym_1100 ⊆ E := hE.2 hPirr h_step_26938
  have hZT : aux_sym_1100 ∩ (U : Set ↥W) ⊆ T := by
    rintro x ⟨h_step_48475, hxU⟩
    rw [← hrange] at hxU
    obtain ⟨y, rfl⟩ := hxU
    exact hsub (h_step_36498 h_step_48475)
  have h_step_22980 : IsClosed aux_sym_1100 := isClosed_of_mem_irreducibleComponents aux_sym_1100 h_step_12919
  refine hcomp aux_sym_1100 h_step_12919 ?_
  rw [← AuxNs6572.aux_eq_lem_4302 h_step_22980 h_step_3324 (hV.scheme_fld_8 W U) hZU]
  exact closure_minimal hZT hT

private theorem eq_of_scheme_sheaf_lem_24 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (hG : SchemeSheafStruct V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} (C : SchemeStruct5 W)
    (hp : Smooth p)
    (aux_sym_4595 : Smooth ((V W ⟨C.S, C.fld_2380⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (h_step_43093 : ∀ x ∈ C.S, schemeSheafComapDef_15 I (V W ⟨C.S, C.fld_2380⟩) x)
    {x : ↥W} (hx : x ∈ C.S) : aux_sym_9990 I x = 1 := by
  rw [hV.scheme_sheaf_fld_4 W I (V W ⟨C.S, C.fld_2380⟩) x (h_step_43093 x hx)]
  exact hG.scheme_fld_11 k W p hp ⟨C.S, C.fld_2380⟩ C.fld_622 aux_sym_4595 hcomp x hx

theorem of_scheme_sheaf_lem_37 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (hG : SchemeSheafStruct V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (I Z : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (C : SchemeStruct5 W) (U : W.Opens) (h_step_40562 : C.pt ∈ (U : Set ↥W))
    (h_step_37681 : schemeSheafDef_38 V U.toScheme (U.ι ≫ p) (I.comap U.ι) m
      (U.ι.base ⁻¹' Mem) (Z.comap U.ι))
    (hp : Smooth p) (hm : m = 1)
    (aux_sym_4595 : Smooth ((V W ⟨C.S, C.fld_2380⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.aux_sym_6817 ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (h_step_43093 : ∀ x ∈ C.S, schemeSheafComapDef_15 I (V W ⟨C.S, C.fld_2380⟩) x)
    (aux_sym_2202 : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have hcont : Continuous ⇑U.ι.base := (hV.scheme_fld_19 W U).continuous
  have hrange := hV.range_ι W U
  have h_step_5759 : C.aux_sym_6817 ∈ (U : Set ↥W) :=
    (C.fld_620.mem_open_set_iff (hV.scheme_fld_8 W U)).mpr ⟨C.pt, C.fld_839, h_step_40562⟩
  have h_step_34095 : C.aux_sym_6817 ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact h_step_5759
  have h_step_10230 : C.pt ∈ Set.range ⇑U.ι.base := by
    rw [hrange]
    exact h_step_40562
  obtain ⟨aux_sym_3129, hy0⟩ := h_step_34095
  obtain ⟨aux_sym_2778, hy1⟩ := h_step_10230
  have h_step_42321 : IsClosed (U.ι.base ⁻¹' C.S) := C.fld_2380.preimage hcont
  have h_step_41060 : IsGenericPoint aux_sym_3129 (U.ι.base ⁻¹' C.S) :=
    AuxNs6572.aux_lem_6185 (hV.scheme_fld_19 W U).toIsInducing
      C.fld_620 hy0
  have h_step_46238 : IsIrreducible (U.ι.base ⁻¹' C.S) := by
    rw [← h_step_41060]
    exact isIrreducible_singleton.closure
  have h_step_50705 : aux_sym_2778 ∈ U.ι.base ⁻¹' C.S := by
    show U.ι.base aux_sym_2778 ∈ C.S
    rw [hy1]
    exact C.fld_839
  refine h_step_37681 ⟨U.ι.base ⁻¹' C.S, aux_sym_3129, aux_sym_2778, h_step_42321, h_step_46238, h_step_41060, h_step_50705⟩
    (hG.scheme_fld_3 k W p U hp) hm
    (hG.scheme_fld_24 k W p U ⟨C.S, C.fld_2380⟩ ⟨U.ι.base ⁻¹' C.S, h_step_42321⟩ rfl aux_sym_4595)
    (mem_of_scheme_lem_16 hV W U C.S C.fld_2380 hcomp) ?_ ?_ ?_ ?_
  · intro hmem
    apply hxi
    have h1 : (1 : ℕ∞) ≤ aux_sym_9990 (Z.comap U.ι) aux_sym_3129 :=
      (iff_of_sheaf_lem_11 (Z.comap U.ι) aux_sym_3129).mpr hmem
    rw [hV.aux_sym_7727 W U Z aux_sym_3129, hy0] at h1
    exact (iff_of_sheaf_lem_11 Z C.aux_sym_6817).mp h1
  · rw [Set.disjoint_left]
    intro y hy hy2
    exact (Set.disjoint_left.mp hdisj hy) hy2
  · intro y hy
    have h1 := hV.scheme_sheaf_fld_6 W U I (V W ⟨C.S, C.fld_2380⟩) y (h_step_43093 _ hy)
    rw [hV.scheme_fld_21 W ⟨C.S, C.fld_2380⟩ U ⟨U.ι.base ⁻¹' C.S, h_step_42321⟩ rfl] at h1
    exact h1
  · have h1 : (1 : ℕ∞) ≤ aux_sym_9990 Z C.pt := (iff_of_sheaf_lem_11 Z C.pt).mpr aux_sym_2202
    rw [← hy1, ← hV.aux_sym_7727 W U Z aux_sym_2778] at h1
    exact (iff_of_sheaf_lem_11 (Z.comap U.ι) aux_sym_2778).mp h1

private theorem of_scheme_sheaf_lem_157 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (hG : SchemeSheafStruct V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (N Z : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (C : SchemeStruct5 W) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (h_step_40562 : C.pt ∈ (U : Set ↥W))
    (hH : schemeSheafDef_14 (U.ι ≫ p) H)
    (h_step_3066 : ((N.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (h_step_11640 : ((Z.comap U.ι).support : Set ↥(U.toScheme)) ⊆ (H.support : Set ↥(U.toScheme)))
    (J : Option ((H.subscheme).IdealSheafData))
    (h_step_55074 : J = none →
      IsOpen (H.subschemeι.base ⁻¹' ((Z.comap U.ι).support : Set ↥(U.toScheme))))
    (h_step_53375 : ∀ aux_sym_1383, J = some aux_sym_1383 → AuxNs2963 aux_sym_1383)
    (h_step_12252 : ∀ aux_sym_1383, J = some aux_sym_1383 → ∀ x : ↥(H.subscheme),
      (H.subschemeι ≫ U.ι).base x ∉ Mem →
      ∃ V' : (H.subscheme).Opens, x ∈ V' ∧
        aux_sym_1383.comap V'.ι = ((N.comap U.ι).comap H.subschemeι).comap V'.ι)
    (ih : ∀ aux_sym_1383, J = some aux_sym_1383 →
      schemeSheafDef_38 V H.subscheme (H.subschemeι ≫ (U.ι ≫ p)) aux_sym_1383 μ
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) ((Z.comap U.ι).comap H.subschemeι))
    (hp : Smooth p) (hm : μ = 1)
    (aux_sym_4595 : Smooth ((V W ⟨C.S, C.fld_2380⟩).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ C.S)
    (hxi : C.aux_sym_6817 ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint C.S Mem)
    (h_step_43093 : ∀ x ∈ C.S, schemeSheafComapDef_15 N (V W ⟨C.S, C.fld_2380⟩) x)
    (aux_sym_2202 : C.pt ∈ (Z.support : Set ↥W)) : False := by
  have h_step_4275 : C.aux_sym_6817 ∈ C.S := C.fld_620.mem
  have h_step_38740 : aux_sym_9990 N C.aux_sym_6817 = 1 :=
    eq_of_scheme_sheaf_lem_24 hV hG C hp aux_sym_4595 hcomp h_step_43093 h_step_4275
  have h_step_22026 : C.aux_sym_6817 ∈ (N.support : Set ↥W) :=
    (iff_of_sheaf_lem_11 N C.aux_sym_6817).mp (le_of_eq h_step_38740.symm)
  cases aux_sym_5952 : J with
  | none =>
    exact of_scheme_sheaf_lem_96 hV W N Z
      ⟨C.S, C.S, C.aux_sym_6817, C.aux_sym_6817, C.pt, C.fld_2380, C.fld_2380, C.fld_622, C.fld_622, C.fld_620,
        C.fld_620, C.fld_839, C.fld_839⟩ U H h_step_40562 aux_sym_2202 h_step_11640 h_step_3066 (h_step_55074 aux_sym_5952) hxi h_step_22026
  | some aux_sym_1383 =>
    have h_step_11902 := ih aux_sym_1383 aux_sym_5952
    have h_step_5759 : C.aux_sym_6817 ∈ (U : Set ↥W) :=
      (C.fld_620.mem_open_set_iff (hV.scheme_fld_8 W U)).mpr ⟨C.pt, C.fld_839, h_step_40562⟩
    have h_step_34918 : C.S ⊆ (N.support : Set ↥W) :=
      subset_of_scheme_sheaf_lem_34 hV W N C.S C.fld_2380 h_step_43093
    have h_step_28779 : (U.ι.base ⁻¹' C.S) ⊆ (H.support : Set ↥(U.toScheme)) := by
      intro y hy
      apply h_step_3066
      rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem_187]
      exact h_step_34918 hy
    obtain ⟨aux_sym_3129, hy0⟩ := aux_lem_20060 hV W U H C.S h_step_28779 C.aux_sym_6817 h_step_5759 h_step_4275
    obtain ⟨aux_sym_2778, hy1⟩ := aux_lem_20060 hV W U H C.S h_step_28779 C.pt h_step_40562 C.fld_839
    have h_step_42321 : IsClosed ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      of_scheme_sheaf_lem_262 hV W U H C.S C.fld_2380
    have h_step_41060 : IsGenericPoint aux_sym_3129 ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) :=
      of_scheme_sheaf_lem_140 hV W U H C.S C.aux_sym_6817 C.fld_620 aux_sym_3129 hy0
    have h_step_46238 : IsIrreducible ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) := by
      rw [← h_step_41060]
      exact isIrreducible_singleton.closure
    have h_step_50705 : aux_sym_2778 ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      show (H.subschemeι ≫ U.ι).base aux_sym_2778 ∈ C.S
      rw [hy1]
      exact C.fld_839
    have h_step_36376 : ∀ x ∈ (H.subschemeι ≫ U.ι).base ⁻¹' C.S,
        schemeSheafComapDef_15 aux_sym_1383 (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_step_42321⟩) x := by
      intro x hx
      have h1 : schemeSheafComapDef_15 ((N.comap U.ι).comap H.subschemeι)
          (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_step_42321⟩) x :=
        hV.scheme_sheaf_fld_3 W N U H ⟨C.S, C.fld_2380⟩
          ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_step_42321⟩ x rfl h_step_28779 (h_step_43093 _ hx)
      have h2 : schemeSheafComapDef_15 aux_sym_1383 ((N.comap U.ι).comap H.subschemeι) x :=
        h_step_12252 aux_sym_1383 aux_sym_5952 x (Set.disjoint_left.mp hdisj hx)
      exact hV.scheme_sheaf_fld_5 H.subscheme aux_sym_1383 ((N.comap U.ι).comap H.subschemeι)
        (V H.subscheme ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_step_42321⟩) x h2 h1
    have h_step_33663 : ((H.subschemeι ≫ U.ι).base ⁻¹' C.S) ⊆ (aux_sym_1383.support : Set ↥(H.subscheme)) :=
      subset_of_scheme_sheaf_lem_34 hV H.subscheme aux_sym_1383 ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        h_step_42321 h_step_36376
    have h_step_18538 : ∀ E ∈ irreducibleComponents ↥(H.subscheme),
        ¬ E ⊆ (H.subschemeι ≫ U.ι).base ⁻¹' C.S := by
      intro E hE h_step_55409
      exact hV.scheme_sheaf_fld_2 H.subscheme aux_sym_1383 (h_step_53375 aux_sym_1383 aux_sym_5952) E hE
        (h_step_55409.trans h_step_33663)
    have hsupp : ∀ x : ↥(H.subscheme),
        x ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) ↔
          (H.subschemeι ≫ U.ι).base x ∈ (Z.support : Set ↥W) := by
      intro x
      constructor
      · intro hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem_187] at hx
          exact hx
        have h2 : (U.ι.base (H.subschemeι.base x)) ∈ (Z.support : Set ↥W) := by
          rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem_187] at h1
          exact h1
        rw [hV.base_comp]
        exact h2
      · intro hx
        rw [hV.base_comp] at hx
        have h1 : (H.subschemeι.base x) ∈ ((Z.comap U.ι).support : Set ↥(U.toScheme)) := by
          rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem_187]
          exact hx
        rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem_187]
        exact h1
    have h_step_44406 : aux_sym_3129 ∉ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      intro hmem
      apply hxi
      have h1 := (hsupp aux_sym_3129).mp hmem
      rw [hy0] at h1
      exact h1
    have h_step_32494 : aux_sym_2778 ∈ ((((Z.comap U.ι).comap H.subschemeι)).support : Set ↥(H.subscheme)) := by
      refine (hsupp aux_sym_2778).mpr ?_
      rw [hy1]
      exact aux_sym_2202
    have h_step_7496 : Disjoint ((H.subschemeι ≫ U.ι).base ⁻¹' C.S)
        ((H.subschemeι ≫ U.ι).base ⁻¹' Mem) := by
      rw [Set.disjoint_left]
      intro x hx hx2
      exact (Set.disjoint_left.mp hdisj hx) hx2
    have hsmooth : Smooth (H.subschemeι ≫ (U.ι ≫ p)) :=
      ((iff_of_scheme_sheaf_lem_36 (U.ι ≫ p) H).mp hH).2
    have h_step_53671 : Smooth ((V H.subscheme
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_step_42321⟩).subschemeι ≫
        (H.subschemeι ≫ (U.ι ≫ p))) :=
      hG.scheme_fld_4 k W p U H hH ⟨C.S, C.fld_2380⟩
        ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, h_step_42321⟩ rfl h_step_28779 aux_sym_4595
    exact h_step_11902 ⟨(H.subschemeι ≫ U.ι).base ⁻¹' C.S, aux_sym_3129, aux_sym_2778, h_step_42321, h_step_46238, h_step_41060, h_step_50705⟩
      hsmooth hm h_step_53671 h_step_18538 h_step_44406 h_step_7496 h_step_36376 h_step_32494

theorem of_scheme_sheaf_lem_110 {V : schemeSheafDef_34.{u}} (hV : SchemeSheafComapStruct3 V)
    (hG : SchemeSheafStruct V) {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : AuxNs3813 W p I m Mem Z) :
    schemeSheafDef_38 V W p I m Mem Z := by
  refine AuxNs3813.rec
    (motive_1 := fun W p I m Mem Z _ => schemeSheafDef_38 V W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => schemeSheafDef_38 V W p N μ Mem Z)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro W p I m Mem Z h_step_1794 C hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
    exact (Set.disjoint_left.mp hdisj C.fld_839) (h_step_1794 aux_sym_2202)
  · intro W p I m Mem Z aux_sym_3668 C hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
    omega
  · intro W p I m Mem Z M N μ hI hM h_step_53620 hZc h_step_35614 ih C hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
    have hIN : ∀ x ∈ C.S, schemeSheafComapDef_15 I N x := by
      intro x hx
      have h_step_42628 : x ∉ (M.support : Set ↥W) := fun hmm =>
        (Set.disjoint_left.mp hdisj hx) (hM hmm)
      obtain ⟨Uc, h_step_5608, h_step_44382⟩ :
          ∃ Uc : W.Opens, x ∈ Uc ∧ Disjoint ((Uc : Set ↥W)) (M.support : Set ↥W) :=
        ⟨⟨(M.support : Set ↥W)ᶜ, (hV.isClosed_support W M).isOpen_compl⟩, h_step_42628,
          disjoint_compl_left⟩
      refine ⟨Uc, h_step_5608, ?_⟩
      have h_step_1084 : M.comap Uc.ι = ⊤ := AuxNs6572.comap_eq_of_scheme_sheaf_lem_174 M Uc h_step_44382
      rw [hI, hV.aux_sym_10190 W Uc.toScheme Uc.ι M N, h_step_1084, hV.top_mul]
    have h_step_2196 : ∀ x ∈ C.S, schemeSheafComapDef_15 N (V W ⟨C.S, C.fld_2380⟩) x := fun x hx =>
      hV.scheme_sheaf_fld_5 W N I (V W ⟨C.S, C.fld_2380⟩) x (of_scheme_sheaf_lem_142 (hIN x hx)) (h_step_43093 x hx)
    rcases Nat.lt_or_ge μ 2 with h2 | h2
    · have h_step_31372 : μ = 1 := by omega
      exact ih C hp h_step_31372 aux_sym_4595 hcomp hxi hdisj h_step_2196 aux_sym_2202
    · have h_step_26621 : aux_sym_9990 N C.pt = 1 :=
        eq_of_scheme_sheaf_lem_24 hV hG C hp aux_sym_4595 hcomp h_step_2196 C.fld_839
      have hmem : C.pt ∈ aux_sym_2398 N μ := hZc aux_sym_2202
      rw [AuxNs6572.iff_of_sheaf_lem_16, h_step_26621] at hmem
      have hle : μ ≤ 1 := by exact_mod_cast hmem
      omega
  · intro W p I m Mem Z U hU h_step_35614 ih C hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
    have hz : C.pt ∈ Z.support := aux_sym_2202
    exact of_scheme_sheaf_lem_37 hV hG p I Z m Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
  · intro W p N μ Mem Z h_step_1794 C hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
    exact (Set.disjoint_left.mp hdisj C.fld_839) (h_step_1794 aux_sym_2202)
  · intro W p N μ Mem Z h_step_50010 C hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
    omega
  · intro W p N μ Mem Z U hU h_step_35614 ih C hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
    have hz : C.pt ∈ Z.support := aux_sym_2202
    exact of_scheme_sheaf_lem_37 hV hG p N Z μ Mem C (U C.pt hz) (hU C.pt hz)
      (ih C.pt hz) hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202
  · intro W p N μ Mem Z U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 h_step_22327 ih C hp hm aux_sym_4595 hcomp hxi
      hdisj h_step_43093 aux_sym_2202
    have hz : C.pt ∈ Z.support := aux_sym_2202
    exact of_scheme_sheaf_lem_157 hV hG p N Z μ Mem C (U C.pt hz) (H C.pt hz) (hU C.pt hz) (hH C.pt hz)
      (h_step_3066 C.pt hz) (h_step_11640 C.pt hz) (J C.pt hz) (h_step_55074 C.pt hz) (h_step_53375 C.pt hz)
      (h_step_12252 C.pt hz) (fun aux_sym_1383 aux_sym_5952 => ih C.pt hz aux_sym_1383 aux_sym_5952) hp hm aux_sym_4595 hcomp hxi hdisj h_step_43093 aux_sym_2202

end AuxNs6572.AuxNs2584
