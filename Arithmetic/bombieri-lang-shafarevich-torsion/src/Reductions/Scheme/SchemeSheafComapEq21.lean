import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComapEq4
import Reductions.Scheme.SchemeSheafComapDefs
import Reductions.Scheme.SchemeSheafComapEq19
import Reductions.Scheme.SchemeMod22
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeSheafComapIff2
import Reductions.Scheme.SchemeSheafComap13
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafComapLt
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs2897

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_25553 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_25553]
  {S : AuxNs3914 k Y aux_sym_9633} {S' : AuxNs3914 k' Y' h_step_25553}

private theorem eq_of_scheme_lem_94 {A B : Scheme.{u}} {f g : A ⟶ B} (e : f = g) (a : A) :
    f a = g a := by
  rw [e]

@[reassoc]
theorem aux_lem_2592 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.aux_sym_7692 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.aux_sym_5623.aux_decl_44 hσ =
      S'.aux_sym_771 j ≫ F.aux_sym_7692 j (le_of_lt hj) := by
  have hσ' : F.reindex j + 1 ≤ F.reindex (j + 1) := F.fld_1825 j hj
  have key : S.aux_sym_5623.aux_decl_44 hσ' ≫ S.aux_sym_771 (F.reindex j) = S.aux_sym_5623.aux_decl_44 hσ := by
    rw [show S.aux_sym_771 (F.reindex j) = S.aux_sym_5623.aux_decl_44 (Nat.le_succ (F.reindex j)) from
        S.aux_sym_5623.aux_eq_lem_9810 _, S.aux_sym_5623.aux_eq_lem_9867]
  have hw := (F.aux_sym_3721 j hj hσ').w
  rw [Category.assoc, key] at hw
  exact hw

@[reassoc]
theorem aux_lem_25121 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    F.auxDef_469 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.auxDef_5199 hσ =
      S'.auxDef_9120 j ≫ F.auxDef_469 j (le_of_lt hj) := by
  have : Mono (S.auxDef_6486 (F.reindex j)) := inferInstance
  rw [← cancel_mono (S.auxDef_6486 (F.reindex j))]
  have e1 : (F.auxDef_469 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.auxDef_5199 hσ) ≫
        S.auxDef_6486 (F.reindex j)
      = S'.auxDef_6486 (j + 1) ≫ (S'.aux_sym_771 j ≫ F.aux_sym_7692 j (le_of_lt hj)) := by
    rw [Category.assoc, S.aux_eq_lem_15968, ← Category.assoc, F.aux_eq_lem_6367,
      Category.assoc, F.aux_lem_2592 j hj hσ]
  have e2 : (S'.auxDef_9120 j ≫ F.auxDef_469 j (le_of_lt hj)) ≫ S.auxDef_6486 (F.reindex j)
      = S'.auxDef_6486 (j + 1) ≫ (S'.aux_sym_771 j ≫ F.aux_sym_7692 j (le_of_lt hj)) := by
    rw [Category.assoc, F.aux_eq_lem_6367, ← Category.assoc, S'.aux_eq_lem_12530, Category.assoc]
  rw [e1, e2]

@[reassoc]
theorem aux_lem_25903 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    (coprod.inr : S'.schemeDef_44 j ⟶ S'.schemeDef_216 j) ≫ F.auxDef_5447 j hj =
      F.auxDef_12775 j hj ≫
        (coprod.inr : S.schemeDef_44 (F.reindex j) ⟶ S.schemeDef_216 (F.reindex j)) := by
  simp [AuxNs2897.auxDef_5447]

private theorem aux_lem_14666 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.aux_sym_272)
    (hσ : F.reindex j ≤ F.reindex (j + 1)) :
    S'.aux_sym_275 j ≫ F.auxDef_5447 j (le_of_lt hj) =
      F.auxDef_5447 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.auxDef_592 hσ := by
  apply coprod.hom_ext
  · have e1 : (coprod.inl : S'.schemeDef_270 (j + 1) ⟶ S'.schemeDef_216 (j + 1)) ≫
          (S'.aux_sym_275 j ≫ F.auxDef_5447 j (le_of_lt hj))
        = S'.auxDef_9120 j ≫ F.auxDef_469 j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, S'.aux_lem_24138, Category.assoc, F.aux_lem_19668]
    have e2 : (coprod.inl : S'.schemeDef_270 (j + 1) ⟶ S'.schemeDef_216 (j + 1)) ≫
          (F.auxDef_5447 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.auxDef_592 hσ)
        = S'.auxDef_9120 j ≫ F.auxDef_469 j (le_of_lt hj) ≫ coprod.inl := by
      rw [← Category.assoc, F.aux_lem_19668, Category.assoc, S.aux_lem_6375,
        ← Category.assoc, F.aux_lem_25121 j hj hσ, Category.assoc]
    rw [e1, e2]
  · apply S'.eq_of_scheme_lem_181 (j + 1)
    intro s hs
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
    · have h1 := F.aux_lem_12756 (j + 1) (Nat.succ_le_of_lt hj) s hs
      have h4 := F.aux_lem_12756 j (le_of_lt hj) s hlt
      have h2 := S.aux_eq_lem_5315 (F.aux_lt_lem_670 hlt (le_of_lt hj)) hσ
      have h3 := S.aux_lem_15928 hσ
      have aux_sym_10106 := S'.of_scheme_lem_484 j (F.auxDef_5447 j (le_of_lt hj))
      rw [reassoc_of% h1, ← h2]
      rw [S'.aux_eq_lem_13962 s j hlt]
      simp only [Category.assoc]
      rw [aux_sym_10106, h4, h3]
    · subst heq
      have h1 := F.aux_lem_12756 (s + 1) (Nat.succ_le_of_lt hj) s hs
      rw [reassoc_of% h1, S.aux_lem_29080 hσ (le_refl (F.reindex s))
          (F.fld_1825 s hj), S.aux_eq_lem_13291]
      rw [S'.aux_eq_lem_13977 s]
      simp only [Category.id_comp]
      rw [S'.of_scheme_lem_24 s (F.auxDef_5447 s (le_of_lt hj)),
        F.aux_lem_19668, F.of_scheme_lem_449 s hj coprod.inl]

private theorem comap_eq_lem_50 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y'] (i : ℕ) (hi : i < S'.aux_sym_272) :
    S'.aux_sym_4984 i = (S.aux_sym_4984 (F.reindex i)).comap (F.auxDef_5447 i hi.le) := by
  apply AuxNs6572.eq_of_scheme_sheaf_lem_164
  · have l1 : (S'.aux_sym_4984 i).comap
        (coprod.inl : S'.schemeDef_270 i ⟶ S'.schemeDef_216 i) = S'.schemeSheafComapDef_16 i := by
      rw [S'.scheme_lem_67, AuxNs6572.comap_eq_of_scheme_lem_30,
        Scheme.IdealSheafData.ker_subschemeι]
    have aux_sym_1247 : (S.aux_sym_4984 (F.reindex i)).comap
        (coprod.inl : S.schemeDef_270 (F.reindex i) ⟶ S.schemeDef_216 (F.reindex i))
        = S.schemeSheafComapDef_16 (F.reindex i) := by
      rw [S.scheme_lem_67, AuxNs6572.comap_eq_of_scheme_lem_30,
        Scheme.IdealSheafData.ker_subschemeι]
    rw [l1, ← Scheme.IdealSheafData.comap_comp, F.aux_lem_19668,
      Scheme.IdealSheafData.comap_comp, aux_sym_1247, ← F.comap_lem_23 i hi]
  · have r1 : (S'.aux_sym_4984 i).comap
        (coprod.inr : S'.schemeDef_44 i ⟶ S'.schemeDef_216 i) = ⊤ := by
      rw [S'.scheme_lem_67]
      exact AuxNs6572.comap_eq_of_scheme_lem_11 _
    rw [r1, ← Scheme.IdealSheafData.comap_comp, F.aux_lem_25903,
      Scheme.IdealSheafData.comap_comp, S.scheme_lem_67,
      AuxNs6572.comap_eq_of_scheme_lem_11]
    simp

private theorem comap_eq_lem_23 (F : AuxNs2897 S S') (h : S.auxDef_5065) (i : ℕ)
    (hi : i < S.aux_sym_272) (h_step_33004 : ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ i) :
    ((S.auxDef_5174 h).center i).comap (pullback.snd F.aux_sym_1424 ((S.auxDef_5174 h).aux_sym_535 i)) = ⊤ := by
  rw [AuxNs6572.AuxNs3914.aux_eq_lem_5236]
  apply AuxNs6572.comap_eq_of_scheme_sheaf_lem_177
  intro x hx
  rw [S.scheme_lem_67] at hx
  have hmem : (pullback.snd F.aux_sym_1424 ((S.auxDef_5174 h).aux_sym_535 i)) x ∈
      closure (Set.range
        (⇑((S.schemeSheafComapDef_16 i).subschemeι ≫
          (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)))) := by
    rw [← Scheme.Hom.support_ker]
    exact hx
  have hrange : Set.range
        (⇑((S.schemeSheafComapDef_16 i).subschemeι ≫ (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)))
      ⊆ (⇑(coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) ''
        (↑(S.schemeSheafComapDef_16 i).support : Set (S.schemeDef_270 i)) := by
    rintro y ⟨t, rfl⟩
    refine ⟨(S.schemeSheafComapDef_16 i).subschemeι t, ?_, (Scheme.Hom.comp_apply _ _ t).symm⟩
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact Set.mem_range_self t
  have hce : Topology.IsClosedEmbedding
      (⇑(coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
      (coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)
  have h_step_9330 : IsClosed (↑(S.schemeSheafComapDef_16 i).support : Set (S.schemeDef_270 i)) :=
    (S.schemeSheafComapDef_16 i).support.2
  have hclosed : IsClosed ((⇑(coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i)) ''
      (↑(S.schemeSheafComapDef_16 i).support : Set (S.schemeDef_270 i))) :=
    hce.isClosedMap _ h_step_9330
  obtain ⟨a, ha, hax⟩ := (closure_minimal hrange hclosed) hmem
  have aux_sym_2090 : (S.auxDef_6486 i) a ∈ (↑(S.sheafDef_18 i).support : Set (S.aux_sym_217 i)) :=
    S.aux_subset_lem_92 i ha
  set b := (pullback.fst F.aux_sym_1424 ((S.auxDef_5174 h).aux_sym_535 i)) x with hb
  have h_step_28198 := eq_of_scheme_lem_94 (pullback.condition (f := F.aux_sym_1424)
    (g := (S.auxDef_5174 h).aux_sym_535 i)) x
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_step_28198
  have h_step_33749 : ((S.auxDef_5174 h).aux_sym_535 i) ((coprod.inl : S.schemeDef_270 i ⟶ S.schemeDef_216 i) a)
      = (S.auxDef_8812 i) a :=
    eq_of_scheme_lem_94 (AuxNs6572.aux_lem_7437 S h i) a
  have h_step_13798 := eq_of_scheme_lem_94 F.fld_2784.w b
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h_step_13798
  have hae := eq_of_scheme_lem_94 (S.aux_eq_lem_5417 i) a
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hae
  have h_step_6623 : F.fld_2001 (S'.emb b) = (S.aux_sym_5623.aux_sym_535 i) ((S.auxDef_6486 i) a) := by
    rw [← h_step_13798, ← hae, ← h_step_33749, hax, ← h_step_28198]
  obtain ⟨z, aux_sym_10234, hz2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (S'.emb b) ((S.auxDef_6486 i) a) h_step_6623
  have hcs := F.fld_1165 i hi (fun j hj => h_step_33004 j hj)
    (pullback F.fld_2001 (S.aux_sym_5623.aux_sym_535 i))
    (pullback.snd F.fld_2001 (S.aux_sym_5623.aux_sym_535 i))
    (pullback.fst F.fld_2001 (S.aux_sym_5623.aux_sym_535 i))
    ((IsPullback.of_hasPullback F.fld_2001 (S.aux_sym_5623.aux_sym_535 i)).flip)
  have h_step_18726 : (pullback.snd F.fld_2001 (S.aux_sym_5623.aux_sym_535 i)) z ∈
      (S.sheafDef_18 i).support := by
    rw [hz2]; exact aux_sym_2090
  have hz : z ∈ ((S.sheafDef_18 i).comap
      (pullback.snd F.fld_2001 (S.aux_sym_5623.aux_sym_535 i))).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact h_step_18726
  rw [hcs] at hz
  simp at hz
  exact hz

private def auxDef_9599 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.auxDef_5065) (h' : S'.auxDef_5065)
    (i : ℕ) (hi : i ≤ (S'.auxDef_5174 h').length) :
    (S'.auxDef_5174 h').auxDef_136 i ≅ pullback F.aux_sym_1424 ((S.auxDef_5174 h).aux_sym_535 (F.reindex i)) :=
  ((F.aux_lem_14140 h h' i
    (by rwa [AuxNs6572.AuxNs3914.aux_eq_lem_11673] at hi)).flip).isoPullback

private theorem aux_eq_lem_7866 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.auxDef_5065) (h' : S'.auxDef_5065)
    (i : ℕ) (hi : i ≤ (S'.auxDef_5174 h').length) :
    (F.auxDef_9599 h h' i hi).hom ≫ pullback.fst F.aux_sym_1424 ((S.auxDef_5174 h).aux_sym_535 (F.reindex i))
      = (S'.auxDef_5174 h').aux_sym_535 i :=
  IsPullback.isoPullback_hom_fst _

private theorem aux_eq_lem_9569 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (h : S.auxDef_5065) (h' : S'.auxDef_5065)
    (i : ℕ) (hi : i ≤ (S'.auxDef_5174 h').length) :
    (F.auxDef_9599 h h' i hi).hom ≫ pullback.snd F.aux_sym_1424 ((S.auxDef_5174 h).aux_sym_535 (F.reindex i))
      = F.auxDef_5447 i (by rwa [AuxNs6572.AuxNs3914.aux_eq_lem_11673] at hi) :=
  IsPullback.isoPullback_hom_snd _

theorem aux_lem_13306 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.auxDef_5065) (h' : S'.auxDef_5065) :
    AuxNs1155 F.aux_sym_1424 (S'.auxDef_5174 h') (S.auxDef_5174 h) := by
  refine ⟨F.reindex, fun i hi => F.auxDef_9599 h h' i hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [AuxNs6572.AuxNs3914.aux_eq_lem_11673] at hi ⊢
    exact F.fld_101 i hi
  · intro i j hj hij
    rw [AuxNs6572.AuxNs3914.aux_eq_lem_11673] at hj
    exact F.aux_lt_lem_304 hij hj
  · rw [AuxNs6572.AuxNs3914.aux_eq_lem_11673, AuxNs6572.AuxNs3914.aux_eq_lem_11673]
    exact F.fld_248
  · intro i hi hns
    have hi' : i < S.aux_sym_272 := by rwa [AuxNs6572.AuxNs3914.aux_eq_lem_11673] at hi
    have h_step_33004 : ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ i := by
      intro j hj he
      exact hns ⟨j, by rwa [AuxNs6572.AuxNs3914.aux_eq_lem_11673], he⟩
    rintro ⟨x, hx⟩
    rw [F.comap_eq_lem_23 h i hi' h_step_33004] at hx
    simp at hx
    exact hx
  · intro i hi
    exact F.aux_eq_lem_7866 h h' i hi
  · intro i hi hr
    have hi' : i < S'.aux_sym_272 := by rwa [AuxNs6572.AuxNs3914.aux_eq_lem_11673] at hi
    apply pullback.hom_ext
    · rw [Category.assoc, F.aux_eq_lem_7866, Category.assoc,
        AuxStruct71.eq_of_scheme_lem_138, F.aux_eq_lem_7866,
        AuxStruct71.aux_eq_lem_9810, AuxStruct71.aux_eq_lem_4611]
    · rw [Category.assoc, F.aux_eq_lem_9569, Category.assoc,
        AuxStruct71.of_scheme_lem_439, ← Category.assoc, F.aux_eq_lem_9569,
        AuxNs6572.aux_eq_lem_9219, AuxNs6572.aux_eq_lem_10910]
      exact F.aux_lem_14666 i hi' hr
  · intro i hi
    have hi' : i < S'.aux_sym_272 := by rwa [AuxNs6572.AuxNs3914.aux_eq_lem_11673] at hi
    rw [F.aux_eq_lem_9569, AuxNs6572.AuxNs3914.aux_eq_lem_5236, AuxNs6572.AuxNs3914.aux_eq_lem_5236]
    exact F.comap_eq_lem_50 i hi'

theorem aux_lem_6122 (F : AuxNs2897 S S')
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced Y']
    (h : S.auxDef_5065) (h' : S'.auxDef_5065) :
    AuxNs3978 F.aux_sym_1424 (S'.auxDef_2053 h') (S.auxDef_2053 h) :=
  (F.aux_lem_13306 h h').of_scheme_lem_252

end AuxNs2897

end AuxNs6572

end
