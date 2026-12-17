import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdealMem2
import Reductions.Scheme.SchemeFinsetCard
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList54
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafComap5
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeMod13
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset8
import Reductions.Scheme.SchemeSheafFinsetEq5
import Reductions.Scheme.SchemeSheafSubmodule2
import Reductions.Scheme.SchemeSheafIdeal6
import Reductions.Scheme.SchemeSheafIdeal20
import Reductions.Scheme.SchemeSheafIdeal18
import Reductions.Scheme.SchemeComapEq2
import Reductions.Scheme.SchemeMod18
import Reductions.Scheme.SchemeSheafComapDefs2
import Reductions.General.AuxDefs
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafComapEq8
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHom8
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

def schemeDef_269 : Prop :=
  ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.aux_sym_535 = q → (T.aux_sym_1880 Y q h).AuxNs91

theorem aux_lem_3367 : schemeDef_269.{u} := by
  intro T hV Y q h hs hqc hq
  have := hs
  have := hqc
  exact AuxNs6492.of_scheme_lem_521 T hV Y q h hq

private theorem eq_of_scheme_sheaf_lem_230 (aux_sym_4879 : AuxNs4980.{u}) (k : Type u) [Field k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (N : ℕ) (h : schemeDef_59 X ≤ N) :
    (aux_sym_4879.auxDef_616 N).fld_2703 (schemeSheafListDef_48 k X p I E) = aux_sym_4879.schemeSheafListDef_4 k X p I E :=
  aux_sym_4879.aux_eq_lem_3659 (schemeSheafListDef_48 k X p I E) h

private theorem of_scheme_lem_515 {X : Scheme.{u}} (s : AuxStruct71 X) :
    (AuxStruct155.auxDef_8343 s).auxDef_203.AuxNs202 s := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i hi
    simp only [AuxStruct155.aux_eq_lem_15066, AuxStruct155.aux_eq_lem_8336, Iso.refl_hom]
    exact (Category.id_comp (s.aux_sym_1013 i)).trans (Category.comp_id (s.aux_sym_1013 i)).symm
  · intro i hi
    exact Scheme.IdealSheafData.comap_id _

private theorem of_scheme_lem_303 {S X : Scheme.{u}} {f g : S ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : f = g) {aux_sym_2288 : AuxStruct71 S} {AuxStruct50 : AuxStruct71 X}
    (hp : AuxNs6746 f aux_sym_2288 AuxStruct50) : AuxNs6746 g aux_sym_2288 AuxStruct50 := by
  subst h
  exact hp

private theorem of_scheme_lem_118 {X : Scheme.{u}} (s : AuxStruct71 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsLocallyNoetherian (s.auxDef_136 i) := by
  have := of_scheme_lem_512 s i hi
  infer_instance

private theorem scheme_lem_58 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.IsNoetherian X'] {c : ℕ}
    (hc : 1 ≤ c) (h_step_49337 : schemeFinsetCardDef p τ c) :
    AuxNs2963 (Scheme.Hom.ker τ) := by
  refine of_scheme_sheaf_lem_216 p (Scheme.Hom.ker τ)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  have hsupp := Scheme.Hom.support_ker τ
  have hy' : y ∈ closure (Set.range (⇑τ)) := by
    rw [← hsupp]
    exact hy
  have aux_sym_446 : IsClosed (Set.range (⇑τ)) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ).isClosed_range
  rw [aux_sym_446.closure_eq] at hy'
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := h_step_49337 x
  exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩

namespace AuxNs3876

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem aux_lem_16865 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.fld_1085.aux_sym_134 :=
  of_scheme_lem_429 (C.proj ≫ p)

instance h_step_46624 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.fld_1085.aux_sym_134 :=
  aux_lem_16865 C

theorem aux_lem_30501 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.fld_1085.sheafIInfDef.subscheme := by
  have := aux_lem_16865 C
  exact of_scheme_lem_429 C.fld_1085.sheafIInfDef.subschemeι

instance h_step_35737 [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : AuxNs3876 p τ I c) :
    AlgebraicGeometry.IsNoetherian C.fld_1085.sheafIInfDef.subscheme :=
  aux_lem_30501 C

end AuxNs3876

private def schemeSheafDef_55 (aux_sym_4879 : AuxNs4980.{u}) (c : ℕ) : Prop :=
  ∀ (k : Type u) [Field k], CharZero k → ∀ (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k)) (j : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion j],
    AlgebraicGeometry.Smooth p → AlgebraicGeometry.LocallyOfFiniteType p →
    AlgebraicGeometry.QuasiCompact p → AlgebraicGeometry.Smooth p' →
    AlgebraicGeometry.LocallyOfFiniteType p' → AlgebraicGeometry.QuasiCompact p' →
    j ≫ p' = p → 1 ≤ c → schemeFinsetCardDef p' j c →
    ∀ I : X.IdealSheafData, AuxNs2963 I → AuxNs2963 (schemeSheafDef_75 j I) →
      AuxNs6746 j (aux_sym_4879.schemeSheafListDef_4 k X p I []).toAuxStruct71
        (aux_sym_4879.schemeSheafListDef_4 k X' p' (schemeSheafDef_75 j I) []).toAuxStruct71

private theorem aux_lem_27693 (aux_sym_4879 : AuxNs4980.{u}) (hB : aux_sym_4879.AuxStruct63)
    (h_step_40064 : schemeDef_269.{u}) : ∀ c : ℕ, schemeSheafDef_55 aux_sym_4879 c := by
  intro c
  induction c with
  | zero =>
      intro k _ _ X X' p p' j _ _ _ _ _ _ _ _ hc
      exact absurd hc (by omega)
  | succ c' ih =>
      intro k _ hcz X X' p p' j hji aux_sym_4595 hft hqc h_step_27032 h_step_37316 h_step_16976 h_step_3961 hc h_step_49337 I hI h_step_22498
      have := hcz
      have := aux_sym_4595
      have := hft
      have := hqc
      have := h_step_27032
      have := h_step_37316
      have := h_step_16976
      have hNX : AlgebraicGeometry.IsNoetherian X := of_scheme_lem_429 p
      have h_step_21025 : AlgebraicGeometry.IsNoetherian X' := of_scheme_lem_429 p'
      have h_step_55785 : (schemeSheafListDef_48 k X p I []).AuxNs91 :=
        of_scheme_sheaf_lem_151 k X p I hI [] (sheaf_list_of_scheme_lem p)
      have h_step_38655 : (schemeSheafListDef_48 k X' p' (schemeSheafDef_75 j I) []).AuxNs91 :=
        of_scheme_sheaf_lem_151 k X' p' (schemeSheafDef_75 j I) h_step_22498 [] (sheaf_list_of_scheme_lem p')
      rcases isEmpty_or_nonempty ↥X with hXe | h_step_46345
      · have := hXe
        have h_step_19759 : IsEmpty ↥I.subscheme := Function.isEmpty (fun y => I.subschemeι y)
        have h_step_5657 : schemeSheafDef_75 j I = ⊤ := by
          rw [Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10, eq_of_scheme_sheaf_lem_244 j I,
            Scheme.Hom.support_ker (I.subschemeι ≫ j), Set.range_eq_empty, closure_empty]
        have h_step_29430 : aux_sym_2398 I 1 = (∅ : Set ↥X) := Set.eq_empty_of_isEmpty _
        have h_step_17750 : aux_sym_2398 (schemeSheafDef_75 j I) 1 = (∅ : Set ↥X') := by
          rw [h_step_5657]
          exact sheaf_eq_lem_8 1 le_rfl
        have hspec := aux_sym_4879.aux_le_lem_2816 hB (schemeDef_59 X + schemeDef_59 X')
        have h1 := hspec.fld_2097 (schemeSheafListDef_48 k X p I []) h_step_55785
          (show schemeDef_59 X ≤ schemeDef_59 X + schemeDef_59 X' by omega) h_step_29430
        have h2 := hspec.fld_2097
          (schemeSheafListDef_48 k X' p' (schemeSheafDef_75 j I) []) h_step_38655
          (show schemeDef_59 X' ≤ schemeDef_59 X + schemeDef_59 X' by omega) h_step_17750
        rw [eq_of_scheme_sheaf_lem_230 aux_sym_4879 k X p I [] (schemeDef_59 X + schemeDef_59 X')
          (show schemeDef_59 X ≤ schemeDef_59 X + schemeDef_59 X' by omega)] at h1
        rw [eq_of_scheme_sheaf_lem_230 aux_sym_4879 k X' p' (schemeSheafDef_75 j I) [] (schemeDef_59 X + schemeDef_59 X')
          (show schemeDef_59 X' ≤ schemeDef_59 X + schemeDef_59 X' by omega)] at h2
        exact AuxNs6746.of_scheme_lem_160 j _ _ h1 h2
      · have hch : schemeDef_8 p' := by
          intro y
          obtain ⟨U, mm, hyU, h_step_40528, aux_sym_8036⟩ := aux_lem_10964 p' y
          exact ⟨U, hyU, mm, aux_sym_8036⟩
        obtain ⟨C⟩ := nonempty_of_scheme_sheaf_lem_9 p' j I (c' + 1) hc h_step_49337 hch
        have h_step_27826 : AlgebraicGeometry.IsNoetherian C.fld_1085.aux_sym_134 :=
          AuxNs3876.aux_lem_16865 C
        have h_step_3066 : AlgebraicGeometry.IsNoetherian C.fld_1085.sheafIInfDef.subscheme :=
          AuxNs3876.aux_lem_30501 C
        have h_step_19411 : TopologicalSpace.NoetherianSpace ↥C.fld_1085.aux_sym_134 := inferInstance
        have h_step_2486 : TopologicalSpace.NoetherianSpace ↥C.schemeDef_227 := inferInstance
        have h_step_24745 : AlgebraicGeometry.Smooth C.schemeDef_244 := C.aux_lem_18484
        have h_step_51568 : AlgebraicGeometry.Smooth C.proj := by
          rw [C.aux_eq_lem_51]
          exact C.fld_1085.aux_lem_30030
        have h_step_6069 : AlgebraicGeometry.Surjective C.proj := C.aux_surjective_lem_2
        have h_step_37407 : AlgebraicGeometry.Smooth C.auxDef_10964 := C.aux_lem_786
        have h_step_7107 : AlgebraicGeometry.Surjective C.auxDef_10964 := C.aux_surjective_lem_29
        have h_step_34210 : AlgebraicGeometry.QuasiCompact C.schemeDef_244 := inferInstance
        have h_step_20991 : AlgebraicGeometry.QuasiCompact (C.proj ≫ p') := C.aux_lem_33489
        have h_step_19932 : AlgebraicGeometry.IsClosedImmersion C.fld_1085.sheafIInfDef.subschemeι :=
          inferInstance
        have h_step_30443 : C.auxDef_10964 ≫ j = C.auxDef_634 ≫ C.proj := C.aux_lem_15039.w
        have h_step_34658 : C.auxDef_10964 ≫ p = C.auxDef_634 ≫ (C.proj ≫ p') := by
          rw [← h_step_3961, ← Category.assoc, h_step_30443, Category.assoc]
        have h_step_49533 : AlgebraicGeometry.QuasiCompact (C.auxDef_10964 ≫ p) := by
          rw [h_step_34658]
          infer_instance
        obtain ⟨x0⟩ := h_step_46345
        have h_step_46456 : Nonempty ↥C.schemeDef_67 := by
          obtain ⟨y, -⟩ := AlgebraicGeometry.Surjective.surj (f := C.auxDef_10964) x0
          exact ⟨y⟩
        have h_step_45541 : Nonempty ↥C.schemeDef_227 := by
          obtain ⟨y⟩ := h_step_46456
          exact ⟨C.auxDef_11190.base y⟩
        have h_step_29359 : schemeDef_59 C.schemeDef_227 < schemeDef_59 C.fld_1085.aux_sym_134 :=
          C.aux_lt_lem_355
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = schemeDef_59 X + schemeDef_59 X'
            + schemeDef_59 C.fld_1085.aux_sym_134 + schemeDef_59 C.schemeDef_67
            + schemeDef_59 C.schemeDef_227 := ⟨_, rfl⟩
        have h_step_25005 : AlgebraicGeometry.Smooth (j ≫ p') := by
          rw [h_step_3961]
          infer_instance
        have h_step_34502 : AuxNs2963 (Scheme.Hom.ker j) :=
          scheme_lem_58 p' j hc h_step_49337
        have horder : ∀ x : ↥X', aux_sym_9990 (schemeSheafDef_75 j I) x ≤ 1 := by
          intro x
          exact le_of_scheme_sheaf_lem_41 p' j h_step_34502 I x
        have h_step_53458 : C.auxDef_11190 ≫ C.schemeDef_244 = C.auxDef_10964 ≫ p := by
          show C.auxDef_11190 ≫ (C.fld_1085.sheafIInfDef.subschemeι ≫ C.proj ≫ p')
            = C.auxDef_10964 ≫ p
          rw [C.eq_of_scheme_lem_376 (C.proj ≫ p'), ← Category.assoc, ← h_step_30443,
            Category.assoc, h_step_3961]
        have h_step_11914 : (schemeSheafDef_75 j I).comap C.proj
            = schemeSheafDef_75 C.fld_1085.sheafIInfDef.subschemeι C.sheafComapDef_8 := by
          rw [← C.comap_eq_lem_3]
          exact C.aux_eq_lem_11860
        have h_step_14153 : C.sheafComapDef_8 = schemeSheafDef_75 C.auxDef_11190 (I.comap C.auxDef_10964) :=
          C.comap_eq_lem_40
        have h_step_144 : (schemeSheafListDef_48 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
            ((schemeSheafDef_75 j I).comap C.proj) []).AuxNs91 :=
          @h_step_40064 (schemeSheafListDef_48 k X' p' (schemeSheafDef_75 j I) []) h_step_38655 C.fld_1085.aux_sym_134
            (C.proj ≫ p') C.proj h_step_51568 h_step_20991 rfl
        have h_step_36671 : (schemeSheafListDef_48 k C.schemeDef_67 (C.auxDef_10964 ≫ p)
            (I.comap C.auxDef_10964) []).AuxNs91 :=
          @h_step_40064 (schemeSheafListDef_48 k X p I []) h_step_55785 C.schemeDef_67 (C.auxDef_10964 ≫ p)
            C.auxDef_10964 h_step_37407 h_step_49533 rfl
        have h_step_55634 : AuxNs2963 (I.comap C.auxDef_10964) := h_step_36671.fld_1223
        have h_step_678 : AuxNs2963 C.sheafComapDef_8 := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.auxDef_11190 := C.aux_lem_15487 (by omega)
            have hinv : schemeSheafDef_75 C.auxDef_11190 (I.comap C.auxDef_10964)
                = (I.comap C.auxDef_10964).comap (CategoryTheory.inv C.auxDef_11190) :=
              comap_eq_of_scheme_sheaf_lem_161 C.auxDef_11190 (I.comap C.auxDef_10964)
            have h2 : AuxNs2963
                ((I.comap C.auxDef_10964).comap (asIso C.auxDef_11190).symm.hom) :=
              comap_of_scheme_sheaf_lem_44 (asIso C.auxDef_11190).symm
                (I.comap C.auxDef_10964) h_step_55634
            rw [h_step_14153, hinv]
            exact h2
          · have h_step_37600 : schemeFinsetCardDef C.schemeDef_244 C.auxDef_11190 c' :=
              C.aux_lem_25631
            refine C.of_scheme_finset_lem_2 ?_
            intro x
            obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := h_step_37600 x
            exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩
        have h_step_738 : (schemeSheafListDef_48 k C.schemeDef_227 C.schemeDef_244 C.sheafComapDef_8 []).AuxNs91 :=
          of_scheme_sheaf_lem_151 k C.schemeDef_227 C.schemeDef_244 C.sheafComapDef_8 h_step_678 []
            (sheaf_list_of_scheme_lem C.schemeDef_244)
        have hspec := aux_sym_4879.aux_le_lem_2816 hB (m + 1)
        have h_step_47084 := aux_sym_4879.aux_le_lem_1731 hB (m + 1)
        have hA : AuxNs6746 C.auxDef_11190
            (aux_sym_4879.schemeSheafListDef_4 k C.schemeDef_67 (C.auxDef_10964 ≫ p) (I.comap C.auxDef_10964) []).toAuxStruct71
            (aux_sym_4879.schemeSheafListDef_4 k C.schemeDef_227 C.schemeDef_244 C.sheafComapDef_8 []).toAuxStruct71 := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.auxDef_11190 := C.aux_lem_15487 (by omega)
            have h_step_6478 : AlgebraicGeometry.Smooth C.auxDef_11190 := inferInstance
            have h_step_24799 : AlgebraicGeometry.Surjective C.auxDef_11190 := inferInstance
            have hcomap : C.sheafComapDef_8.comap C.auxDef_11190 = I.comap C.auxDef_10964 := by
              rw [h_step_14153]
              exact comap_eq_of_scheme_sheaf_lem_82 C.auxDef_11190 (I.comap C.auxDef_10964)
            have h_step_42170 : (schemeSheafListDef_48 k C.schemeDef_67 (C.auxDef_10964 ≫ p)
                (C.sheafComapDef_8.comap C.auxDef_11190) []).AuxNs91 := by
              rw [hcomap]
              exact h_step_36671
            have aux_sym_2720 : AuxNs1146 C.auxDef_11190
                ((aux_sym_4879.auxDef_616 (m + 1)).fld_2703 (schemeSheafListDef_48 k C.schemeDef_67
                  (C.auxDef_10964 ≫ p) (C.sheafComapDef_8.comap C.auxDef_11190) [])).toAuxStruct71
                ((aux_sym_4879.auxDef_616 (m + 1)).fld_2703 (schemeSheafListDef_48 k C.schemeDef_227
                  C.schemeDef_244 C.sheafComapDef_8 [])).toAuxStruct71 :=
              @AuxStruct255.of_scheme_lem_18 _ _ _ hspec
                (schemeSheafListDef_48 k C.schemeDef_227 C.schemeDef_244 C.sheafComapDef_8 []) h_step_738
                (show schemeDef_59 C.schemeDef_227 ≤ m + 1 by omega)
                C.schemeDef_67 (C.auxDef_10964 ≫ p) C.auxDef_11190 h_step_6478 h_step_24799 h_step_53458 h_step_42170
                (show schemeDef_59 C.schemeDef_67 ≤ m + 1 by omega)
            rw [hcomap] at aux_sym_2720
            rw [eq_of_scheme_sheaf_lem_230 aux_sym_4879 k C.schemeDef_67 (C.auxDef_10964 ≫ p)
                (I.comap C.auxDef_10964) [] (m + 1) (by omega),
              eq_of_scheme_sheaf_lem_230 aux_sym_4879 k C.schemeDef_227 C.schemeDef_244 C.sheafComapDef_8 []
                (m + 1) (by omega)] at aux_sym_2720
            exact AuxNs6746.of_scheme_lem_503 C.auxDef_11190 aux_sym_2720
          · have h_step_37600 : schemeFinsetCardDef C.schemeDef_244 C.auxDef_11190 c' :=
              C.aux_lem_25631
            rw [h_step_14153]
            exact ih k hcz C.schemeDef_67 C.schemeDef_227 (C.auxDef_10964 ≫ p) C.schemeDef_244
              C.auxDef_11190 inferInstance inferInstance h_step_49533 h_step_24745 inferInstance h_step_34210
              h_step_53458 hc1 h_step_37600 (I.comap C.auxDef_10964) h_step_55634
              (by rw [← h_step_14153]; exact h_step_678)
        have h_step_8276 : (schemeSheafListDef_48 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
            ((schemeSheafDef_75 j I).comap C.proj) []).auxDef_7325 := by
          rw [AuxNs6492.aux_iff_lem_225]
          intro x
          have h1 : aux_sym_9990 ((schemeSheafDef_75 j I).comap C.proj) x ≤ 1 := by
            rw [aux_sym_7727 k p' C.proj (schemeSheafDef_75 j I) x]
            exact horder (C.proj.base x)
          refine le_trans h1 (le_of_eq ?_)
          exact Nat.cast_one.symm
        have aux_sym_2075 : schemeSheafDef_14 (C.proj ≫ p')
            (Scheme.Hom.ker C.fld_1085.sheafIInfDef.subschemeι) := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact C.aux_lem_33384
        have h_step_14253 : AuxNs6746 C.fld_1085.sheafIInfDef.subschemeι
            ((aux_sym_4879.auxDef_10425 (m + 1)).fld_2703 (schemeSheafListDef_48 k C.schemeDef_227 C.schemeDef_244
              C.sheafComapDef_8 [])).toAuxStruct71
            ((aux_sym_4879.auxDef_616 (m + 1)).fld_636 (schemeSheafListDef_48 k C.fld_1085.aux_sym_134
              (C.proj ≫ p') ((schemeSheafDef_75 j I).comap C.proj) [])).toAuxStruct71 :=
          @AuxNs3079.pushforward _ _ _ h_step_47084
            (schemeSheafListDef_48 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
              ((schemeSheafDef_75 j I).comap C.proj) []) h_step_144
            (show schemeDef_59 C.fld_1085.aux_sym_134 ≤ m + 1 by omega) h_step_8276 rfl rfl
            C.schemeDef_227 C.schemeDef_244 C.fld_1085.sheafIInfDef.subschemeι h_step_19932 rfl aux_sym_2075
            C.sheafComapDef_8 h_step_738 h_step_29359 h_step_11914
        rw [aux_sym_4879.aux_eq_lem_3903 m, eq_of_scheme_sheaf_lem_230 aux_sym_4879 k C.schemeDef_227 C.schemeDef_244
          C.sheafComapDef_8 [] m (by omega)] at h_step_14253
        have h_step_7262 : ((aux_sym_4879.auxDef_616 (m + 1)).fld_2703 (schemeSheafListDef_48 k
            C.fld_1085.aux_sym_134 (C.proj ≫ p') ((schemeSheafDef_75 j I).comap C.proj) [])).AuxNs202
            ((aux_sym_4879.auxDef_616 (m + 1)).fld_636 (schemeSheafListDef_48 k C.fld_1085.aux_sym_134
              (C.proj ≫ p') ((schemeSheafDef_75 j I).comap C.proj) [])).toAuxStruct71 :=
          hspec.fld_40 (schemeSheafListDef_48 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
            ((schemeSheafDef_75 j I).comap C.proj) []) h_step_144
            (show schemeDef_59 C.fld_1085.aux_sym_134 ≤ m + 1 by omega) rfl h_step_8276
        rw [eq_of_scheme_sheaf_lem_230 aux_sym_4879 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
          ((schemeSheafDef_75 j I).comap C.proj) [] (m + 1) (by omega)] at h_step_7262
        have h_step_12374 := AuxNs6746.aux_lem_132 C.fld_1085.sheafIInfDef.subschemeι
          h_step_14253 (AuxStruct71.AuxNs202.symm h_step_7262)
        have h_step_24259 : ∀ i : ℕ, i ≤ (aux_sym_4879.schemeSheafListDef_4 k C.schemeDef_227 C.schemeDef_244
            C.sheafComapDef_8 []).toAuxStruct71.length →
            AlgebraicGeometry.IsNoetherian ((aux_sym_4879.schemeSheafListDef_4 k C.schemeDef_227 C.schemeDef_244
              C.sheafComapDef_8 []).toAuxStruct71.auxDef_136 i) :=
          fun i hi => of_scheme_lem_512 _ i hi
        have h_step_2422 : ∀ i : ℕ, i ≤ (aux_sym_4879.schemeSheafListDef_4 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
            ((schemeSheafDef_75 j I).comap C.proj) []).toAuxStruct71.length →
            AlgebraicGeometry.IsNoetherian ((aux_sym_4879.schemeSheafListDef_4 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
              ((schemeSheafDef_75 j I).comap C.proj) []).toAuxStruct71.auxDef_136 i) :=
          fun i hi => of_scheme_lem_512 _ i hi
        have hcomp := AuxNs6746.comp C.auxDef_11190 C.fld_1085.sheafIInfDef.subschemeι
          h_step_24259 h_step_2422 hA h_step_12374
        have h_step_18538 : AuxNs6746 C.auxDef_634
            (aux_sym_4879.schemeSheafListDef_4 k C.schemeDef_67 (C.auxDef_10964 ≫ p) (I.comap C.auxDef_10964) []).toAuxStruct71
            (aux_sym_4879.schemeSheafListDef_4 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
              ((schemeSheafDef_75 j I).comap C.proj) []).toAuxStruct71 :=
          of_scheme_lem_303 C.aux_eq_lem_11400 hcomp
        have hres : AuxNs5746.{u} := aux_lem_32118
        have h_step_47782 : schemeSheafDef_80.{u} := aux_lem_22218
        have h_step_13497 := AuxNs4161.aux_lem_9670 h_step_47782 h_step_55785
          (aux_sym_4879.schemeSheafListDef_4 k X p I [])
        have h_step_7012 := of_scheme_lem_489 j
          (AuxStruct155.auxDef_8343 (aux_sym_4879.schemeSheafListDef_4 k X p I []).toAuxStruct71) hres
          aux_lem_30184 h_step_13497
        obtain ⟨u0, h_step_13482⟩ : ∃ u0 : AuxStruct71 X',
            AuxNs6746 j (aux_sym_4879.schemeSheafListDef_4 k X p I []).toAuxStruct71 u0 :=
          ⟨_, AuxNs6746.of_scheme_lem_103 j (of_scheme_lem_515 _) h_step_7012⟩
        have ht' : AuxNs1146 C.proj (u0.schemeComapDef_4 C.proj) u0 :=
          of_scheme_lem_425 u0 C.proj
        have hsS : AuxNs1146 C.auxDef_10964
            ((aux_sym_4879.auxDef_616 (m + 1)).fld_2703 (schemeSheafListDef_48 k C.schemeDef_67
              (C.auxDef_10964 ≫ p) (I.comap C.auxDef_10964) [])).toAuxStruct71
            ((aux_sym_4879.auxDef_616 (m + 1)).fld_2703 (schemeSheafListDef_48 k X p I [])).toAuxStruct71 :=
          @AuxStruct255.of_scheme_lem_18 _ _ _ hspec
            (schemeSheafListDef_48 k X p I []) h_step_55785 (show schemeDef_59 X ≤ m + 1 by omega)
            C.schemeDef_67 (C.auxDef_10964 ≫ p) C.auxDef_10964 h_step_37407 h_step_7107 rfl h_step_36671
            (show schemeDef_59 C.schemeDef_67 ≤ m + 1 by omega)
        rw [eq_of_scheme_sheaf_lem_230 aux_sym_4879 k C.schemeDef_67 (C.auxDef_10964 ≫ p) (I.comap C.auxDef_10964) []
            (m + 1) (by omega),
          eq_of_scheme_sheaf_lem_230 aux_sym_4879 k X p I [] (m + 1) (by omega)] at hsS
        have h_step_12641 : AuxNs1146 C.proj
            ((aux_sym_4879.auxDef_616 (m + 1)).fld_2703 (schemeSheafListDef_48 k C.fld_1085.aux_sym_134
              (C.proj ≫ p') ((schemeSheafDef_75 j I).comap C.proj) [])).toAuxStruct71
            ((aux_sym_4879.auxDef_616 (m + 1)).fld_2703
              (schemeSheafListDef_48 k X' p' (schemeSheafDef_75 j I) [])).toAuxStruct71 :=
          @AuxStruct255.of_scheme_lem_18 _ _ _ hspec
            (schemeSheafListDef_48 k X' p' (schemeSheafDef_75 j I) []) h_step_38655
            (show schemeDef_59 X' ≤ m + 1 by omega) C.fld_1085.aux_sym_134 (C.proj ≫ p')
            C.proj h_step_51568 h_step_6069 rfl h_step_144
            (show schemeDef_59 C.fld_1085.aux_sym_134 ≤ m + 1 by omega)
        rw [eq_of_scheme_sheaf_lem_230 aux_sym_4879 k C.fld_1085.aux_sym_134 (C.proj ≫ p')
            ((schemeSheafDef_75 j I).comap C.proj) [] (m + 1) (by omega),
          eq_of_scheme_sheaf_lem_230 aux_sym_4879 k X' p' (schemeSheafDef_75 j I) [] (m + 1) (by omega)] at h_step_12641
        have aux_sym_10764 := AuxNs6746.of_scheme_lem_434 j C.auxDef_634 C.proj C.auxDef_10964
          C.aux_lem_15039.flip (aux_sym_4879.schemeSheafListDef_4 k X p I []).toAuxStruct71 u0
          (aux_sym_4879.schemeSheafListDef_4 k C.schemeDef_67 (C.auxDef_10964 ≫ p) (I.comap C.auxDef_10964) []).toAuxStruct71
          (u0.schemeComapDef_4 C.proj)
          (fun i hi => of_scheme_lem_118 u0 i hi)
          (fun i hi => of_scheme_lem_118 (u0.schemeComapDef_4 C.proj) i hi)
          h_step_13482 hsS ht'
        have huniq := AuxNs6746.of_scheme_lem_167 C.auxDef_634 aux_sym_10764 h_step_18538
        have hdesc := AuxNs1146.aux_sym_188 ht' h_step_12641 huniq
        exact AuxNs6746.aux_lem_132 j h_step_13482 hdesc

theorem aux_lem_16231 (B : AuxNs4980.{u}) (hB : B.AuxStruct63)
    (h_step_40064 : schemeDef_269.{u}) : schemeSheafListDef_38.{u} B := by
  intro k aux_sym_10199 h_step_27876 X X' p ism aux_sym_4602 h_step_23414 p' h_step_28597 h_step_30543 h_step_5606 j aux_sym_9412 h_step_3961 c hc h_step_49337 I hI h_step_22498 _ _
  exact aux_lem_27693 B hB h_step_40064 c k h_step_27876 X X' p p' j ism aux_sym_4602 h_step_23414 h_step_28597 h_step_30543 h_step_5606 h_step_3961 hc h_step_49337 I hI h_step_22498

theorem aux_lem_25913 (B : AuxNs4980.{u}) (hB : B.AuxStruct63) :
    schemeSheafListDef_38.{u} B :=
  aux_lem_16231 B hB aux_lem_3367

end AuxNs6572
