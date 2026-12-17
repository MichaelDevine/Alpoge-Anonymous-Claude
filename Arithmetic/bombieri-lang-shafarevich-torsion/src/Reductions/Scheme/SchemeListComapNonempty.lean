import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafComapEq16
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeSheafListMem
import Reductions.Scheme.SchemeSheafListEq13
import Reductions.Scheme.SchemeSheafList30
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3921

theorem nonempty_of_scheme_lem_4
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (aux_sym_9652 : AuxNs588.{u})
    (hspec : ∀ i : ℕ, AuxNs6162 P i (A i) aux_sym_9652)
    (hshift : AuxNs3821 P A)
    (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim)
    (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_30676 : S.dim ≤ T.dim)
    (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (h_step_302 : (AuxNs3921.schemeComapDef S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    Nonempty (AuxNs4672 q
      (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef_6 S q j)).auxDef_2183.toAuxStruct71
      (SchemeSheafNs17.auxDef_12949 hinv T A S j).auxDef_2183.toAuxStruct71) := by
  classical
  have : AlgebraicGeometry.Flat q := inferInstance
  revert hj
  induction j with
  | zero =>
    intro _
    have h_step_29413 : SchemeSheafNs17.auxDef_12949 hinv T A S 0
        = AuxNs6572.schemeSheafListDef_45 S.aux_sym_535 S.ideal S.mult S.boundary :=
      AuxNs3509.aux_lem_2755 hinv T (fun S₀ _ i => A i S₀) S
    have h_step_49386 : SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef_6 S q 0)
        = AuxNs6572.schemeSheafListDef_45 (AuxNs3921.schemeComapDef S q).aux_sym_535
            (AuxNs3921.schemeComapDef S q).ideal (AuxNs3921.schemeComapDef S q).mult
            (AuxNs3921.schemeComapDef S q).boundary := by
      rw [AuxNs3921.eq_zero_of_scheme_lem_16]
      exact AuxNs3509.aux_lem_2755 hinv T (fun S₀ _ i => A i S₀)
        (AuxNs3921.schemeComapDef S q)
    rw [h_step_29413, h_step_49386]
    simp only [AuxNs6572.AuxNs3839.aux_eq_lem_1731]
    refine ⟨AuxNs4672.schemeDef_273 q _ ?_ _ ?_⟩
    · intro i hi
      simp at hi
    · simp
  | succ j ih =>
    intro hj1
    have h_step_47315 : j < S.boundary.length := Nat.lt_of_succ_le hj1
    obtain ⟨D⟩ := ih (Nat.le_of_succ_le hj1)
    have h_step_37070 : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemeSheafNs17.auxDef_12949 hinv T A S j).proj
            (SchemeSheafNs17.auxDef_12949 hinv T A S j).length ≫ S.aux_sym_535) :=
      AuxNs1715.aux_lem_32272 h_step_14244 S hV _ _ le_rfl
    have h_step_18158 : AlgebraicGeometry.LocallyOfFiniteType
        ((SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
              (AuxNs3921.schemeComapDef_6 S q j)).proj
            (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
              (AuxNs3921.schemeComapDef_6 S q j)).length
          ≫ (AuxNs3921.schemeComapDef S q).aux_sym_535) :=
      AuxNs1715.aux_lem_32272 h_step_14244 (AuxNs3921.schemeComapDef S q) hV'
        _ _ le_rfl
    have hm : 1 ≤ S.mult := hV.one_le_mult
    have h_step_42469 : (AuxNs3509.sheafListDef_2 S
          (SchemeSheafNs17.auxDef_12949 hinv T A S j) h_step_37070 [] 0).dim ≤ T.dim :=
      h_step_14244.le_of_sheaf_list_lem_5 (T := T) hV (SchemeSheafNs17.auxDef_12949 hinv T A S j) h_step_37070 [] 0 h_step_30676
    have h_step_36880 :
        P (AuxNs3509.sheafListDef_2 S (SchemeSheafNs17.auxDef_12949 hinv T A S j) h_step_37070 [] 0).dim :=
      hmono _ _ h_step_42469 h_step_44540
    have hVU := SchemeSheafNs17.sheaf_list_lem_5 h_step_14244 S hV
      (SchemeSheafNs17.auxDef_12949 hinv T A S j) h_step_37070
    have h_step_27458 : (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q)
          (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
            (AuxNs3921.schemeComapDef_6 S q j)) h_step_18158 [] 0).dim ≤ T.dim :=
      h_step_14244.le_of_sheaf_list_lem_5 (T := T) hV'
        (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef_6 S q j))
        h_step_18158 [] 0 h_step_302
    have h_step_33677 : P (AuxNs3509.sheafListDef_2 (AuxNs3921.schemeComapDef S q)
          (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
            (AuxNs3921.schemeComapDef_6 S q j)) h_step_18158 [] 0).dim :=
      hmono _ _ h_step_27458 h_step_44540
    have hVU' := SchemeSheafNs17.sheaf_list_lem_5 h_step_14244 (AuxNs3921.schemeComapDef S q) hV'
      (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef_6 S q j))
      h_step_18158
    have h_step_27837 : ∀ x : ↥(AuxNs3921.schemeComapDef S q).scheme,
        aux_sym_9990 (AuxNs3921.schemeComapDef S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞) :=
      fun x => SchemeSheafNs17.le_of_scheme_lem_28 S q hV hO x
    have h_step_7726 : SchemeSheafNs17.auxDef_12949 hinv T A S (j + 1)
        = AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) S
            (SchemeSheafNs17.auxDef_12949 hinv T A S j) [] 0 j :=
      AuxNs3509.aux_lem_18004 hinv T (fun S₀ _ i => A i S₀) S j
    by_cases h_step_21010 : (S.boundary[j]'h_step_47315).comap q = ⊤
    · have h_step_51772 : AuxNs3921.schemeComapDef_6 S q (j + 1) = AuxNs3921.schemeComapDef_6 S q j :=
        AuxNs3921.eq_of_scheme_comap_lem_3 S q j h_step_47315 h_step_21010
      rw [h_step_7726, h_step_51772]
      have h_step_55806 : j < ((SchemeSheafNs17.auxDef_12949 hinv T A S j).boundary
          (SchemeSheafNs17.auxDef_12949 hinv T A S j).length).length :=
        lt_of_lt_of_le h_step_47315
          (AuxNs3921.aux_le_lem_1699 S (SchemeSheafNs17.auxDef_12949 hinv T A S j))
      have h_step_14305 : (((SchemeSheafNs17.auxDef_12949 hinv T A S j).boundary
              (SchemeSheafNs17.auxDef_12949 hinv T A S j).length).get ⟨j, h_step_55806⟩).comap D.auxDef_109
          = ⊤ := by
        rw [List.get_eq_getElem]
        exact AuxNs3921.comap_lem_49 S q
          (SchemeSheafNs17.auxDef_12949 hinv T A S j)
          (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
            (AuxNs3921.schemeComapDef_6 S q j)) D h_step_14244 hV hV' j h_step_47315 h_step_21010
      exact SchemeSheafNs19.nonempty_of_scheme_comap_lem P A aux_sym_9652 j S q
        (SchemeSheafNs17.auxDef_12949 hinv T A S j)
        (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef_6 S q j))
        D h_step_37070 h_step_14244 (hspec j) hV hm hO h_step_36880 hVU h_step_55806 h_step_14305 hinv T h_step_42469
    · have h_step_51772 : SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
            (AuxNs3921.schemeComapDef_6 S q (j + 1))
          = AuxNs2495.sheafDef_19 hinv T (fun S₀ _ i => A i S₀) (AuxNs3921.schemeComapDef S q)
              (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
                (AuxNs3921.schemeComapDef_6 S q j)) [] 0 (AuxNs3921.schemeComapDef_6 S q j) := by
        rw [AuxNs3921.eq_of_scheme_comap_lem_2 S q j h_step_47315 h_step_21010]
        exact AuxNs3509.aux_lem_18004 hinv T (fun S₀ _ i => A i S₀)
          (AuxNs3921.schemeComapDef S q) (AuxNs3921.schemeComapDef_6 S q j)
      rw [h_step_7726, h_step_51772]
      exact ⟨AuxNs703.comapDef_4 (P := P) (A := A) (aux_sym_9652 := aux_sym_9652) (j := j) (S := S)
        (q := q) (s := SchemeSheafNs17.auxDef_12949 hinv T A S j)
        (s' := SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
          (AuxNs3921.schemeComapDef_6 S q j))
        (AuxStruct54 := D) (h_step_37070 := h_step_37070) (h_step_18158 := h_step_18158) (hinv := hinv) (T := T)
        (h_step_14244 := h_step_14244) (hspec := hspec j) (h_step_26869 := hspec (AuxNs3921.schemeComapDef_6 S q j))
        (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (h_step_27837 := h_step_27837)
        (hj := h_step_47315) (h_step_21010 := h_step_21010) (h_step_36880 := h_step_36880) (hVU := hVU) (h_step_33677 := h_step_33677) (hVU' := hVU')
        (h_step_42469 := h_step_42469) (h_step_27458 := h_step_27458)⟩

def schemeDef_100
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → AuxNs588.{u}) (aux_sym_9652 : AuxNs588.{u})
    (hspec : ∀ i : ℕ, AuxNs6162 P i (A i) aux_sym_9652)
    (hshift : AuxNs3821 P A)
    (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (h_step_44540 : P T.dim)
    (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (h_step_30676 : S.dim ≤ T.dim)
    (hV' : (AuxNs3921.schemeComapDef S q).AuxNs91)
    (h_step_302 : (AuxNs3921.schemeComapDef S q).dim ≤ T.dim)
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    AuxNs4672 q
      (SchemeSheafNs17.auxDef_12949 hinv T A (AuxNs3921.schemeComapDef S q)
        (AuxNs3921.schemeComapDef_6 S q j)).auxDef_2183.toAuxStruct71
      (SchemeSheafNs17.auxDef_12949 hinv T A S j).auxDef_2183.toAuxStruct71 :=
  (nonempty_of_scheme_lem_4 P hmono A aux_sym_9652 hspec hshift h_step_14244 hinv T h_step_44540 S q hV hO h_step_30676 hV' h_step_302
    j hj).some

end AuxNs3921

end AuxNs6572

end
