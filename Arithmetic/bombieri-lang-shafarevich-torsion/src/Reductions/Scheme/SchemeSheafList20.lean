import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheaf
import Reductions.Scheme.SchemeSheafListEq5
import Reductions.Scheme.SchemeSheafList18
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafComap19
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem of_sheaf_list_lem_23
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u}) (h_step_45126 : aux_sym_694.SchemeSheafListStruct2.{u})
    (n : ℕ) (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O)
    (h_step_19888 : ∀ (j : ℕ) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      (aux_sym_2398 T.ideal T.mult).Nonempty → aux_sym_694.auxDef_1140 hres L j T hV hj)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_step_31046 : AuxNs6492.AuxNs1775 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.aux_sym_5079 L₁).AuxNs91) (hV₂ : (T.aux_sym_5079 L₂).AuxNs91) :
    AuxNs1146 (𝟙 T.scheme)
      (((auxDef_8794 hres).auxDef_9332 L j₂ (T.aux_sym_5079 L₂)).toAuxStruct71)
      (((auxDef_8794 hres).auxDef_9332 L j₁ (T.aux_sym_5079 L₁)).toAuxStruct71) := by
  classical
  by_cases hcs : (aux_sym_2398 T.ideal T.mult).Nonempty
  · have hN : AlgebraicGeometry.IsNoetherian T.scheme :=
      aux_sym_694.aux_lem_10426 T hV
    have hN₁ : AlgebraicGeometry.IsNoetherian (T.aux_sym_5079 L₁).scheme :=
      aux_sym_694.aux_lem_10426 _ hV₁
    have hN₂ : AlgebraicGeometry.IsNoetherian (T.aux_sym_5079 L₂).scheme :=
      aux_sym_694.aux_lem_10426 _ hV₂
    have aux_sym_10493 : AlgebraicGeometry.Flat (𝟙 T.scheme) := inferInstance
    have h_step_11886 : j₁ < (T.aux_sym_5079 L₁).boundary.length := hj₁
    have h_step_3670 : j₂ < (T.aux_sym_5079 L₂).boundary.length := hj₂
    have hpre : aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ h_step_11886 =
        aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₂) j₂ h_step_3670 :=
      aux_sym_694.eq_of_sheaf_list_lem_29 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    have hs₁ : _ ∨ _ := h_step_19888 j₁ (T.aux_sym_5079 L₁) hV₁ h_step_11886 hdim hO h_step_35767 hcs
    have hs₂ : _ ∨ _ := h_step_19888 j₂ (T.aux_sym_5079 L₂) hV₂ h_step_3670 hdim hO h_step_35767 hcs
    simp only [aux_lem_4901]
    rcases hs₁ with ⟨h_step_36164, h_step_37665, h_step_12251, he₁⟩ | ⟨h_step_36164, hb₁, h_step_37665, h_step_12251, he₁⟩
    · rcases hs₂ with ⟨h_step_20845, h_step_37140, h_step_30611, he₂⟩ | ⟨h_step_20845, hb₂, h_step_37140, h_step_30611, he₂⟩
      · have aux_sym_5024 : AuxNs1146 (𝟙 T.scheme)
            (aux_sym_694.sheafListDef_11 hres aux_lem_30184 (T.aux_sym_5079 L₂) j₂ h_step_3670
              (aux_sym_694.sheafComapDef_5 (T.aux_sym_5079 L₂))
              (aux_sym_694.sheafListComapDef_2 (T.aux_sym_5079 L₂))
              (L (aux_sym_694.auxDef_12070 (T.aux_sym_5079 L₂) j₂ h_step_3670)) h_step_37140).auxDef_203
            (aux_sym_694.sheafListDef_11 hres aux_lem_30184 (T.aux_sym_5079 L₁) j₁ h_step_11886
              (aux_sym_694.sheafComapDef_5 (T.aux_sym_5079 L₁))
              (aux_sym_694.sheafListComapDef_2 (T.aux_sym_5079 L₁))
              (L (aux_sym_694.auxDef_12070 (T.aux_sym_5079 L₁) j₁ h_step_11886)) h_step_37665).auxDef_203 :=
          h_step_46701.scheme_fld_6 T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((aux_sym_694.of_scheme_sheaf_lem_107 hbc (T.aux_sym_5079 L₁) j₁ h_step_11886
              (aux_sym_694.sheafComapDef_5 (T.aux_sym_5079 L₁))
              (aux_sym_694.sheafListComapDef_2 (T.aux_sym_5079 L₁)) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (comap_eq_of_scheme_sheaf_lem_27 L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ h_step_37665 h_step_37140
            (AuxNs1146.aux_decl_829
              (A := aux_sym_694.auxDef_12070 (T.aux_sym_5079 L₂) j₂ h_step_3670)
              (B := aux_sym_694.auxDef_12070 (T.aux_sym_5079 L₁) j₁ h_step_11886) _ _ _
              (aux_sym_694.of_sheaf_list_lem_30 hres h_step_46701 n L O hL hbc h_step_45126
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_31046 hV₁ hdim hO h_step_35767 hcs hV₂ hdim hO h_step_35767 hcs h_step_36164))
        rw [he₁, he₂]
        simp only [AuxStruct155.aux_eq_lem_1208]
        exact aux_sym_5024
      · exact absurd (hpre.symm.trans h_step_36164) h_step_20845
    · rcases hs₂ with ⟨h_step_20845, h_step_37140, h_step_30611, he₂⟩ | ⟨h_step_20845, hb₂, h_step_37140, h_step_30611, he₂⟩
      · exact absurd (hpre.trans h_step_20845) h_step_36164
      · have hcomap : (aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ h_step_11886).comap
            (𝟙 (T.aux_sym_5079 L₁).scheme) =
            aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ h_step_11886 := by
          rw [Scheme.IdealSheafData.comap_id]
        have h_step_29256 : aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₂) j₂ h_step_3670 =
            (aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ h_step_11886).comap
              (𝟙 (T.aux_sym_5079 L₁).scheme) := hpre.symm.trans hcomap.symm
        have h_step_37923 : AuxNs5124 (𝟙 (T.aux_sym_5079 L₁).scheme)
            ((aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ h_step_11886).comap
              (𝟙 (T.aux_sym_5079 L₁).scheme)) := by
          rw [hcomap]
          exact hb₁
        have aux_sym_5024 : AuxNs1146 (𝟙 T.scheme)
            (aux_sym_694.sheafListDef_11 hres aux_lem_30184 (T.aux_sym_5079 L₂) j₂ h_step_3670
              (aux_sym_694.sheafComapDef (T.aux_sym_5079 L₂) j₂ h_step_3670)
              (aux_sym_694.sheafListComapDef_6 (T.aux_sym_5079 L₂) j₂ h_step_3670)
              (L (aux_sym_694.auxDef_6088 (T.aux_sym_5079 L₂) j₂ h_step_3670)) h_step_37140).auxDef_203
            (aux_sym_694.sheafListDef_11 hres aux_lem_30184 (T.aux_sym_5079 L₁) j₁ h_step_11886
              (aux_sym_694.sheafComapDef (T.aux_sym_5079 L₁) j₁ h_step_11886)
              (aux_sym_694.sheafListComapDef_6 (T.aux_sym_5079 L₁) j₁ h_step_11886)
              (L (aux_sym_694.auxDef_6088 (T.aux_sym_5079 L₁) j₁ h_step_11886)) h_step_37665).auxDef_203 :=
          h_step_46701.scheme_fld_6 T.scheme T.scheme
            ((L₁.get ⟨j₁, hj₁⟩).subscheme) ((L₂.get ⟨j₂, hj₂⟩).subscheme)
            ((L₁.get ⟨j₁, hj₁⟩).subschemeι) ((L₂.get ⟨j₂, hj₂⟩).subschemeι)
            (𝟙 T.scheme) _
            ((aux_sym_694.of_scheme_sheaf_lem_107 hbc (T.aux_sym_5079 L₁) j₁ h_step_11886
              (aux_sym_694.sheafComapDef (T.aux_sym_5079 L₁) j₁ h_step_11886)
              (aux_sym_694.sheafListComapDef_6 (T.aux_sym_5079 L₁) j₁ h_step_11886) T.scheme (𝟙 T.scheme)
              (L₂.get ⟨j₂, hj₂⟩) (comap_eq_of_scheme_sheaf_lem_27 L₁ L₂ j₁ j₂ hj₁ hj₂ heq)).flip)
            _ _ h_step_37665 h_step_37140
            (AuxNs1146.aux_decl_829
              (A := aux_sym_694.auxDef_6088 (T.aux_sym_5079 L₂) j₂ h_step_3670)
              (B := aux_sym_694.auxDef_6088 (T.aux_sym_5079 L₁) j₁ h_step_11886) _ _ _
              (aux_sym_694.of_sheaf_list_lem_46 hres h_step_46701 n L O hL hbc h_step_45126
                T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_31046 hV₁ hdim hO h_step_35767 hcs hV₂ hdim hO h_step_35767 hcs h_step_36164))
        have hfin : AuxNs1146 (𝟙 T.scheme)
            (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₂) j₂ h_step_3670) hb₂
              (aux_sym_694.sheafListDef_11 hres aux_lem_30184 (T.aux_sym_5079 L₂) j₂
                h_step_3670 (aux_sym_694.sheafComapDef (T.aux_sym_5079 L₂) j₂ h_step_3670)
                (aux_sym_694.sheafListComapDef_6 (T.aux_sym_5079 L₂) j₂ h_step_3670)
                (L (aux_sym_694.auxDef_6088 (T.aux_sym_5079 L₂) j₂ h_step_3670)) h_step_37140)).auxDef_203
            (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ h_step_11886) hb₁
              (aux_sym_694.sheafListDef_11 hres aux_lem_30184 (T.aux_sym_5079 L₁) j₁
                h_step_11886 (aux_sym_694.sheafComapDef (T.aux_sym_5079 L₁) j₁ h_step_11886)
                (aux_sym_694.sheafListComapDef_6 (T.aux_sym_5079 L₁) j₁ h_step_11886)
                (L (aux_sym_694.auxDef_6088 (T.aux_sym_5079 L₁) j₁ h_step_11886)) h_step_37665)).auxDef_203 := by
          rw [AuxStruct155.eq_of_scheme_sheaf_lem_350 h_step_29256 hb₂ h_step_37923
            (aux_sym_694.sheafListDef_11 hres aux_lem_30184 (T.aux_sym_5079 L₂) j₂ h_step_3670
              (aux_sym_694.sheafComapDef (T.aux_sym_5079 L₂) j₂ h_step_3670)
              (aux_sym_694.sheafListComapDef_6 (T.aux_sym_5079 L₂) j₂ h_step_3670)
              (L (aux_sym_694.auxDef_6088 (T.aux_sym_5079 L₂) j₂ h_step_3670)) h_step_37140)]
          exact AuxNs1146.sheaf_aux aux_sym_5024 _ hb₁ h_step_37923
        rw [he₁, he₂]
        simp only [AuxStruct155.aux_eq_lem_1208]
        exact hfin
  · have h_step_35424 : aux_sym_2398 T.ideal T.mult = ∅ := Set.not_nonempty_iff_eq_empty.mp hcs
    exact AuxNs1146.of_scheme_lem_524 _ _ _
      (aux_eq_zero_lem_1209 hres n L j₂ (T.aux_sym_5079 L₂) hV₂ hdim hO h_step_35767
        hj₂ h_step_35424)
      (aux_eq_zero_lem_1209 hres n L j₁ (T.aux_sym_5079 L₁) hV₁ hdim hO h_step_35767
        hj₁ h_step_35424)

theorem aux_lem_5579
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u}) (h_step_45126 : aux_sym_694.SchemeSheafListStruct2.{u})
    (n : ℕ) (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O)
    (h_step_19888 : ∀ (j : ℕ) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      (aux_sym_2398 T.ideal T.mult).Nonempty → aux_sym_694.auxDef_1140 hres L j T hV hj) :
    aux_sym_694.SheafListStruct hres n L :=
  ⟨fun T hV hdim hO h_step_35767 L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_31046 hV₁ hV₂ =>
    of_sheaf_list_lem_23 hres h_step_46701 hbc h_step_45126 n L O hL h_step_19888 T hV hdim hO h_step_35767
      L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_31046 hV₁ hV₂⟩

theorem aux_le_lem_2647
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u}) (h_step_45126 : aux_sym_694.SchemeSheafListStruct2.{u})
    (n : ℕ) (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O)
    (h_step_19888 : ∀ (j : ℕ) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      (aux_sym_2398 T.ideal T.mult).Nonempty → aux_sym_694.auxDef_1140 hres L j T hV hj) :
    AuxNs3821 (fun d => d ≤ n) fun j => (auxDef_8794 hres).auxDef_9332 L j :=
  aux_sym_694.aux_le_lem_3292 hres n L
    (aux_lem_5579 hres h_step_46701 hbc h_step_45126 n L O hL h_step_19888)

end AuxNs6572

end
