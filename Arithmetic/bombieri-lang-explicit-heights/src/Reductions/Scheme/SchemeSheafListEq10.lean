import Mathlib
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafListEq5
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafRingHom12
import Reductions.Scheme.SchemeSheafList60

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

private theorem list_eq_lem_18 {α : Type*} (p : α → Bool) (g : α → α)
    (hpg : ∀ a, p a = false → p (g a) = false) {A B : List α}
    (hAB : List.filter p A = List.filter p B) :
    List.filter p (A.map g) = List.filter p (B.map g) := by
  have key : ∀ L : List α,
      List.filter p (L.map g) = List.filter p ((List.filter p L).map g) := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : p a = true
      · simp [List.filter_cons, ha, ih]
      · have ha' : p a = false := by simpa using ha
        have hga : p (g a) = false := hpg a ha'
        simp [ha', hga, ih]
  rw [key A, key B, hAB]

private theorem of_scheme_sheaf_lem_253 {X : Scheme.{u}} (g : X.IdealSheafData → X.IdealSheafData)
    (hg : g ⊤ = ⊤) {A B : List X.IdealSheafData} (h : AuxNs6492.AuxNs1775 A B) :
    AuxNs6492.AuxNs1775 (A.map g) (B.map g) := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17] at h ⊢
  unfold AuxNs6492.schemeSheafListDef_7 at h ⊢
  refine list_eq_lem_18 _ g ?_ h
  intro a ha
  have ha' : a = ⊤ := by simpa using ha
  subst ha'
  simp [hg]

private theorem list_comap_of_scheme_lem_16 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (A B : List X.IdealSheafData) (a b : ℕ) (ha : a < A.length) (hb : b < B.length)
    (h : AuxNs6492.AuxNs1775 (A.eraseIdx a) (B.eraseIdx b)) :
    AuxNs6492.AuxNs1775
      (List.take (A.length - 1)
        ((List.map (schemeSheafDef_9 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) A)
          ++ [schemeSheafComapDef_21 (𝟙 X) Z]).eraseIdx a))
      (List.take (B.length - 1)
        ((List.map (schemeSheafDef_9 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
          ++ [schemeSheafComapDef_21 (𝟙 X) Z]).eraseIdx b)) := by
  have hcomap : ∀ I : X.IdealSheafData, I.comap (𝟙 X) = I := by
    intro I
    simp
  have hgtop : (fun D : X.IdealSheafData => schemeSheafDef_9 (𝟙 X) Z (D.comap (𝟙 X))) ⊤
      = (⊤ : X.IdealSheafData) := by
    show schemeSheafDef_9 (𝟙 X) Z ((⊤ : X.IdealSheafData).comap (𝟙 X)) = ⊤
    rw [hcomap]
    have h1 := comap_le_of_scheme_sheaf_lem_15 (𝟙 X) Z (⊤ : X.IdealSheafData)
    rw [hcomap] at h1
    exact le_antisymm le_top h1
  have key : ∀ (C : List X.IdealSheafData) (c : ℕ), c < C.length →
      List.take (C.length - 1)
        ((List.map (schemeSheafDef_9 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) C)
          ++ [schemeSheafComapDef_21 (𝟙 X) Z]).eraseIdx c)
        = List.map (fun D : X.IdealSheafData => schemeSheafDef_9 (𝟙 X) Z (D.comap (𝟙 X)))
            (C.eraseIdx c) := by
    intro C c hc
    have hlen : (List.map (fun D : X.IdealSheafData =>
        schemeSheafDef_9 (𝟙 X) Z (D.comap (𝟙 X))) (C.eraseIdx c)).length = C.length - 1 := by
      rw [List.length_map]
      exact List.length_eraseIdx_of_lt hc
    have aux_sym_5060 : ∀ f : X.IdealSheafData → X.IdealSheafData, c < (C.map f).length := by
      intro f
      rw [List.length_map]
      exact hc
    simp only [List.map_map, Function.comp_def]
    rw [List.eraseIdx_append_of_lt_length (aux_sym_5060 _)]
    rw [List.eraseIdx_map, ← hlen, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  rw [key A a ha, key B b hb]
  exact of_scheme_sheaf_lem_253 (fun D : X.IdealSheafData => schemeSheafDef_9 (𝟙 X) Z (D.comap (𝟙 X)))
    hgtop h

theorem eq_of_sheaf_list_lem_2 (T : AuxNs6492.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    sheafComapDef (T.aux_sym_5079 L₂) j₂ hj₂ = sheafComapDef (T.aux_sym_5079 L₁) j₁ hj₁ := by
  unfold sheafComapDef
  rw [eq_of_sheaf_list_lem_29 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  rfl

theorem list_of_sheaf_lem (T : AuxNs6492.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_step_31046 : AuxNs6492.AuxNs1775 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁)) :
    AuxNs6492.AuxNs1775
      (List.take (L₂.length - 1) ((sheafListComapDef_6 (T.aux_sym_5079 L₂) j₂ hj₂).eraseIdx j₂))
      (List.take (L₁.length - 1) ((sheafListComapDef_6 (T.aux_sym_5079 L₁) j₁ hj₁).eraseIdx j₁)) := by
  unfold sheafListComapDef_6
  rw [eq_of_sheaf_list_lem_29 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
  exact list_comap_of_scheme_lem_16
    (schemeSheafDef_33 (T.aux_sym_5079 L₂) j₂ hj₂) L₂ L₁ j₂ j₁ hj₂ hj₁ h_step_31046

theorem aux_sym_7099 : SchemeSheafListStruct2.{u} :=
  ⟨scheme_lem_12, scheme_surjective_lem_2, eq_of_sheaf_list_lem_2, list_of_sheaf_lem⟩

end aux_sym_694

end AuxNs6572

end
