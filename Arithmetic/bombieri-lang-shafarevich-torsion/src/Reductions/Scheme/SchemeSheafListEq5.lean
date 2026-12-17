import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafList18
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem comap_eq_of_scheme_sheaf_lem_166 (X : Scheme.{u}) (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Scheme.IdealSheafData.comap_id, ih]

theorem comap_eq_of_scheme_sheaf_lem_27 {X : Scheme.{u}} (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (heq : E₁.get ⟨j₁, hj₁⟩ = E₂.get ⟨j₂, hj₂⟩) :
    E₂.get ⟨j₂, hj₂⟩ = (E₁.get ⟨j₁, hj₁⟩).comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id, heq]

private theorem comap_eq_of_scheme_sheaf_lem_181 {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A = B) :
    A = B.comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id]; exact h

private theorem comap_of_scheme_sheaf_lem_40 {X : Scheme.{u}} {A B : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 A B) :
    AuxNs6492.AuxNs1775 A (B.map fun D => D.comap (𝟙 X)) := by
  rw [comap_eq_of_scheme_sheaf_lem_166]; exact h

private theorem eq_of_scheme_sheaf_lem_74 {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData)
    (h : E₁.length < (E₁ ++ D :: E₂).length) :
    (E₁ ++ D :: E₂).get ⟨E₁.length, h⟩ = D := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem eq_of_scheme_sheaf_lem_57 {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData) :
    (E₁ ++ D :: E₂).eraseIdx E₁.length = E₁ ++ E₂ := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem of_scheme_lem_493 {X : Scheme.{u}} (A B : AuxStruct71 X)
    (h : AuxNs1146 (𝟙 X) A B) : A.AuxNs202 B := by
  unfold AuxNs1146 at h
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ A.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hh : σ 0 hi = A.isoZero.hom ≫ B.isoZero.inv := by
          rw [Iso.eq_comp_inv]
          simpa using h0
        rw [hh]
        infer_instance
    | succ k ih =>
        intro hi
        have hk : k < A.length := hi
        exact (hpb k hk).isIso_fst_of_isIso (ih (le_of_lt hk))
  unfold AuxStruct71.AuxNs202
  exact ⟨hlen, fun i hi => @asIso Scheme _ _ _ (σ i hi) (hiso i hi), by simpa using h0,
    fun i hi => (hpb i hi).w, fun i hi => (hc i hi).symm⟩

namespace aux_sym_694

theorem eq_of_sheaf_list_lem_29 (T : AuxNs6492.{u})
    (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ)
    (hj₂ : j₂ < L₂.length) (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ hj₁ = schemeSheafDef_33 (T.aux_sym_5079 L₂) j₂ hj₂ := by
  rw [aux_eq_lem_14778 (T.aux_sym_5079 L₁) j₁ hj₁,
    aux_eq_lem_14778 (T.aux_sym_5079 L₂) j₂ hj₂]
  show schemeSheafDef_81 T.ideal T.mult (L₁.get ⟨j₁, hj₁⟩)
      = schemeSheafDef_81 T.ideal T.mult (L₂.get ⟨j₂, hj₂⟩)
  rw [heq]

structure SchemeSheafListStruct2 : Prop where
  scheme_fld_16 : ∀ X : Scheme.{u}, AlgebraicGeometry.Smooth (𝟙 X)
  surjective_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Surjective (𝟙 X)
  eq_of_sheaf_list_lem_2 :
    ∀ (T : AuxNs6492.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      sheafComapDef (T.aux_sym_5079 L₂) j₂ hj₂ = sheafComapDef (T.aux_sym_5079 L₁) j₁ hj₁
  list_of_sheaf_lem :
    ∀ (T : AuxNs6492.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      AuxNs6492.AuxNs1775 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      AuxNs6492.AuxNs1775
        (List.take (L₂.length - 1) ((sheafListComapDef_6 (T.aux_sym_5079 L₂) j₂ hj₂).eraseIdx j₂))
        (List.take (L₁.length - 1) ((sheafListComapDef_6 (T.aux_sym_5079 L₁) j₁ hj₁).eraseIdx j₁))

private theorem list_comap_of_sheaf_lem_5 (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O)
    (S : AuxNs6492.{u}) (j : ℕ) (hj : j < S.boundary.length)
    (I₀ : S.scheme.IdealSheafData) (E₀ : List S.scheme.IdealSheafData)
    (D' : S.scheme.IdealSheafData)
    (ψ : D'.subscheme ⟶ (sheafListComapDef S j hj I₀ E₀).scheme)
    [AlgebraicGeometry.Smooth ψ] [AlgebraicGeometry.Surjective ψ]
    (hq : ψ ≫ (sheafListComapDef S j hj I₀ E₀).aux_sym_535 = D'.subschemeι ≫ S.aux_sym_535)
    (I₀' : S.scheme.IdealSheafData) (F : List S.scheme.IdealSheafData)
    (aux_sym_8526 : (I₀.comap (S.boundary.get ⟨j, hj⟩).subschemeι).comap ψ = I₀'.comap D'.subschemeι)
    (h_step_31046 : AuxNs6492.AuxNs1775
      (List.map (fun aux_sym_4596 => aux_sym_4596.comap ψ)
        (List.map (fun aux_sym_4596 => aux_sym_4596.comap (S.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (S.boundary.length - 1) (E₀.eraseIdx j))))
      (List.map (fun aux_sym_4596 => aux_sym_4596.comap D'.subschemeι) F))
    (hV₁ : (sheafListComapDef S j hj I₀ E₀).AuxNs91)
    (hd₁ : (sheafListComapDef S j hj I₀ E₀).dim < n)
    (hV₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.aux_sym_535) (I₀'.comap D'.subschemeι)
      (List.map (fun aux_sym_4596 => aux_sym_4596.comap D'.subschemeι) F)).AuxNs91)
    (hd₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.aux_sym_535) (I₀'.comap D'.subschemeι)
      (List.map (fun aux_sym_4596 => aux_sym_4596.comap D'.subschemeι) F)).dim < n) :
    AuxNs1146 ψ
      (L (S.subst D'.subscheme (D'.subschemeι ≫ S.aux_sym_535) (I₀'.comap D'.subschemeι)
        (List.map (fun aux_sym_4596 => aux_sym_4596.comap D'.subschemeι) F))).toAuxStruct71
      (L (sheafListComapDef S j hj I₀ E₀)).toAuxStruct71 := by
  rw [← aux_sym_8526] at hV₂ hd₂ ⊢
  have h_step_44864 : AuxNs6492.AuxNs1775
      ((sheafListComapDef S j hj I₀ E₀).aux_sym_1880 D'.subscheme
        (D'.subschemeι ≫ S.aux_sym_535) ψ).boundary
      (List.map (fun aux_sym_4596 => aux_sym_4596.comap D'.subschemeι) F) := h_step_31046
  have h_step_30129 : (((sheafListComapDef S j hj I₀ E₀).aux_sym_1880 D'.subscheme
      (D'.subschemeι ≫ S.aux_sym_535) ψ).aux_sym_5079
      (List.map (fun aux_sym_4596 => aux_sym_4596.comap D'.subschemeι) F)).AuxNs91 := hV₂
  have aux_sym_4142 : (((sheafListComapDef S j hj I₀ E₀).aux_sym_1880 D'.subscheme
      (D'.subschemeι ≫ S.aux_sym_535) ψ).aux_sym_5079
      (List.map (fun aux_sym_4596 => aux_sym_4596.comap D'.subschemeι) F)).dim < n := hd₂
  exact hL.fld_1639 (sheafListComapDef S j hj I₀ E₀) hV₁ hd₁ D'.subscheme
    (D'.subschemeι ≫ S.aux_sym_535) ψ hq (List.map (fun aux_sym_4596 => aux_sym_4596.comap D'.subschemeι) F)
    h_step_44864 h_step_30129 aux_sym_4142

theorem of_sheaf_list_lem_35
    (hbc : SchemeSheafListStruct4.{u}) (h_step_45126 : SchemeSheafListStruct2.{u})
    (n : ℕ) (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O)
    (T : AuxNs6492.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : T.scheme.IdealSheafData) (h_step_21666 : List T.scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (𝟙 T.scheme))
    (hE : AuxNs6492.AuxNs1775
      (List.take (L₂.length - 1) (h_step_21666.eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) (E₀.eraseIdx j₁))))
    (hV₁ : (sheafListComapDef (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀).AuxNs91)
    (hd₁ : (sheafListComapDef (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀).dim < n)
    (hV₂ : (sheafListComapDef (T.aux_sym_5079 L₂) j₂ hj₂ I₀' h_step_21666).AuxNs91)
    (hd₂ : (sheafListComapDef (T.aux_sym_5079 L₂) j₂ hj₂ I₀' h_step_21666).dim < n) :
    AuxNs1146
      (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) (comap_eq_of_scheme_sheaf_lem_27 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (sheafListComapDef (T.aux_sym_5079 L₂) j₂ hj₂ I₀' h_step_21666)).toAuxStruct71
      (L (sheafListComapDef (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀)).toAuxStruct71 := by
  have hD : L₂.get ⟨j₂, hj₂⟩ = (L₁.get ⟨j₁, hj₁⟩).comap (𝟙 T.scheme) :=
    comap_eq_of_scheme_sheaf_lem_27 L₁ L₂ j₁ j₂ hj₁ hj₂ heq
  have h_step_54595 : AlgebraicGeometry.Smooth (𝟙 T.scheme) := h_step_45126.scheme_fld_16 T.scheme
  have h_step_52175 : AlgebraicGeometry.Surjective (𝟙 T.scheme) := h_step_45126.surjective_id T.scheme
  have hsq := of_scheme_sheaf_lem_107 hbc (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme
    (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩) hD
  have h_step_18981 : AlgebraicGeometry.Smooth
      (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    hbc.aux_sym_10204 T.scheme T.scheme
      ((T.aux_sym_5079 L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.aux_sym_5079 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hsq.flip h_step_54595
  have hsur : AlgebraicGeometry.Surjective
      (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    @surjective_of_scheme_lem_9 T.scheme T.scheme
      ((T.aux_sym_5079 L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.aux_sym_5079 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) h_step_52175 hsq.flip
  have hw : (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.aux_sym_5079 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι := by
    simpa using hsq.w
  have h2 : ((schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.aux_sym_5079 L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι)
        ≫ (T.aux_sym_5079 L₁).aux_sym_535
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.aux_sym_5079 L₁).aux_sym_535 :=
    congrArg (fun f => f ≫ (T.aux_sym_5079 L₁).aux_sym_535) hw
  have hq : (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ (sheafListComapDef (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀).aux_sym_535
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.aux_sym_5079 L₁).aux_sym_535 :=
    (Category.assoc _ _ _).symm.trans h2
  refine @list_comap_of_sheaf_lem_5 n L O hL (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀
    (L₂.get ⟨j₂, hj₂⟩)
    (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) h_step_18981 hsur hq I₀'
    (List.take (L₂.length - 1) (h_step_21666.eraseIdx j₂)) ?_ ?_ hV₁ hd₁ hV₂ hd₂
  · rw [hI]
    exact comap_eq_of_scheme_sheaf_lem_167 (𝟙 T.scheme) ((T.aux_sym_5079 L₁).boundary.get ⟨j₁, hj₁⟩)
      (L₂.get ⟨j₂, hj₂⟩) hD I₀
  · exact (comap_of_scheme_sheaf_lem_87 (𝟙 T.scheme)
      ((T.aux_sym_5079 L₁).boundary.get ⟨j₁, hj₁⟩) (L₂.get ⟨j₂, hj₂⟩) hD
      (List.take (L₁.length - 1) (E₀.eraseIdx j₁))
      (List.take (L₂.length - 1) (h_step_21666.eraseIdx j₂)) hE).symm

theorem of_sheaf_list_lem_30
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (n : ℕ) (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O)
    (hbc : SchemeSheafListStruct4.{u}) (h_step_45126 : SchemeSheafListStruct2.{u})
    (T : AuxNs6492.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_step_31046 : AuxNs6492.AuxNs1775 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.aux_sym_5079 L₁).AuxNs91)
    (h_step_51454 : (T.aux_sym_5079 L₁).dim ≤ n)
    (h_step_26234 : (T.aux_sym_5079 L₁).auxDef_7325)
    (h_step_24043 : (T.aux_sym_5079 L₁).auxDef_9185 hV₁.fld_2769)
    (h_step_43803 : (aux_sym_2398 (T.aux_sym_5079 L₁).ideal (T.aux_sym_5079 L₁).mult).Nonempty)
    (hV₂ : (T.aux_sym_5079 L₂).AuxNs91)
    (h_step_54380 : (T.aux_sym_5079 L₂).dim ≤ n)
    (h_step_28282 : (T.aux_sym_5079 L₂).auxDef_7325)
    (h_step_48159 : (T.aux_sym_5079 L₂).auxDef_9185 hV₂.fld_2769)
    (h_step_52525 : (aux_sym_2398 (T.aux_sym_5079 L₂).ideal (T.aux_sym_5079 L₂).mult).Nonempty)
    (aux_sym_5944 : schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ hj₁ = ⊤) :
    AuxNs1146
      (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ (sheafComapDef_5 (T.aux_sym_5079 L₁))
        (sheafListComapDef_2 (T.aux_sym_5079 L₁)) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (comap_eq_of_scheme_sheaf_lem_27 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (auxDef_12070 (T.aux_sym_5079 L₂) j₂ hj₂)).toAuxStruct71
      (L (auxDef_12070 (T.aux_sym_5079 L₁) j₁ hj₁)).toAuxStruct71 := by
  have h_step_20845 : schemeSheafDef_33 (T.aux_sym_5079 L₂) j₂ hj₂ = ⊤ := by
    rw [← eq_of_sheaf_list_lem_29 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact aux_sym_5944
  have h_step_38347 : (L₁.eraseIdx j₁).length = L₁.length - 1 := by
    simp [List.length_eraseIdx, hj₁]
  have h_step_14924 : (L₂.eraseIdx j₂).length = L₂.length - 1 := by
    simp [List.length_eraseIdx, hj₂]
  have ht₁ : List.take (L₁.length - 1) (L₁.eraseIdx j₁) = L₁.eraseIdx j₁ := by
    rw [← h_step_38347]; simp
  have ht₂ : List.take (L₂.length - 1) (L₂.eraseIdx j₂) = L₂.eraseIdx j₂ := by
    rw [← h_step_14924]; simp
  have hI : sheafComapDef_5 (T.aux_sym_5079 L₂)
      = (sheafComapDef_5 (T.aux_sym_5079 L₁)).comap (𝟙 T.scheme) :=
    (Scheme.IdealSheafData.comap_id _).symm
  have hE : AuxNs6492.AuxNs1775
      (List.take (L₂.length - 1) ((sheafListComapDef_2 (T.aux_sym_5079 L₂)).eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) ((sheafListComapDef_2 (T.aux_sym_5079 L₁)).eraseIdx j₁))) := by
    rw [aux_eq_lem_6321 (T.aux_sym_5079 L₂), aux_eq_lem_6321 (T.aux_sym_5079 L₁)]
    show AuxNs6492.AuxNs1775 (List.take (L₂.length - 1) (L₂.eraseIdx j₂))
        (List.map (fun D => D.comap (𝟙 T.scheme)) (List.take (L₁.length - 1) (L₁.eraseIdx j₁)))
    rw [ht₁, ht₂, comap_eq_of_scheme_sheaf_lem_166]
    exact h_step_31046
  have aux_sym_9141 : (auxDef_12070 (T.aux_sym_5079 L₁) j₁ hj₁).AuxNs91 :=
    h_step_46701.fld_2452 (T.aux_sym_5079 L₁) hV₁ h_step_26234 h_step_24043 j₁ hj₁ aux_sym_5944
  have h_step_13759 : (auxDef_12070 (T.aux_sym_5079 L₂) j₂ hj₂).AuxNs91 :=
    h_step_46701.fld_2452 (T.aux_sym_5079 L₂) hV₂ h_step_28282 h_step_48159 j₂ hj₂ h_step_20845
  have hda : (auxDef_12070 (T.aux_sym_5079 L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (h_step_46701.aux_sym_2603 (T.aux_sym_5079 L₁) hV₁ h_step_43803 j₁ hj₁
      (sheafComapDef_5 (T.aux_sym_5079 L₁)) (sheafListComapDef_2 (T.aux_sym_5079 L₁))) h_step_51454
  have hdb : (auxDef_12070 (T.aux_sym_5079 L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (h_step_46701.aux_sym_2603 (T.aux_sym_5079 L₂) hV₂ h_step_52525 j₂ hj₂
      (sheafComapDef_5 (T.aux_sym_5079 L₂)) (sheafListComapDef_2 (T.aux_sym_5079 L₂))) h_step_54380
  exact of_sheaf_list_lem_35 hbc h_step_45126 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (sheafComapDef_5 (T.aux_sym_5079 L₁)) (sheafListComapDef_2 (T.aux_sym_5079 L₁))
    (sheafComapDef_5 (T.aux_sym_5079 L₂)) (sheafListComapDef_2 (T.aux_sym_5079 L₂))
    hI hE aux_sym_9141 hda h_step_13759 hdb

theorem of_sheaf_list_lem_46
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (n : ℕ) (L O : AuxNs588.{u}) (hL : AuxStruct255 (fun d => d < n) L O)
    (hbc : SchemeSheafListStruct4.{u}) (h_step_45126 : SchemeSheafListStruct2.{u})
    (T : AuxNs6492.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_step_31046 : AuxNs6492.AuxNs1775 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.aux_sym_5079 L₁).AuxNs91)
    (h_step_51454 : (T.aux_sym_5079 L₁).dim ≤ n)
    (h_step_26234 : (T.aux_sym_5079 L₁).auxDef_7325)
    (h_step_24043 : (T.aux_sym_5079 L₁).auxDef_9185 hV₁.fld_2769)
    (h_step_43803 : (aux_sym_2398 (T.aux_sym_5079 L₁).ideal (T.aux_sym_5079 L₁).mult).Nonempty)
    (hV₂ : (T.aux_sym_5079 L₂).AuxNs91)
    (h_step_54380 : (T.aux_sym_5079 L₂).dim ≤ n)
    (h_step_28282 : (T.aux_sym_5079 L₂).auxDef_7325)
    (h_step_48159 : (T.aux_sym_5079 L₂).auxDef_9185 hV₂.fld_2769)
    (h_step_52525 : (aux_sym_2398 (T.aux_sym_5079 L₂).ideal (T.aux_sym_5079 L₂).mult).Nonempty)
    (aux_sym_5944 : schemeSheafDef_33 (T.aux_sym_5079 L₁) j₁ hj₁ ≠ ⊤) :
    AuxNs1146
      (schemeSheafListDef_3 (T.aux_sym_5079 L₁) j₁ hj₁ (sheafComapDef (T.aux_sym_5079 L₁) j₁ hj₁)
        (sheafListComapDef_6 (T.aux_sym_5079 L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (comap_eq_of_scheme_sheaf_lem_27 L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (auxDef_6088 (T.aux_sym_5079 L₂) j₂ hj₂)).toAuxStruct71
      (L (auxDef_6088 (T.aux_sym_5079 L₁) j₁ hj₁)).toAuxStruct71 := by
  have h_step_20845 : schemeSheafDef_33 (T.aux_sym_5079 L₂) j₂ hj₂ ≠ ⊤ := by
    rw [← eq_of_sheaf_list_lem_29 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact aux_sym_5944
  have hI := comap_eq_of_scheme_sheaf_lem_181 (h_step_45126.eq_of_sheaf_list_lem_2 T L₁ L₂ j₁ hj₁ j₂ hj₂ heq)
  have hE := comap_of_scheme_sheaf_lem_40 (h_step_45126.list_of_sheaf_lem T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_step_31046)
  have aux_sym_9141 : (auxDef_6088 (T.aux_sym_5079 L₁) j₁ hj₁).AuxNs91 :=
    h_step_46701.fld_1679 (T.aux_sym_5079 L₁) hV₁ h_step_26234 h_step_24043 j₁ hj₁ aux_sym_5944
  have h_step_13759 : (auxDef_6088 (T.aux_sym_5079 L₂) j₂ hj₂).AuxNs91 :=
    h_step_46701.fld_1679 (T.aux_sym_5079 L₂) hV₂ h_step_28282 h_step_48159 j₂ hj₂ h_step_20845
  have hda : (auxDef_6088 (T.aux_sym_5079 L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (h_step_46701.aux_sym_2603 (T.aux_sym_5079 L₁) hV₁ h_step_43803 j₁ hj₁
      (sheafComapDef (T.aux_sym_5079 L₁) j₁ hj₁)
      (sheafListComapDef_6 (T.aux_sym_5079 L₁) j₁ hj₁)) h_step_51454
  have hdb : (auxDef_6088 (T.aux_sym_5079 L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (h_step_46701.aux_sym_2603 (T.aux_sym_5079 L₂) hV₂ h_step_52525 j₂ hj₂
      (sheafComapDef (T.aux_sym_5079 L₂) j₂ hj₂)
      (sheafListComapDef_6 (T.aux_sym_5079 L₂) j₂ hj₂)) h_step_54380
  exact of_sheaf_list_lem_35 hbc h_step_45126 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (sheafComapDef (T.aux_sym_5079 L₁) j₁ hj₁) (sheafListComapDef_6 (T.aux_sym_5079 L₁) j₁ hj₁)
    (sheafComapDef (T.aux_sym_5079 L₂) j₂ hj₂) (sheafListComapDef_6 (T.aux_sym_5079 L₂) j₂ hj₂)
    hI hE aux_sym_9141 hda h_step_13759 hdb

structure SheafListStruct (hres : AuxNs5746.{u}) (n : ℕ)
    (L : AuxNs588.{u}) : Prop where
  h_step_7527 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
      (h_step_11629 : T.auxDef_9185 hV.fld_2769) (L₁ L₂ : List T.scheme.IdealSheafData)
      (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      AuxNs6492.AuxNs1775 (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      (T.aux_sym_5079 L₁).AuxNs91 → (T.aux_sym_5079 L₂).AuxNs91 →
      AuxNs1146 (𝟙 T.scheme)
        (((auxDef_8794 hres).auxDef_9332 L j₂ (T.aux_sym_5079 L₂)).toAuxStruct71)
        (((auxDef_8794 hres).auxDef_9332 L j₁ (T.aux_sym_5079 L₁)).toAuxStruct71)

theorem aux_le_lem_3292 (hres : AuxNs5746.{u}) (n : ℕ)
    (L : AuxNs588.{u}) (h_step_45126 : SheafListStruct hres n L) :
    AuxNs3821 (fun d => d ≤ n) fun j => (auxDef_8794 hres).auxDef_9332 L j := by
  refine ⟨?_⟩
  intro T hdim hO hft h_step_35767 E₁ E₂ E₁' E₂' D h_step_13291 h_step_41067 hV1 hV2
  have h_step_1900 : E₁.length < (E₁ ++ D :: E₂).length := by simp
  have h_step_20847 : E₁'.length < (E₁' ++ D :: E₂').length := by simp
  have h_step_29053 : (E₁' ++ D :: E₂').get ⟨E₁'.length, h_step_20847⟩
      = (E₁ ++ D :: E₂).get ⟨E₁.length, h_step_1900⟩ := by
    rw [eq_of_scheme_sheaf_lem_74, eq_of_scheme_sheaf_lem_74]
  have hbe : AuxNs6492.AuxNs1775 ((E₁ ++ D :: E₂).eraseIdx E₁.length)
      ((E₁' ++ D :: E₂').eraseIdx E₁'.length) := by
    rw [eq_of_scheme_sheaf_lem_57, eq_of_scheme_sheaf_lem_57]
    exact h_step_13291.aux_lem_317 h_step_41067
  have h_step_7688 := h_step_45126.h_step_7527 (T.aux_sym_5079 (E₁' ++ D :: E₂')) hV2
    hdim hO h_step_35767 (E₁' ++ D :: E₂') (E₁ ++ D :: E₂) E₁'.length h_step_20847 E₁.length h_step_1900
    h_step_29053 hbe hV2 hV1
  exact of_scheme_lem_493 _ _ h_step_7688

end aux_sym_694

end AuxNs6572

end
