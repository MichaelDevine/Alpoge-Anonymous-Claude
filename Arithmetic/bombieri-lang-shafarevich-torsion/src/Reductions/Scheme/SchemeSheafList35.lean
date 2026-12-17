import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafList46
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace AuxStruct155

private noncomputable def schemeDef_122 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t₁ t₂ : AuxStruct155 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (s.auxDef_279 t₁).obj i ≅ (s.auxDef_279 t₂).obj i :=
  eqToIso (eq_of_scheme_lem_336 s t₁ hj hij) ≪≫ e j hjl ≪≫
    (eqToIso (eq_of_scheme_lem_336 s t₂ hj hij)).symm

private theorem of_scheme_lem_342 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t₁ t₂ : AuxStruct155 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (schemeDef_122 s t₁ t₂ e j i hij hj hjl).hom =
      eqToHom (eq_of_scheme_lem_336 s t₁ hj hij) ≫ (e j hjl).hom ≫
        eqToHom (eq_of_scheme_lem_336 s t₂ hj hij).symm := rfl

private theorem eq_of_scheme_lem_26 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t₁ t₂ : AuxStruct155 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j j' i : ℕ) (h : j = j')
    (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hij' : i = s.length + j') (hj' : 0 < j') (h_step_33745 : j' ≤ t₁.length) :
    schemeDef_122 s t₁ t₂ e j i hij hj hjl = schemeDef_122 s t₁ t₂ e j' i hij' hj' h_step_33745 := by
  subst h
  rfl

private noncomputable def schemeDef_207 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t₁ t₂ : AuxStruct155 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (hi : i ≤ s.length + t₁.length) :
    (s.auxDef_279 t₁).obj i ≅ (s.auxDef_279 t₂).obj i :=
  if h : i ≤ s.length then
    eqToIso ((aux_eq_lem_461 s t₁ h).trans (aux_eq_lem_461 s t₂ h).symm)
  else
    schemeDef_122 s t₁ t₂ e (i - s.length) i (by omega) (by omega) (by omega)

private theorem of_scheme_lem_474 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t₁ t₂ : AuxStruct155 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (h : i ≤ s.length) (hi : i ≤ s.length + t₁.length) :
    (schemeDef_207 s t₁ t₂ e i hi).hom =
      eqToHom ((aux_eq_lem_461 s t₁ h).trans (aux_eq_lem_461 s t₂ h).symm) := by
  unfold schemeDef_207
  simp only [dif_pos h, eqToIso.hom]

private theorem eq_of_scheme_lem_58 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t₁ t₂ : AuxStruct155 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i j : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hi : i ≤ s.length + t₁.length) :
    schemeDef_207 s t₁ t₂ e i hi = schemeDef_122 s t₁ t₂ e j i hij hj hjl := by
  have aux_sym_8036 : ¬ i ≤ s.length := by omega
  unfold schemeDef_207
  rw [dif_neg aux_sym_8036]
  exact eq_of_scheme_lem_26 s t₁ t₂ e (i - s.length) j i (by omega) (by omega) (by omega)
    (by omega) hij hj hjl

theorem of_scheme_comap_lem_5 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t₁ t₂ : AuxStruct155 (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (aux_sym_6647 : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (aux_sym_5060 : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (h_step_12407 : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.auxDef_279 t₁).auxDef_203.AuxNs202 (s.auxDef_279 t₂).auxDef_203 := by
  have h_step_55107 : (s.auxDef_279 t₁).length = (s.auxDef_279 t₂).length := by
    rw [aux_lem_27339, aux_lem_27339, hlen]
  refine of_scheme_comap_lem_7 (s.auxDef_279 t₁) (s.auxDef_279 t₂) h_step_55107
    (fun i hi => schemeDef_207 s t₁ t₂ e i (hi.trans_eq (aux_lem_27339 s t₁))) ?_ ?_ ?_
  · simp only [of_scheme_lem_474 s t₁ t₂ e 0 (Nat.zero_le s.length), aux_eq_lem_4964,
      eqToHom_trans_assoc]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (aux_lem_27339 s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · have h1 : i + 1 ≤ s.length := by omega
      simp only [of_scheme_lem_474 s t₁ t₂        e (i + 1) h1, of_scheme_lem_474 s t₁ t₂ e i hlt.le,
        aux_lem_2166 s t₂ hlt, aux_lem_2166       s t₁ hlt,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · subst heq
      have h_step_53248 : 0 < t₁.length := by omega
      have h_step_9762 : 1 ≤ t₁.length := by omega
      have hm0 : (e 1 h_step_9762).hom ≫ t₂.map 0 = t₁.map 0 ≫ (e 0 (Nat.zero_le _)).hom :=
        aux_sym_5060 0 h_step_53248
      simp only [eq_of_scheme_lem_58 s t₁ t₂ e (s.length + 1) 1 rfl Nat.one_pos h_step_9762, of_scheme_lem_342,
        of_scheme_lem_474 s t₁ t₂ e s.length le_rfl, aux_lem_3199,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hm0, reassoc_of% aux_sym_6647]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have h_step_16832 : i - s.length < t₁.length := by omega
      simp only [eq_of_scheme_lem_58 s t₁ t₂ e (i    + 1) (i - s.length + 1) (by omega) (by omega) (by omega),
        eq_of_scheme_lem_58 s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, of_scheme_lem_342,
        aux_lem_32554 s t₂ hgt, aux_lem_32554        s t₁ hgt,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (aux_sym_5060 (i - s.length) h_step_16832)]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (aux_lem_27339 s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · simp only [of_scheme_lem_474 s t₁ t₂ e i hlt.le, comap_eq_lem_34 s t₂ hlt,
        comap_eq_lem_34 s t₁ hlt, ← Scheme.IdealSheafData.comap_comp, eqToHom_trans]
    · subst heq
      have h_step_53248 : 0 < t₁.length := by omega
      have hz2 : t₁.isoZero.inv ≫ (e 0 (Nat.zero_le _)).hom = t₂.isoZero.inv := by
        rw [Iso.inv_comp_eq, ← aux_sym_6647, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp only [of_scheme_lem_474 s t₁ t₂ e s.length le_rfl, comap_lem_33,
        ← Scheme.IdealSheafData.comap_comp, eqToHom_trans_assoc]
      rw [← h_step_12407 0 h_step_53248]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, hz2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have h_step_16832 : i - s.length < t₁.length := by omega
      simp only [eq_of_scheme_lem_58 s t₁ t₂ e i (i  - s.length) (by omega) hj1 hj2, of_scheme_lem_342,
        comap_lem_29 s t₂ hgt, comap_lem_29        s t₁ hgt,
        ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← h_step_12407 (i - s.length) h_step_16832]
      simp only [← Scheme.IdealSheafData.comap_comp]

theorem of_scheme_lem_79 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t₁ t₂ : AuxStruct155 (s.obj s.length)) (h : t₁.auxDef_203.AuxNs202 t₂.auxDef_203) :
    (s.auxDef_279 t₁).auxDef_203.AuxNs202 (s.auxDef_279 t₂).auxDef_203 := by
  obtain ⟨hlen, e, aux_sym_6647, aux_sym_5060, h_step_12407⟩ := h
  have aux_sym_2961 : t₁.auxDef_203.length = t₁.length := aux_eq_lem_6695 t₁
  have aux_sym_7560 : t₂.auxDef_203.length = t₂.length := aux_eq_lem_6695 t₂
  refine of_scheme_comap_lem_5 s t₁ t₂ (by omega) (fun i hi => e i (by omega)) ?_ ?_ ?_
  · rw [← aux_eq_lem_10791 t₂, ← aux_eq_lem_10791 t₁]
    exact aux_sym_6647
  · intro i hi
    rw [← aux_eq_lem_15066 t₂ i, ← aux_eq_lem_15066 t₁ i]
    exact aux_sym_5060 i (by omega)
  · intro i hi
    rw [← aux_eq_lem_7835 t₂ i, ← aux_eq_lem_7835 t₁ i]
    exact h_step_12407 i (by omega)

end AuxStruct155

namespace AuxNs3839

theorem of_scheme_lem_79 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : AuxNs3839 p I m E)
    (T₁ T₂ : AuxNs3839 (S.proj S.length ≫ p) (S.ideal S.length) m (S.boundary S.length))
    (hinv : SchemeSheafListStruct6.{u})
    (h : T₁.auxDef_2183.toAuxStruct71.AuxNs202 T₂.auxDef_2183.toAuxStruct71) :
    ((S.auxDef_279 T₁ hinv).auxDef_2183.toAuxStruct71).AuxNs202
      ((S.auxDef_279 T₂ hinv).auxDef_2183.toAuxStruct71) := by
  rw [aux_eq_lem_1731, aux_eq_lem_1731] at h
  have key := AuxStruct155.of_scheme_lem_79 S.toAuxStruct155 T₁.toAuxStruct155
    T₂.toAuxStruct155 h
  rw [aux_eq_lem_1731, aux_eq_lem_1731, aux_eq_lem_3438,
    aux_eq_lem_3438]
  exact key

end AuxNs3839

end AuxNs6572
