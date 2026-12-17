import Mathlib
import Reductions.Scheme.SchemeSheafComapEq3
import Reductions.Scheme.SchemeSheafIdealIff
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOption
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def schemeSheafDef_80 : Prop :=
  ∀ (X : Scheme.{u}) (D : X.IdealSheafData), AuxNs5008 D →
    ∀ C ∈ irreducibleComponents (X : Type u), ¬ C ⊆ (D.support : Set (X : Type u))

theorem aux_lem_22218 : schemeSheafDef_80.{u} :=
  fun _ _ hD _ hC => hD.subset_of_scheme_sheaf_lem_24 hC

theorem comap_of_scheme_sheaf_lem_44 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : AuxNs2963 I) : AuxNs2963 (I.comap f.hom) :=
  SchemeSheafNs16.comap_of_scheme_sheaf_lem_107 f I h

private theorem aux_lem_32939 {α : Type u} [TopologicalSpace α] {T U : Set α}
    (hT : IsPreirreducible T) (hU : IsOpen U) : IsPreirreducible (T ∩ U) := by
  intro V W hV hW h_step_30291 h_step_19053
  obtain ⟨a, h_step_45570, h_step_34449⟩ := h_step_30291
  obtain ⟨b, h_step_39191, h_step_55926⟩ := h_step_19053
  obtain ⟨x, h_step_14262, hx1, hx2⟩ :=
    hT (V ∩ U) (W ∩ U) (hV.inter hU) (hW.inter hU)
      ⟨a, h_step_45570.1, h_step_34449, h_step_45570.2⟩ ⟨b, h_step_39191.1, h_step_55926, h_step_39191.2⟩
  exact ⟨x, ⟨h_step_14262, hx1.2⟩, hx1.1, hx2.1⟩

private theorem aux_lem_26852 {α : Type u} [TopologicalSpace α] {U V : Set α}
    (hVU : V ⊆ U) (hV : IsPreirreducible V) :
    IsPreirreducible ((Subtype.val : U → α) ⁻¹' V) := by
  intro O₁ O₂ h_step_26234 h_step_28282 h₁ h₂
  obtain ⟨G₁, hG₁, rfl⟩ := isOpen_induced_iff.mp h_step_26234
  obtain ⟨G₂, hG₂, rfl⟩ := isOpen_induced_iff.mp h_step_28282
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨x, hxV, hx1, hx2⟩ := hV G₁ G₂ hG₁ hG₂ ⟨a.1, ha.1, ha.2⟩ ⟨b.1, hb.1, hb.2⟩
  exact ⟨⟨x, hVU hxV⟩, hxV, hx1, hx2⟩

private theorem mem_of_continuous_lem_3 {α : Type u} {β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (Uc : Set β) (hUc : IsOpen Uc)
    (g : ↥Uc → α) (aux_sym_8786 : Continuous g) (hgf : ∀ y, f (g y) = (y : β))
    (hgs : ∀ x, f x ∈ Uc → ∃ y, g y = x)
    (C : Set α) (hC : C ∈ irreducibleComponents α) (x₀ : α) (hx₀ : x₀ ∈ C) (h_step_17379 : f x₀ ∈ Uc)
    (K : Set β) (hK : IsClosed K) (hCK : C ⊆ f ⁻¹' K) :
    ∃ T ∈ irreducibleComponents β, T ⊆ K := by
  have h_step_40295 : IsIrreducible C := hC.1
  have h_step_7434 : IsOpen (f ⁻¹' Uc) := hUc.preimage hf
  have h_step_19053 : (C ∩ f ⁻¹' Uc).Nonempty := ⟨x₀, hx₀, h_step_17379⟩
  have h_step_23898 : IsIrreducible (C ∩ f ⁻¹' Uc) :=
    ⟨h_step_19053, aux_lem_32939 h_step_40295.2 h_step_7434⟩
  have h_step_5393 : IsIrreducible (f '' (C ∩ f ⁻¹' Uc)) := h_step_23898.image f hf.continuousOn
  obtain ⟨T, hT, h_step_50408⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ h_step_5393
  have h_step_4537 : IsIrreducible T := hT.1
  have h_step_50149 : f x₀ ∈ T := h_step_50408 ⟨x₀, ⟨hx₀, h_step_17379⟩, rfl⟩
  have h_step_50788 : (T ∩ Uc).Nonempty := ⟨f x₀, h_step_50149, h_step_17379⟩
  have h_step_40751 : IsIrreducible (T ∩ Uc) := ⟨h_step_50788, aux_lem_32939 h_step_4537.2 hUc⟩
  have hpre : IsIrreducible ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) :=
    ⟨⟨⟨f x₀, h_step_17379⟩, h_step_50149, h_step_17379⟩, aux_lem_26852 (fun y hy => hy.2) h_step_40751.2⟩
  have h_step_46993 : f ⁻¹' (T ∩ Uc) = g '' ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hgs x hx.2
      refine ⟨y, ?_, hy⟩
      have h3 : f (g y) = (y : β) := hgf y
      rw [hy] at h3
      show (y : β) ∈ T ∩ Uc
      rw [← h3]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      show f (g y) ∈ T ∩ Uc
      rw [hgf y]
      exact hy
  have h_step_3761 : IsIrreducible (f ⁻¹' (T ∩ Uc)) := by
    rw [h_step_46993]
    exact hpre.image g aux_sym_8786.continuousOn
  have hWV : C ∩ f ⁻¹' Uc ⊆ f ⁻¹' (T ∩ Uc) := fun x hx => ⟨h_step_50408 ⟨x, hx, rfl⟩, hx.2⟩
  have h_step_42087 : C ⊆ closure (C ∩ f ⁻¹' Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen h_step_40295.2 h_step_7434 h_step_19053
  have h_step_9551 : f ⁻¹' (T ∩ Uc) ⊆ C :=
    subset_closure.trans (hC.2 h_step_3761.closure (h_step_42087.trans (closure_mono hWV)))
  have hVW : f ⁻¹' (T ∩ Uc) ⊆ C ∩ f ⁻¹' Uc := fun x hx => ⟨h_step_9551 hx, hx.2⟩
  have h_step_16360 : T ∩ Uc ⊆ K := by
    intro y hy
    have hx : g ⟨y, hy.2⟩ ∈ C ∩ f ⁻¹' Uc := by
      refine hVW ?_
      show f (g ⟨y, hy.2⟩) ∈ T ∩ Uc
      rw [hgf ⟨y, hy.2⟩]
      exact hy
    have h5 : f (g ⟨y, hy.2⟩) ∈ K := hCK hx.1
    rw [hgf ⟨y, hy.2⟩] at h5
    exact h5
  refine ⟨T, hT, ?_⟩
  have hd : T ⊆ closure (T ∩ Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen h_step_4537.2 hUc h_step_50788
  exact hd.trans (closure_minimal h_step_16360 hK)

private theorem comap_eq_of_scheme_sheaf_lem_209 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = ⇑f.base ⁻¹' (I.support : Set ↥Y) := by
  ext x
  simp [Scheme.IdealSheafData.support_comap]

private theorem continuous_eq_of_scheme_sheaf_lem {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (hπ : AuxNs5124 π Z) :
    ∃ g : ↥(((Z.support : Set ↥X))ᶜ) → ↥X', Continuous g ∧
      (∀ y, ⇑π.base (g y) = (y : ↥X)) ∧
      (∀ x : ↥X', ⇑π.base x ∈ ((Z.support : Set ↥X))ᶜ → ∃ y, g y = x) := by
  have := aux_lem_20851 X X' π Z hπ
  have h_step_23006 : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥B), f.hom.base (f.inv.base z) = z := by
    intro A B f z
    simp
  have h_step_1116 : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥A), f.inv.base (f.hom.base z) = z := by
    intro A B f z
    simp
  let e := asIso (π ∣_ Z.support.compl)
  have hmem : ∀ y : ↥(((Z.support : Set ↥X))ᶜ), (y : ↥X) ∈ Z.support.compl := fun y => y.2
  have hcont : Continuous (⇑e.inv.base) := e.inv.continuous
  refine ⟨fun y => (e.inv.base ⟨(y : ↥X), hmem y⟩).1, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp
      (hcont.comp (continuous_subtype_val.subtype_mk hmem))
  · intro y
    have h1 : e.hom.base (e.inv.base ⟨(y : ↥X), hmem y⟩) = ⟨(y : ↥X), hmem y⟩ :=
      h_step_23006 _ _ e _
    have h2 := morphismRestrict_base_coe π Z.support.compl (e.inv.base ⟨(y : ↥X), hmem y⟩)
    show ⇑π.base (e.inv.base ⟨(y : ↥X), hmem y⟩).1 = (y : ↥X)
    rw [← h2]
    exact congrArg Subtype.val h1
  · intro x hx
    have hx' : x ∈ π ⁻¹ᵁ Z.support.compl := hx
    refine ⟨⟨⇑π.base x, hx⟩, ?_⟩
    have hb : e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme)
        = ⟨⇑π.base x, hmem ⟨⇑π.base x, hx⟩⟩ :=
      Subtype.ext (morphismRestrict_base_coe π Z.support.compl ⟨x, hx'⟩)
    have hc : e.inv.base (e.hom.base (⟨x, hx'⟩ : ↥(π ⁻¹ᵁ Z.support.compl).toScheme))
        = ⟨x, hx'⟩ := h_step_1116 _ _ e _
    rw [hb] at hc
    exact congrArg Subtype.val hc

theorem of_scheme_sheaf_lem_279 (h_step_47782 : schemeSheafDef_80.{u})
    {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData) (hπ : AuxNs5124 π Z) (m : ℕ)
    (I : X.IdealSheafData) (I' : X'.IdealSheafData)
    (aux_sym_6778 : (Z.comap π) ^ m * I' = I.comap π)
    (hI : AuxNs2963 I) : AuxNs2963 I' := by
  rw [iff_of_scheme_sheaf_lem] at hI ⊢
  intro C hC hsub
  have h_step_45345 : C ⊆ ((I.comap π).support : Set ↥X') := by
    intro x hx
    have h1 : sheafIdealDef I' x ≠ ⊤ := (iff_of_sheaf_lem_13 I' x).mp (hsub hx)
    refine (iff_of_sheaf_lem_13 (I.comap π) x).mpr ?_
    rw [← aux_sym_6778, eq_of_sheaf_lem_50]
    intro hcon
    have hle : sheafIdealDef ((Z.comap π) ^ m) x * sheafIdealDef I' x ≤ sheafIdealDef I' x :=
      le_trans Ideal.mul_le_inf inf_le_right
    rw [hcon] at hle
    exact h1 (top_le_iff.mp hle)
  obtain ⟨x₀, h_step_4812, h_step_20302⟩ := Set.not_subset.mp (h_step_47782 X' (Z.comap π) hπ.1 C hC)
  have h_step_17379 : ⇑π.base x₀ ∈ ((Z.support : Set ↥X))ᶜ := by
    intro hmem
    refine h_step_20302 ?_
    rw [comap_eq_of_scheme_sheaf_lem_209 π Z]
    exact hmem
  have hCK : C ⊆ ⇑π.base ⁻¹' ((I.support : Set ↥X)) := by
    rw [← comap_eq_of_scheme_sheaf_lem_209 π I]
    exact h_step_45345
  obtain ⟨g, aux_sym_8786, hgf, hgs⟩ := continuous_eq_of_scheme_sheaf_lem π Z hπ
  obtain ⟨T, h_step_15410, hTK⟩ :=
    mem_of_continuous_lem_3 (⇑π.base) π.continuous (((Z.support : Set ↥X))ᶜ)
      (Z.support.2.isOpen_compl) g aux_sym_8786 hgf hgs C hC x₀ h_step_4812 h_step_17379
      ((I.support : Set ↥X)) I.support.2 hCK
  exact hI T h_step_15410 hTK

namespace AuxNs4161

theorem aux_lem_5704 (h_step_47782 : schemeSheafDef_80.{u})
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (s : T.AuxNs274) :
    ∀ t : ℕ, t ≤ s.toAuxStruct71.length → AuxNs2963 (s.ideal t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [s.aux_sym_3230]
    exact comap_of_scheme_sheaf_lem_44 s.toAuxStruct71.isoZero T.ideal hT.fld_1223
  | succ n ih =>
    intro hn
    have hlt : n < s.toAuxStruct71.length := hn
    refine of_scheme_sheaf_lem_279 h_step_47782 (s.toAuxStruct71.aux_sym_1013 n)
      (s.toAuxStruct71.center n) (s.toAuxStruct71.aux_lem_28122 n hlt) T.mult
      (s.ideal n) (s.ideal (n + 1)) ?_ (ih (Nat.le_of_lt hlt))
    have he : schemeSheafComapDef_21 (s.toAuxStruct71.aux_sym_1013 n) (s.toAuxStruct71.center n)
        = (s.toAuxStruct71.center n).comap (s.toAuxStruct71.aux_sym_1013 n) := s.comap_eq_lem_22 n
    rw [← he]
    exact s.fld_2193 n hlt

theorem aux_lem_9670 (h_step_47782 : schemeSheafDef_80.{u})
    {T : AuxNs6492.{u}} (hT : T.AuxNs91) (s : T.AuxNs274) :
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140 := by
  intro i hi W hW hsub
  have hlt : i < s.toAuxStruct71.length := hi
  have hnz := aux_lem_5704 h_step_47782 hT s i (Nat.le_of_lt hlt)
  rw [iff_of_scheme_sheaf_lem] at hnz
  refine hnz W hW (hsub.trans ?_)
  intro x hx
  have h2 : x ∈ aux_sym_2398 (s.ideal i) T.mult := s.fld_1330 i hlt hx
  exact (iff_of_sheaf_lem_5 (s.ideal i) x).mp
    (subset_of_sheaf_lem_2 (s.ideal i) hT.one_le_mult h2)

end AuxNs4161

end AuxNs6572

end
