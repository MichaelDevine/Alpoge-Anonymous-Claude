import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SuppSchemeEq
import Reductions.SchemesCurves.SchemesCurvesNs936PrimeIffScheme
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

def IsIdealSuppSchemeMemPred : Prop :=
  ∀ (X : Scheme.{u}) (D : X.IdealSheafData), SchemesCurvesNs714 D →
    ∀ C ∈ irreducibleComponents (X : Type u), ¬ C ⊆ (D.support : Set (X : Type u))

theorem ideal_scheme_eq_lem_54 : IsIdealSuppSchemeMemPred.{u} :=
  fun _ _ hD _ hC => hD.supp_subset_of_ideal_scheme_lem_26 hC

theorem schemes_curves_prop_of_ideal_scheme_lem_230 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : SchemesCurvesNs420 I) : SchemesCurvesNs420 (I.comap f.hom) :=
  SchemesCurvesNs372.schemes_curves_prop_of_ideal_scheme_lem_560 f I h

private theorem schemes_curves_prop_lem_1662 {α : Type u} [TopologicalSpace α] {T U : Set α}
    (hT : IsPreirreducible T) (hU : IsOpen U) : IsPreirreducible (T ∩ U) := by
  intro V W hV hW h_nonempty_hyp_18 h_nonempty_hyp_16
  obtain ⟨a, h_step_hyp_51448, h_subset_hyp_164⟩ := h_nonempty_hyp_18
  obtain ⟨b, h_step_hyp_44358, h_step_hyp_63144⟩ := h_nonempty_hyp_16
  obtain ⟨x, h_step_hyp_16180, hx1, hx2⟩ :=
    hT (V ∩ U) (W ∩ U) (hV.inter hU) (hW.inter hU)
      ⟨a, h_step_hyp_51448.1, h_subset_hyp_164, h_step_hyp_51448.2⟩ ⟨b, h_step_hyp_44358.1, h_step_hyp_63144, h_step_hyp_44358.2⟩
  exact ⟨x, ⟨h_step_hyp_16180, hx1.2⟩, hx1.1, hx2.1⟩

private theorem schemes_curves_prop_lem_1330 {α : Type u} [TopologicalSpace α] {U V : Set α}
    (hVU : V ⊆ U) (hV : IsPreirreducible V) :
    IsPreirreducible ((Subtype.val : U → α) ⁻¹' V) := by
  intro O₁ O₂ h_step_hyp_29690 h_step_hyp_32062 h₁ h₂
  obtain ⟨G₁, hG₁, rfl⟩ := isOpen_induced_iff.mp h_step_hyp_29690
  obtain ⟨G₂, hG₂, rfl⟩ := isOpen_induced_iff.mp h_step_hyp_32062
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨x, hxV, hx1, hx2⟩ := hV G₁ G₂ hG₁ hG₂ ⟨a.1, ha.1, ha.2⟩ ⟨b.1, hb.1, hb.2⟩
  exact ⟨⟨x, hVU hxV⟩, hxV, hx1, hx2⟩

private theorem schemes_curves_exists_of_cont_closed_lem {α : Type u} {β : Type u}
    [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (hf : Continuous f) (Uc : Set β) (hUc : IsOpen Uc)
    (g : ↥Uc → α) (matrix_linear_mem_lem_2216 : Continuous g) (hgf : ∀ y, f (g y) = (y : β))
    (hgs : ∀ x, f x ∈ Uc → ∃ y, g y = x)
    (C : Set α) (hC : C ∈ irreducibleComponents α) (x₀ : α) (hx₀ : x₀ ∈ C) (h_mem_hyp_1422 : f x₀ ∈ Uc)
    (K : Set β) (hK : IsClosed K) (hCK : C ⊆ f ⁻¹' K) :
    ∃ T ∈ irreducibleComponents β, T ⊆ K := by
  have h_step_hyp_45642 : IsIrreducible C := hC.1
  have h_step_hyp_8444 : IsOpen (f ⁻¹' Uc) := hUc.preimage hf
  have h_nonempty_hyp_16 : (C ∩ f ⁻¹' Uc).Nonempty := ⟨x₀, hx₀, h_mem_hyp_1422⟩
  have h_irred_hyp_48 : IsIrreducible (C ∩ f ⁻¹' Uc) :=
    ⟨h_nonempty_hyp_16, schemes_curves_prop_lem_1662 h_step_hyp_45642.2 h_step_hyp_8444⟩
  have h_irred_hyp_14 : IsIrreducible (f '' (C ∩ f ⁻¹' Uc)) := h_irred_hyp_48.image f hf.continuousOn
  obtain ⟨T, hT, h_ideal_mem_hyp_60⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ h_irred_hyp_14
  have h_irred_hyp_10 : IsIrreducible T := hT.1
  have h_mem_hyp_3898 : f x₀ ∈ T := h_ideal_mem_hyp_60 ⟨x₀, ⟨hx₀, h_mem_hyp_1422⟩, rfl⟩
  have h_nonempty_hyp_44 : (T ∩ Uc).Nonempty := ⟨f x₀, h_mem_hyp_3898, h_mem_hyp_1422⟩
  have h_irred_hyp_70 : IsIrreducible (T ∩ Uc) := ⟨h_nonempty_hyp_44, schemes_curves_prop_lem_1662 h_irred_hyp_10.2 hUc⟩
  have hpre : IsIrreducible ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) :=
    ⟨⟨⟨f x₀, h_mem_hyp_1422⟩, h_mem_hyp_3898, h_mem_hyp_1422⟩, schemes_curves_prop_lem_1330 (fun y hy => hy.2) h_irred_hyp_70.2⟩
  have h_step_hyp_53082 : f ⁻¹' (T ∩ Uc) = g '' ((Subtype.val : ↥Uc → β) ⁻¹' (T ∩ Uc)) := by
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
  have h_irred_hyp_8 : IsIrreducible (f ⁻¹' (T ∩ Uc)) := by
    rw [h_step_hyp_53082]
    exact hpre.image g matrix_linear_mem_lem_2216.continuousOn
  have hWV : C ∩ f ⁻¹' Uc ⊆ f ⁻¹' (T ∩ Uc) := fun x hx => ⟨h_ideal_mem_hyp_60 ⟨x, hx, rfl⟩, hx.2⟩
  have h_subset_hyp_198 : C ⊆ closure (C ∩ f ⁻¹' Uc) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen h_step_hyp_45642.2 h_step_hyp_8444 h_nonempty_hyp_16
  have h_step_hyp_10878 : f ⁻¹' (T ∩ Uc) ⊆ C :=
    subset_closure.trans (hC.2 h_irred_hyp_8.closure (h_subset_hyp_198.trans (closure_mono hWV)))
  have hVW : f ⁻¹' (T ∩ Uc) ⊆ C ∩ f ⁻¹' Uc := fun x hx => ⟨h_step_hyp_10878 hx, hx.2⟩
  have h_subset_hyp_92 : T ∩ Uc ⊆ K := by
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
    subset_closure_inter_of_isPreirreducible_of_isOpen h_irred_hyp_10.2 hUc h_nonempty_hyp_44
  exact hd.trans (closure_minimal h_subset_hyp_92 hK)

private theorem supp_eq_of_ideal_scheme_lem_40 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ((I.comap f).support : Set ↥X) = ⇑f.base ⁻¹' (I.support : Set ↥Y) := by
  ext x
  simp [Scheme.IdealSheafData.support_comap]

private theorem cont_supp_exists_of_ideal_scheme_lem {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (hπ : SchemesCurvesNs742 π Z) :
    ∃ g : ↥(((Z.support : Set ↥X))ᶜ) → ↥X', Continuous g ∧
      (∀ y, ⇑π.base (g y) = (y : ↥X)) ∧
      (∀ x : ↥X', ⇑π.base x ∈ ((Z.support : Set ↥X))ᶜ → ∃ y, g y = x) := by
  have := schemes_curves_eq_lem_2566 X X' π Z hπ
  have h_step_hyp_26020 : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥B), f.hom.base (f.inv.base z) = z := by
    intro A B f z
    simp
  have h_step_hyp_1314 : ∀ (A B : Scheme.{u}) (f : A ≅ B) (z : ↥A), f.inv.base (f.hom.base z) = z := by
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
      h_step_hyp_26020 _ _ e _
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
        = ⟨x, hx'⟩ := h_step_hyp_1314 _ _ e _
    rw [hb] at hc
    exact congrArg Subtype.val hc

theorem schemes_curves_prop_of_ideal_scheme_lem_534 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u})
    {X X' : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData) (hπ : SchemesCurvesNs742 π Z) (m : ℕ)
    (I : X.IdealSheafData) (I' : X'.IdealSheafData)
    (matrix_linear_mem_lem_1702 : (Z.comap π) ^ m * I' = I.comap π)
    (hI : SchemesCurvesNs420 I) : SchemesCurvesNs420 I' := by
  rw [supp_iff_of_ideal_scheme_lem] at hI ⊢
  intro C hC hsub
  have h_step_hyp_51202 : C ⊆ ((I.comap π).support : Set ↥X') := by
    intro x hx
    have h1 : IsIdealPrimeAbsExistsPred4 I' x ≠ ⊤ := (supp_iff_of_ideal_lem_14 I' x).mp (hsub hx)
    refine (supp_iff_of_ideal_lem_14 (I.comap π) x).mpr ?_
    rw [← matrix_linear_mem_lem_1702, schemes_curves_eq_of_ideal_lem_438]
    intro hcon
    have hle : IsIdealPrimeAbsExistsPred4 ((Z.comap π) ^ m) x * IsIdealPrimeAbsExistsPred4 I' x ≤ IsIdealPrimeAbsExistsPred4 I' x :=
      le_trans Ideal.mul_le_inf inf_le_right
    rw [hcon] at hle
    exact h1 (top_le_iff.mp hle)
  obtain ⟨x₀, h_step_hyp_5478, h_step_hyp_22924⟩ := Set.not_subset.mp (h_step_hyp_53988 X' (Z.comap π) hπ.1 C hC)
  have h_mem_hyp_1422 : ⇑π.base x₀ ∈ ((Z.support : Set ↥X))ᶜ := by
    intro hmem
    refine h_step_hyp_22924 ?_
    rw [supp_eq_of_ideal_scheme_lem_40 π Z]
    exact hmem
  have hCK : C ⊆ ⇑π.base ⁻¹' ((I.support : Set ↥X)) := by
    rw [← supp_eq_of_ideal_scheme_lem_40 π I]
    exact h_step_hyp_51202
  obtain ⟨g, matrix_linear_mem_lem_2216, hgf, hgs⟩ := cont_supp_exists_of_ideal_scheme_lem π Z hπ
  obtain ⟨T, h_step_hyp_17470, hTK⟩ :=
    schemes_curves_exists_of_cont_closed_lem (⇑π.base) π.continuous (((Z.support : Set ↥X))ᶜ)
      (Z.support.2.isOpen_compl) g matrix_linear_mem_lem_2216 hgf hgs C hC x₀ h_step_hyp_5478 h_mem_hyp_1422
      ((I.support : Set ↥X)) I.support.2 hCK
  exact hI T h_step_hyp_17470 hTK

namespace SchemesCurvesNs590

theorem schemes_curves_le_lem_90 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u})
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) :
    ∀ t : ℕ, t ≤ s.toSchemesCurvesNs174.length → SchemesCurvesNs420 (s.ideal t) := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48]
    exact schemes_curves_prop_of_ideal_scheme_lem_230 s.toSchemesCurvesNs174.isoZero T.ideal hT.val_fld_2740
  | succ n ih =>
    intro hn
    have hlt : n < s.toSchemesCurvesNs174.length := hn
    refine schemes_curves_prop_of_ideal_scheme_lem_534 h_step_hyp_53988 (s.toSchemesCurvesNs174.schemesCurvesDef_78 n)
      (s.toSchemesCurvesNs174.center n) (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 n hlt) T.mult
      (s.ideal n) (s.ideal (n + 1)) ?_ (ih (Nat.le_of_lt hlt))
    have he : idealIdealSchemeDef_24 (s.toSchemesCurvesNs174.schemesCurvesDef_78 n) (s.toSchemesCurvesNs174.center n)
        = (s.toSchemesCurvesNs174.center n).comap (s.toSchemesCurvesNs174.schemesCurvesDef_78 n) := s.ideal_eq_lem_180 n
    rw [← he]
    exact s.prop_fld_1732 n hlt

theorem schemes_curves_prop_lem_460 (h_step_hyp_53988 : IsIdealSuppSchemeMemPred.{u})
    {T : SchemesCurvesNs932.{u}} (hT : T.CoreArithmeticModelNs) (s : T.ArtinGaloisNs56) :
    (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 s).toSchemesCurvesNs430.IsSuppSchemeLtPred := by
  intro i hi W hW hsub
  have hlt : i < s.toSchemesCurvesNs174.length := hi
  have hnz := schemes_curves_le_lem_90 h_step_hyp_53988 hT s i (Nat.le_of_lt hlt)
  rw [supp_iff_of_ideal_scheme_lem] at hnz
  refine hnz W hW (hsub.trans ?_)
  intro x hx
  have h2 : x ∈ IsIdealAbsIdealIffPred2 (s.ideal i) T.mult := s.prop_fld_1038 i hlt hx
  exact (supp_iff_of_ideal_lem_2 (s.ideal i) x).mp
    (schemes_curves_subset_of_ideal_lem (s.ideal i) hT.one_le_mult h2)

end SchemesCurvesNs590

end SchemesCurvesNs936

end
