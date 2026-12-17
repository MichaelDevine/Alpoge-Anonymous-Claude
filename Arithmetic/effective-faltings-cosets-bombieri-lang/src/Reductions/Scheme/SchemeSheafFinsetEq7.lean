import Mathlib
import Reductions.Scheme.SchemeSheafSubmodule4
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafKaehlerEq
import Reductions.Scheme.SchemeSheafSubmoduleEq10
import Reductions.Scheme.SchemeSheafIdealDefs
import Reductions.Scheme.SchemeSheafDerivationMem2
import Reductions.Scheme.SchemeSheafSubmoduleMem4

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem comap_eq_of_scheme_sheaf_lem_179 {A B C : Scheme.{u}} (ι : A ⟶ B) (F G : B ⟶ C)
    (I J : C.IdealSheafData) (h : (I.comap F).comap ι = (J.comap G).comap ι) :
    I.comap (ι ≫ F) = J.comap (ι ≫ G) := by
  have hF : I.comap (ι ≫ F) = (I.comap F).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  have hG : J.comap (ι ≫ G) = (J.comap G).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hF, hG]
  exact h

private theorem comap_eq_of_scheme_sheaf_lem_208 {Y Z : Scheme.{u}} (J : Y.IdealSheafData)
    (U : Y.Opens) (g : Z ⟶ U.toScheme) : J.comap (g ≫ U.ι) = (schemeSheafComapDef_13 J U).comap g := by
  show J.comap (g ≫ U.ι) = (J.comap U.ι).comap g
  simp [Scheme.IdealSheafData.comap_comp]

private theorem comap_eq_of_scheme_sheaf_lem_116 {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    ∃ θ : (I.comap f).subscheme ⟶ I.subscheme,
      θ ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
  have h2 : Scheme.Hom.ker I.subschemeι ≤
      Scheme.Hom.ker ((I.comap f).subschemeι ≫ f) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.le_map_comap I f
  exact ⟨AlgebraicGeometry.IsClosedImmersion.lift I.subschemeι _ h2,
    AlgebraicGeometry.IsClosedImmersion.lift_fac I.subschemeι _ h2⟩

private theorem subset_of_scheme_lem_13 {T W Z S : Scheme.{u}} (h_step_55677 : T ⟶ W) (h_step_34858 : W ⟶ Z)
    (θ : T ⟶ S) (σ : S ⟶ Z) (hθ : θ ≫ σ = h_step_55677 ≫ h_step_34858) (h_step_48152 : Z.Opens)
    (hsub : Set.range ⇑h_step_34858.base ⊆ (h_step_48152 : Set ↥Z)) :
    Set.range ⇑θ.base ⊆ Set.range ⇑((σ ⁻¹ᵁ h_step_48152).ι).base := by
  rw [Scheme.Opens.range_ι]
  rintro z ⟨y, rfl⟩
  show σ.base (θ.base y) ∈ h_step_48152
  have hb : (θ ≫ σ).base y = (h_step_55677 ≫ h_step_34858).base y := by rw [hθ]
  have hb2 : σ.base (θ.base y) = h_step_34858.base (h_step_55677.base y) := hb
  rw [hb2]
  exact hsub ⟨h_step_55677.base y, rfl⟩

private theorem eq_of_scheme_lem_262 {T W Z S S' Q : Scheme.{u}}
    (h_step_55677 : T ⟶ W) (h_step_34858 : W ⟶ Z) (σ : S ⟶ Z) (j : S' ⟶ S) (θ : T ⟶ S) (δ : T ⟶ S')
    (F G : Z ⟶ Q) (hθ : θ ≫ σ = h_step_55677 ≫ h_step_34858) (hδ : δ ≫ j = θ)
    (heq : j ≫ σ ≫ F = j ≫ σ ≫ G) :
    h_step_55677 ≫ h_step_34858 ≫ F = h_step_55677 ≫ h_step_34858 ≫ G := by
  have h1 : h_step_55677 ≫ h_step_34858 ≫ F = δ ≫ j ≫ σ ≫ F := by
    rw [← Category.assoc h_step_55677 h_step_34858 F, ← hθ, ← hδ]
    simp only [Category.assoc]
  have h2 : h_step_55677 ≫ h_step_34858 ≫ G = δ ≫ j ≫ σ ≫ G := by
    rw [← Category.assoc h_step_55677 h_step_34858 G, ← hθ, ← hδ]
    simp only [Category.assoc]
  rw [h1, h2, heq]

theorem nonempty_of_scheme_sheaf_lem_2 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : AuxNs5816 k p A μ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (h_step_40047 : AuxNs918 p (H₁ :: N)) (h_step_28885 : AuxNs918 p (H₂ :: N))
    (hadm₁ : AuxNs4589 k p A μ H₁)
    (hadm₂ : AuxNs4589 k p A μ H₂)
    (pt : P) (aux_sym_2202 : pt ∈ aux_sym_2398 A μ) :
    Nonempty (SchemeSheafListStruct3 k p A μ N H₁ H₂ pt) := by
  obtain ⟨V, h_step_24819, h_step_48880, n, c₁, c₂, γ, j₀, hH₁, hH₂, h_step_8375, h_step_45433, h_step_21089, h_step_43505, aux_sym_8282, h_step_39825,
      _, h_step_13880⟩ :=
    local_ring_option_lt_of_sheaf_lem A hμ N H₁ H₂ h_step_40047 h_step_28885 hadm₁ hadm₂ pt aux_sym_2202
  have h_step_28284 : LocallyOfFiniteType (auxDef_5355 c₁ c₂ ≫ p) := inferInstance
  have h_step_13210 : IsLocallyNoetherian (schemeDef_159 c₁ c₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (f := auxDef_5355 c₁ c₂ ≫ p)
  have h_step_7931 : IsLocallyNoetherian
      ((sheafDef_2 k p A μ).comap (auxDef_5355 c₁ c₂)).subscheme := by
    have : LocallyOfFiniteType
        (((sheafDef_2 k p A μ).comap (auxDef_5355 c₁ c₂)).subschemeι ≫
          (auxDef_5355 c₁ c₂ ≫ p)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (f := ((sheafDef_2 k p A μ).comap (auxDef_5355 c₁ c₂)).subschemeι ≫
        (auxDef_5355 c₁ c₂ ≫ p))
  obtain ⟨h_step_43093, h_step_48152, h_step_39592, h_step_10145, _, h_step_5658, h_step_18068, h_step_24652⟩ :=
    finset_comap_eq_of_scheme_lem k p A hμ hinv h_step_24819 c₁ c₂ j₀
      (fun i hi => (aux_sym_8282 i hi).symm) pt h_step_48880
      ((iff_of_sheaf_lem_14 k p A μ h_step_24819 c₁ j₀).mp h_step_8375)
      ((iff_of_sheaf_lem_14 k p A μ h_step_24819 c₂ j₀).mp h_step_45433)
      h_step_21089 h_step_43505 (mem_of_sheaf_lem_2 k p A hμ aux_sym_2202)
  obtain ⟨aux_sym_7338, h_step_23455⟩ : ∃ aux_sym_7338 : (schemeDef_159 c₁ c₂).affineOpens,
      auxDef_4019 c₁ c₂ pt h_step_48880 h_step_43093 ∈ aux_sym_7338.1 := by
    have hx : auxDef_4019 c₁ c₂ pt h_step_48880 h_step_43093 ∈
        (⨆ U : (schemeDef_159 c₁ c₂).affineOpens, (U : (schemeDef_159 c₁ c₂).Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top (schemeDef_159 c₁ c₂)]
      trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U, hU⟩
  obtain ⟨g, h_step_2978, h_step_47503⟩ :=
    aux_sym_7338.2.exists_basicOpen_le (⟨auxDef_4019 c₁ c₂ pt h_step_48880 h_step_43093, h_step_39592⟩ : h_step_48152) h_step_23455
  have h_step_36484 : IsAffineOpen ((schemeDef_159 c₁ c₂).basicOpen g) :=
    ((schemeDef_159 c₁ c₂).affineBasicOpen g).2
  have h_step_53137 : AlgebraicGeometry.Etale
      (((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_5355 c₁ c₂) := inferInstance
  have h_step_48167 : AlgebraicGeometry.Etale
      (((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_2791 c₁ c₂) := inferInstance
  have h_step_41690 : AlgebraicGeometry.Smooth
      (((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_5355 c₁ c₂) := inferInstance
  have h_step_50362 : LocallyOfFiniteType
      ((((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_5355 c₁ c₂) ≫ p) := inferInstance
  have e1 : H₁.comap (auxDef_5355 c₁ c₂)
      = (c₁.finsetDef_119 {j₀}).comap (Limits.pullback.fst c₁.map c₂.map) :=
    (comap_eq_of_scheme_sheaf_lem_208 H₁ V (Limits.pullback.fst c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.fst c₁.map c₂.map)) hH₁)
  have e2 : H₂.comap (auxDef_2791 c₁ c₂)
      = (c₂.finsetDef_119 {j₀}).comap (Limits.pullback.snd c₁.map c₂.map) :=
    (comap_eq_of_scheme_sheaf_lem_208 H₂ V (Limits.pullback.snd c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.snd c₁.map c₂.map)) hH₂)
  have aux_sym_7858 : H₁.comap (auxDef_5355 c₁ c₂) = H₂.comap (auxDef_2791 c₁ c₂) :=
    e1.trans (h_step_18068.trans e2.symm)
  refine ⟨{ W := ((schemeDef_159 c₁ c₂).basicOpen g).toScheme
          , f₁ := ((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_5355 c₁ c₂
          , f₂ := ((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_2791 c₁ c₂
          , w := ⟨auxDef_4019 c₁ c₂ pt h_step_48880 h_step_43093, h_step_47503⟩
          , fld_2854 := h_step_36484
          , h_step_32706 := h_step_53137
          , h_step_18303 := h_step_48167
          , h_step_43053 := h_step_50362
          , fld_2644 := ?_
          , fld_2417 := ?_
          , comap_fld_4 := ?_
          , comap_fld_7 := ?_
          , comap_fld_8 := ?_
          , comp_p := ?_
          , h_step_55946 := ?_ }⟩
  · exact aux_eq_lem_5088 c₁ c₂ pt h_step_48880 h_step_43093
  · exact aux_eq_lem_16353 c₁ c₂ pt h_step_48880 h_step_43093
  · refine comap_eq_of_scheme_sheaf_lem_179 ((schemeDef_159 c₁ c₂).basicOpen g).ι (auxDef_5355 c₁ c₂)
      (auxDef_2791 c₁ c₂) A A ?_
    exact eq_of_scheme_sheaf_lem_190 _ _ ((schemeDef_159 c₁ c₂).basicOpen g)
      (fun y hy => h_step_10145 y (h_step_2978 hy))
  · refine comap_eq_of_scheme_sheaf_lem_179 ((schemeDef_159 c₁ c₂).basicOpen g).ι (auxDef_5355 c₁ c₂)
      (auxDef_2791 c₁ c₂) H₁ H₂ ?_
    exact congrArg (fun J : (schemeDef_159 c₁ c₂).IdealSheafData =>
      J.comap ((schemeDef_159 c₁ c₂).basicOpen g).ι) aux_sym_7858
  · intro J aux_sym_5952
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp aux_sym_5952
    have key : (N[i]'hi).comap (auxDef_5355 c₁ c₂) = (N[i]'hi).comap (auxDef_2791 c₁ c₂) := by
      obtain ⟨hnone, hsome⟩ := h_step_39825 i hi
      have h_step_2019 : (N[i]'hi).comap (auxDef_5355 c₁ c₂)
          = (schemeSheafComapDef_13 (N[i]'hi) V).comap (Limits.pullback.fst c₁.map c₂.map) :=
        comap_eq_of_scheme_sheaf_lem_208 _ V _
      have h_step_5850 : (N[i]'hi).comap (auxDef_2791 c₁ c₂)
          = (schemeSheafComapDef_13 (N[i]'hi) V).comap (Limits.pullback.snd c₁.map c₂.map) :=
        comap_eq_of_scheme_sheaf_lem_208 _ V _
      rw [h_step_2019, h_step_5850]
      cases hγ : γ i with
      | none =>
        rw [hnone hγ, Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]
      | some aux_sym_4775 =>
        have h_step_34372 : aux_sym_4775 ≠ j₀ := by
          intro h
          exact h_step_13880 i (by rw [hγ, h])
        have h_step_46687 : j₀ ∉ ({aux_sym_4775} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact fun h => h_step_34372 h.symm
        rw [hsome aux_sym_4775 hγ, comap_of_finset_lem_2 c₁ c₂ {aux_sym_4775}, h_step_24652 {aux_sym_4775} h_step_46687]
    refine comap_eq_of_scheme_sheaf_lem_179 ((schemeDef_159 c₁ c₂).basicOpen g).ι (auxDef_5355 c₁ c₂)
      (auxDef_2791 c₁ c₂) (N[i]'hi) (N[i]'hi) ?_
    exact congrArg (fun J : (schemeDef_159 c₁ c₂).IdealSheafData =>
      J.comap ((schemeDef_159 c₁ c₂).basicOpen g).ι) key
  · have hcs := aux_eq_lem_14078 c₁ c₂
    simp only [Category.assoc] at hcs ⊢
    rw [hcs]
  · have h_step_42200 : sheafDef_2 k
          ((((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_5355 c₁ c₂) ≫ p)
          (A.comap (((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_5355 c₁ c₂)) μ
        = ((sheafDef_2 k p A μ).comap (auxDef_5355 c₁ c₂)).comap
            ((schemeDef_159 c₁ c₂).basicOpen g).ι := by
      simp only [eq_of_sheaf_lem_46]
      rw [comap_eq_of_scheme_sheaf_lem_13 k p
        (((schemeDef_159 c₁ c₂).basicOpen g).ι ≫ auxDef_5355 c₁ c₂) (μ - 1) A]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [h_step_42200]
    obtain ⟨θ, hθ⟩ :=
      comap_eq_of_scheme_sheaf_lem_116 ((schemeDef_159 c₁ c₂).basicOpen g).ι
        ((sheafDef_2 k p A μ).comap (auxDef_5355 c₁ c₂))
    have hsub : Set.range ⇑(((schemeDef_159 c₁ c₂).basicOpen g).ι).base ⊆
        (h_step_48152 : Set ↥(schemeDef_159 c₁ c₂)) := by
      rw [Scheme.Opens.range_ι]
      intro z hz
      exact h_step_2978 hz
    have hrange := subset_of_scheme_lem_13
      ((((sheafDef_2 k p A μ).comap (auxDef_5355 c₁ c₂)).comap
        ((schemeDef_159 c₁ c₂).basicOpen g).ι).subschemeι)
      ((schemeDef_159 c₁ c₂).basicOpen g).ι θ
      (((sheafDef_2 k p A μ).comap (auxDef_5355 c₁ c₂)).subschemeι) hθ h_step_48152 hsub
    exact eq_of_scheme_lem_262 _ _ _
      ((((sheafDef_2 k p A μ).comap (auxDef_5355 c₁ c₂)).subschemeι ⁻¹ᵁ h_step_48152).ι)
      θ (IsOpenImmersion.lift _ θ hrange) (auxDef_5355 c₁ c₂) (auxDef_2791 c₁ c₂)
      hθ (IsOpenImmersion.lift_fac _ θ hrange) h_step_5658

theorem scheme_comap_eq_of_sheaf_lem_7 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : AuxNs5816 k p A μ)
    (h_step_9968 : ∀ x : P, aux_sym_9990 A x ≤ (μ : ℕ∞))
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (h_step_40047 : AuxNs918 p (H₁ :: N)) (h_step_28885 : AuxNs918 p (H₂ :: N))
    (hadm₁ : AuxNs4589 k p A μ H₁)
    (hadm₂ : AuxNs4589 k p A μ H₂) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_step_54781 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      aux_sym_2398 A μ ⊆ Set.range ⇑g₁.base ∧
      aux_sym_2398 A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@sheafDef_2 k _ _ V (g₁ ≫ p) h_step_54781 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@sheafDef_2 k _ _ V (g₁ ≫ p) h_step_54781 (A.comap g₁) μ).subschemeι ≫ g₂ :=
  scheme_comap_eq_of_sheaf_lem_8 k p A μ N H₁ H₂
    (fun pt aux_sym_2202 =>
      nonempty_of_scheme_sheaf_lem_2 k p A hμ hinv N H₁ H₂ h_step_40047 h_step_28885 hadm₁ hadm₂ pt aux_sym_2202)

end AuxNs6572
