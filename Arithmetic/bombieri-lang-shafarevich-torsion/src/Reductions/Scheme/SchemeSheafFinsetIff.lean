import Mathlib
import Reductions.Scheme.SchemeSheafIdealIff
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafIdealEq9
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafContinuousMem
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafIdeal6
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem iff_of_scheme_sheaf_lem_41 {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∈ (schemeSheafComapDef_13 K V).support ↔ V.ι v ∈ K.support := by
  rw [comap_eq_of_scheme_sheaf_lem_196]
  have h : (↑(K.comap V.ι).support : Set ↥V.toScheme) = ⇑V.ι ⁻¹' (↑K.support : Set ↥Y) :=
    comap_eq_of_scheme_sheaf_lem_187 V.ι K
  exact Set.ext_iff.mp h v

theorem iff_of_scheme_sheaf_lem_18 {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∉ (schemeSheafComapDef_13 K V).support ↔ V.ι v ∉ K.support :=
  not_congr (iff_of_scheme_sheaf_lem_41 K V v)

theorem comap_mem_of_scheme_sheaf_lem_4 {X X₁ : Scheme.{u}}
    [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (x₁ : ↥X₁)
    (hx₁ : π x₁ ∉ Z.support) :
    ∃ V : X₁.Opens, x₁ ∈ V ∧
      schemeSheafComapDef_13 (D.comap π) V =
        schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) V * schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) V ^ 1 := by
  refine ⟨π ⁻¹ᵁ Z.support.compl, hx₁, ?_⟩
  rw [comap_eq_of_scheme_sheaf_lem_162 π Z D _ le_rfl,
    eq_of_scheme_sheaf_lem_377 π Z _ le_rfl, pow_one,
    Scheme.IdealSheafData.mul_top]

theorem subset_of_scheme_sheaf_lem_13 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (Z D : X.IdealSheafData) (S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {j}) :
    (↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X) := by
  have hle : schemeSheafComapDef_13 D U ≤ schemeSheafComapDef_13 Z U := by
    rw [hD, aux_sym_5944]
    exact c.le_of_scheme_finset_lem (Finset.singleton_subset_iff.mpr hj)
  intro x hx
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : ↥U.toScheme, U.ι v = x := ⟨⟨x, hx.2⟩, rfl⟩
  have h1 : v ∈ (schemeSheafComapDef_13 Z U).support := by
    rw [iff_of_scheme_sheaf_lem_41, aux_sym_6589]
    exact hx.1
  have h2 : v ∈ (schemeSheafComapDef_13 D U).support := Scheme.IdealSheafData.support_antitone hle h1
  rw [iff_of_scheme_sheaf_lem_41, aux_sym_6589] at h2
  exact h2

theorem subset_of_scheme_sheaf_lem_18 {X : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : AuxNs4495 p U m) (Z D : X.IdealSheafData)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S)
    (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {j})
    (x : ↥X) (hxU : x ∈ U) (h_step_48475 : x ∈ Z.support) :
    ¬ ((↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X)) := by
  intro hsub
  obtain ⟨i, hi⟩ := card_eq_of_finset_lem_15 m S hj
  have hD' : schemeSheafComapDef_13 D U = c.finsetDef_119 {finsetCardDef_60 m S i} := by
    rw [hi]; exact hD
  have hG : schemeSheafComapDef_13 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)
      = (c.sheafFinsetCardDef_2 hU Z S aux_sym_5944).finsetDef_119 {i} :=
    c.comap_of_sheaf_finset_lem_2 hU Z S aux_sym_5944 i D hD'
  have h_step_47782 : AuxNs5008 (schemeSheafComapDef_13 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)) := by
    refine of_sheaf_lem_14
      (p := (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) _ ?_
    intro y
    refine ⟨⊤, trivial, m - S.card, (c.sheafFinsetCardDef_2 hU Z S aux_sym_5944).schemeDef_75 ⊤,
      Or.inr ⟨i, ?_⟩⟩
    rw [hG]
    exact (c.sheafFinsetCardDef_2 hU Z S aux_sym_5944).eq_of_scheme_finset_lem_5 ⊤ {i}
  have aux_sym_3246 : ∀ y : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme,
      y ∈ (schemeSheafComapDef_13 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).support := by
    intro y
    rw [iff_of_scheme_sheaf_lem_41]
    have hyU : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (U : Set ↥X) := y.2
    have h_step_38787 : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑Z.support : Set ↥X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι Z]
      exact Set.mem_range_self _
    have hmem : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑D.support : Set ↥X) :=
      hsub ⟨h_step_38787, hyU⟩
    have h2 : ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈
        (↑(D.comap Z.subschemeι).support : Set ↥Z.subscheme) := by
      rw [comap_eq_of_scheme_sheaf_lem_187 Z.subschemeι D]
      exact hmem
    exact h2
  obtain ⟨z, hz⟩ : ∃ z : ↥Z.subscheme, Z.subschemeι z = x := by
    have hxr : x ∈ Set.range (⇑Z.subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι Z]
      exact h_step_48475
    exact hxr
  have h_step_25586 : z ∈ Z.subschemeι ⁻¹ᵁ U := by
    show Z.subschemeι z ∈ U
    rw [hz]
    exact hxU
  obtain ⟨y₀, -⟩ : ∃ y₀ : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme, (Z.subschemeι ⁻¹ᵁ U).ι y₀ = z :=
    ⟨⟨z, h_step_25586⟩, rfl⟩
  exact h_step_47782.subset_of_scheme_sheaf_lem_24
    (irreducibleComponent_mem_irreducibleComponents y₀) (fun w _ => aux_sym_3246 w)

theorem scheme_sheaf_iff_lem : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
      AuxNs3933 T.aux_sym_535 Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (schemeSheafDef_9 π Z D).comap U'.ι * ((schemeSheafComapDef_21 π Z).comap U'.ι) ^ ε := by
  intro T hV Z h_step_19838 h_step_52795 X' π hπ D hD x'
  have : AlgebraicGeometry.IsNoetherian T.scheme := hV.aux_lem_606
  have : NoetherianSpace ↥T.scheme := inferInstance
  have : AlgebraicGeometry.IsNoetherian X' := of_scheme_sheaf_lem_34 hπ
  have : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  by_cases hx : π x' ∈ Z.support
  · obtain ⟨U, hxU, m, c, a, S, h_step_3659, hnone, hsome, hZU⟩ := h_step_52795.aux_lem_7012 hx
    obtain ⟨i, hi, h_step_44711⟩ := List.mem_iff_getElem.mp hD
    have hx'U : x' ∈ π ⁻¹ᵁ U := hxU
    obtain ⟨s, hs, B, h_step_47827⟩ :
        ∃ (s : Fin m) (_ : s ∈ S) (B : AuxNs2135 π c S s), x' ∈ B.domain := by
      obtain ⟨s, hs, hmem⟩ := mem_of_scheme_sheaf_lem_11 π c S hπ hZU x' hx'U
      exact ⟨s, hs, _, hmem⟩
    cases hai : a i with
    | none =>
      have h_step_720 : schemeSheafComapDef_13 D U = ⊤ := by
        have h1 := hnone i hi hai
        rwa [h_step_44711] at h1
      refine ⟨B.domain, 0, h_step_47827, Or.inl rfl, ?_, ?_⟩
      · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
        obtain ⟨V, hxV, h_step_54462⟩ := hV'
        exact absurd (h_step_54462 ⟨hx, hxV⟩)
          (of_scheme_sheaf_lem_238 D U _ hxU h_step_720)
      · show schemeSheafComapDef_13 (D.comap π) B.domain =
          schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain *
            schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) B.domain ^ 0
        rw [B.comap_eq_of_sheaf_lem_22 D h_step_720, B.eq_of_sheaf_lem_60 Z D h_step_720,
          pow_zero, mul_one]
    | some t =>
      have h_step_36136 : schemeSheafComapDef_13 D U = c.finsetDef_119 {t} := by
        have h1 := hsome i hi t hai
        rwa [h_step_44711] at h1
      by_cases htS : t ∈ S
      · by_cases aux_sym_1270 : t = s
        · rw [aux_sym_1270] at h_step_36136
          have aux_sym_9539 : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              subset_of_scheme_sheaf_lem_13 T.aux_sym_535 c Z D S s hs hZU h_step_36136⟩
          refine ⟨B.domain, 1, h_step_47827, Or.inr rfl, ⟨fun _ => aux_sym_9539, fun _ => rfl⟩, ?_⟩
          show schemeSheafComapDef_13 (D.comap π) B.domain =
            schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain *
              schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) B.domain ^ 1
          rw [B.comap_eq_of_sheaf_lem_23 D h_step_36136,
            B.eq_of_sheaf_lem_29 Z D hs hZU h_step_36136,
            B.eq_of_sheaf_lem_3 Z hs hZU, pow_one,
            Scheme.IdealSheafData.top_mul]
        · have aux_sym_9539 : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              subset_of_scheme_sheaf_lem_13 T.aux_sym_535 c Z D S t htS hZU h_step_36136⟩
          refine ⟨B.domain, 1, h_step_47827, Or.inr rfl, ⟨fun _ => aux_sym_9539, fun _ => rfl⟩, ?_⟩
          show schemeSheafComapDef_13 (D.comap π) B.domain =
            schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain *
              schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) B.domain ^ 1
          rw [B.comap_of_sheaf_lem_13 D t htS aux_sym_1270 h_step_36136,
            B.eq_of_sheaf_lem_14 Z D hs hZU t htS aux_sym_1270 h_step_36136,
            B.eq_of_sheaf_lem_3 Z hs hZU, pow_one]
      · refine ⟨B.domain, 0, h_step_47827, Or.inl rfl, ?_, ?_⟩
        · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
          exfalso
          obtain ⟨V, hxV, h_step_54462⟩ := hV'
          obtain ⟨W, hxW, h_step_32225⟩ :
              ∃ W : T.scheme.affineOpens, π x' ∈ W.1 ∧ W.1 ≤ U ⊓ V := by
            apply Scheme.le_of_scheme_lem_33
            exact (⟨hxU, hxV⟩ : π x' ∈ U ⊓ V)
          have hWU : W.1 ≤ U := h_step_32225.trans inf_le_left
          have hWV : W.1 ≤ V := h_step_32225.trans inf_le_right
          have hZW := eq_of_sheaf_finset_lem_3 hWU c Z S hZU
          have h_step_5674 := eq_of_sheaf_finset_lem_3 hWU c D {t} h_step_36136
          refine subset_of_scheme_sheaf_lem_18 T.aux_sym_535 W.2
            (c.aux_decl_105 hWU) Z D S t htS hZW h_step_5674 (π x') hxW hx ?_
          intro w hw
          exact h_step_54462 ⟨hw.1, SetLike.coe_subset_coe.mpr hWV hw.2⟩
        · show schemeSheafComapDef_13 (D.comap π) B.domain =
            schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain *
              schemeSheafComapDef_13 (schemeSheafComapDef_21 π Z) B.domain ^ 0
          rw [B.comap_eq_of_sheaf_lem_14 D t htS h_step_36136,
            B.eq_of_sheaf_lem_37 Z D hs hZU t htS h_step_36136, pow_zero, mul_one]
  · obtain ⟨V, hxV, h_step_46993⟩ := comap_mem_of_scheme_sheaf_lem_4 π Z D x' hx
    refine ⟨V, 1, hxV, Or.inr rfl, ?_, h_step_46993⟩
    refine ⟨fun _ => ⟨Z.support.compl, hx, ?_⟩, fun _ => rfl⟩
    intro y hy
    exact absurd hy.1 hy.2

end AuxNs6572

end
