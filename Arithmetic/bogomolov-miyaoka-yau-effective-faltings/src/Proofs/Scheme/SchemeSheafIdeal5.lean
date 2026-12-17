import Reductions.Scheme.SchemeMod17
import Proofs.Scheme.SchemeSheafIntermediateField

noncomputable section

open CategoryTheory AlgebraicGeometry AuxNs6572

namespace aux_sym_5167.AuxNs5459.AuxNs376

theorem aux_lem_6830 : auxDef_103 := by
  obtain ⟨R, hR, -, -⟩ := aux_lem_22110.{0}
  exact ⟨R, hR⟩

namespace SchemeSheafNs20

def AuxNs935 {X : Scheme.{0}} (Q : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ g : Γ(X, V.1), Q.ideal V = Ideal.span {g}

theorem le_of_scheme_lem_66 {X : Scheme.{0}} {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ O := by
  obtain ⟨U, hU, hxU, h_step_38500⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  exact ⟨⟨U, hU⟩, hxU, h_step_38500⟩

theorem ideal_eq_of_scheme_sheaf_lem_3 {X : Scheme.{0}} (Q : X.IdealSheafData) {V W : X.affineOpens}
    (h : W.1 ≤ V.1) {g : Γ(X, V.1)} (hg : Q.ideal V = Ideal.span {g}) :
    ∃ g' : Γ(X, W.1), Q.ideal W = Ideal.span {g'} := by
  have e := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 Q (𝟙 X) V W h
  rw [Scheme.IdealSheafData.comap_id, hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨_, e⟩

theorem sheaf_of_scheme_lem_4 (X : Scheme.{0}) : AuxNs935 (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨V, hV⟩ := Scheme.mem_of_scheme_lem_11 x
  exact ⟨V, hV, 1, by rw [Ideal.span_singleton_one, Scheme.IdealSheafData.ideal_top]; rfl⟩

theorem of_scheme_sheaf_lem_49 {X : Scheme.{0}} {Q : X.IdealSheafData}
    (h : AuxNs5008 Q) : AuxNs935 Q := by
  intro x
  obtain ⟨U, f, hx, -, hf⟩ := h x
  exact ⟨U, hx, f, hf⟩

theorem AuxNs935.mul {X : Scheme.{0}} {Q R : X.IdealSheafData} (hQ : AuxNs935 Q)
    (hR : AuxNs935 R) : AuxNs935 (Q * R) := by
  intro x
  obtain ⟨V₁, hx₁, g₁, h₁⟩ := hQ x
  obtain ⟨V₂, hx₂, g₂, h₂⟩ := hR x
  obtain ⟨W, hxW, hW⟩ := le_of_scheme_lem_66 (show x ∈ V₁.1 ⊓ V₂.1 from ⟨hx₁, hx₂⟩)
  obtain ⟨a, ha⟩ := ideal_eq_of_scheme_sheaf_lem_3 Q (hW.trans inf_le_left) h₁
  obtain ⟨b, hb⟩ := ideal_eq_of_scheme_sheaf_lem_3 R (hW.trans inf_le_right) h₂
  refine ⟨W, hxW, a * b, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ha, hb,
    Ideal.span_singleton_mul_span_singleton]

theorem AuxNs935.aux_sym_254 {X Y : Scheme.{0}} {Q : Y.IdealSheafData} (hQ : AuxNs935 Q)
    (f : X ⟶ Y) : AuxNs935 (Q.comap f) := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ (f x)
  obtain ⟨W, hxW, hW⟩ := le_of_scheme_lem_66 (show x ∈ f ⁻¹ᵁ V.1 from hxV)
  have e := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 Q f V W hW
  rw [hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨W, hxW, _, e⟩

theorem of_scheme_sheaf_lem_17 {X : Scheme.{0}} [IsReduced X] {Q : X.IdealSheafData}
    (hQ : AuxNs935 Q) (hnz : AuxNs2963 Q) : AuxNs5008 Q := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ x
  refine ⟨V, g, hxV, ?_, hg⟩
  have key : ∀ h : Γ(X, V.1), h * g = 0 → h = 0 := by
    intro h hh
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    by_contra aux_sym_8036
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X.basicOpen h := by
      by_contra hc
      apply aux_sym_8036
      ext z
      exact ⟨fun hz => (hc ⟨z, hz⟩).elim, fun hz => hz.elim⟩
    have hsub : ((X.basicOpen h : X.Opens) : Set X) ⊆ (Q.support : Set X) := by
      intro z hz
      have hzV : z ∈ V.1 := X.basicOpen_le h hz
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hzV, hg,
        Scheme.mem_zeroLocus_iff]
      intro f hf hzf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [Scheme.basicOpen_mul] at hzf
      have h1 : z ∈ X.basicOpen (h * g) := by
        rw [Scheme.basicOpen_mul]
        exact ⟨hz, hzf.2⟩
      rw [hh, Scheme.basicOpen_zero] at h1
      exact h1
    have hC := irreducibleComponent_mem_irreducibleComponents y
    apply hnz _ hC
    intro c hc
    by_contra h_step_36346
    obtain ⟨z, -, h_step_27609, h_step_28206⟩ := hC.1.isPreirreducible _ _ (X.basicOpen h).isOpen
      (Q.support.isClosed.isOpen_compl) ⟨y, mem_irreducibleComponent, hy⟩ ⟨c, hc, h_step_36346⟩
    exact h_step_28206 (hsub h_step_27609)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun h hh => key h (by rw [mul_comm]; exact hh), key⟩

theorem aux_sym_10090 {X X₁ : Scheme.{0}} [IsNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    π ⁻¹' (D.support : Set X) ⊆
      ((schemeSheafDef_9 π Z D).support : Set X₁) ∪ ((Z.comap π).support : Set X₁) := by
  intro y hy
  by_cases h_step_38787 : y ∈ (Z.comap π).support
  · exact Or.inr h_step_38787
  · left
    have hyU : y ∈ schemeSheafComapDef_12 π Z := by
      rw [← SetLike.mem_coe, comap_eq_of_scheme_sheaf_lem_109]
      exact h_step_38787
    have h1 : (⟨y, hyU⟩ : (schemeSheafComapDef_12 π Z).toScheme) ∈
        ((D.comap π).comap (schemeSheafComapDef_12 π Z).ι).support := by
      exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr
        (Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hy)
    rw [← scheme_comap_of_sheaf_lem_19 π Z D] at h1
    exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp h1

theorem i_union_prod_eq_of_scheme_lem {X : Scheme.{0}} (L : List X.IdealSheafData) :
    (L.prod.support : Set X) = ⋃ D ∈ L, (D.support : Set X) := by
  induction L with
  | nil =>
      simp [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ih]
      simp

theorem of_scheme_sheaf_lem_122 {W Y : Scheme.{0}} (φ : Y ⟶ W) [IsIso φ] (D : W.IdealSheafData)
    (h : AuxNs4531 (D.comap φ).radical) : AuxNs4531 D.radical := by
  have e : D.radical.comap φ = (D.comap φ).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := D),
      scheme_sheaf_lem_9,
      ← Scheme.IdealSheafData.vanishingIdeal_support (I := D.comap φ)]
    congr 1
    apply SetLike.ext'
    ext z
    rw [eq_of_scheme_lem_231]
    exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.symm
  refine AuxNs4531.of_scheme_sheaf_lem_36 _ (fun _ : PUnit.{1} => Y) (fun _ => φ)
    (fun _ => inferInstance) ?_ (fun _ => by rw [e]; exact h)
  intro x
  refine ⟨PUnit.unit, (inv φ) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem prod_of_scheme_sheaf_lem {k : Type} [Field k] {W : Scheme.{0}} (p : W ⟶ Spec (CommRingCat.of k))
    [Smooth p] (E : List W.IdealSheafData) (hE : AuxNs918 p E) : AuxNs4531 E.prod.radical := by
  have aux_sym_5944 : AuxNs3933 p (⊥ : W.IdealSheafData) E := by
    intro x _
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    refine ⟨U, hxU, m, c, a, ∅, h1, h2, h3, ?_⟩
    rw [comap_eq_of_scheme_sheaf_lem_196, AuxNs4495.comap_eq_of_scheme_finset_lem_2, finset_eq_lem_152]
    simp
  haveI : IsIso (⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents
      ↥(⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).toScheme,
      ¬ (((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι).base '' C ⊆ (D.support : Set W)) := by
    intro D hD C hC h_step_5657
    have hc : AuxNs5008 (D.comap (asIso ((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι)).hom) :=
      (hE.1 D hD).1.comap_of_scheme_sheaf_lem_73 _
    apply hc.subset_of_scheme_sheaf_lem_24 hC
    intro c h_step_43568
    exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr (h_step_5657 ⟨c, h_step_43568, rfl⟩)
  have h := aux_lem_23847 k W p E ⊥ hE aux_sym_5944 ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ) hcomp
  exact of_scheme_sheaf_lem_122 _ _ h

end SchemeSheafNs20

open SchemeSheafNs20 in
theorem aux_lem_4489 : aux_sym_72 := by
  intro k _ _ X f _ _ _ J aux_sym_5952
  haveI : IsNoetherian X := of_scheme_lem_429 f
  have h_step_8379 : (J.support : Set X) ≠ Set.univ := by
    intro h
    apply aux_sym_5952
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    exact SetLike.ext' (by rw [h, TopologicalSpace.Closeds.coe_top])
  have hnz : AuxNs2963 J := of_scheme_sheaf_lem_143 J h_step_8379
  have hE : AuxNs918 f ([] : List X.IdealSheafData) := sheaf_list_of_scheme_lem f
  let s := auxDef_9400.{0} k X f J hnz [] hE
  have htop : s.ideal s.length = ⊤ :=
    aux_lem_6582.h_step_37548 k X f J hnz [] hE
  let U₀ : X.Opens := J.support.compl
  have inv : ∀ i, i ≤ s.length → ∃ Q : (s.auxDef_136 i).IdealSheafData,
      J.comap (s.aux_sym_535 i) = Q * s.ideal i ∧ AuxNs935 Q ∧
      AuxNs2963 (J.comap (s.aux_sym_535 i)) ∧
      (Q.support : Set (s.auxDef_136 i)) ⊆ ⋃ D ∈ s.boundary i, (D.support : Set (s.auxDef_136 i)) ∧
      (⋃ D ∈ s.boundary i, (D.support : Set (s.auxDef_136 i))) ⊆
        (s.aux_sym_535 i) ⁻¹' (J.support : Set X) ∧
      ∃ g : U₀.toScheme ⟶ s.auxDef_136 i, g ≫ s.aux_sym_535 i = U₀.ι := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨⊤, ?_, sheaf_of_scheme_lem_4 _, ?_, ?_, ?_, ?_⟩
        · rw [s.aux_sym_3230, Scheme.IdealSheafData.top_mul]
        · rw [AuxStruct71.aux_eq_lem_621]
          exact comap_of_scheme_sheaf_lem_44 s.isoZero J hnz
        · simp [Scheme.IdealSheafData.support_top]
        · rw [s.boundary_zero]
          simp
        · refine ⟨U₀.ι ≫ s.isoZero.inv, ?_⟩
          rw [AuxStruct71.aux_eq_lem_621, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | succ i ih =>
        intro hi
        have hlt : i < s.length := hi
        obtain ⟨Q, hQ, h_step_16689, h_step_39846, h_step_16276, h_step_29197, g, hg⟩ := ih hlt.le
        haveI : IsNoetherian (s.auxDef_136 (i + 1)) := s.aux_lem_2317 (i + 1) hi
        have hb : AuxNs5124 (s.aux_sym_1013 i) (s.center i) := s.toAuxStruct71.aux_lem_28122 i hlt
        have hcomp : J.comap (s.aux_sym_535 (i + 1)) =
            (J.comap (s.aux_sym_535 i)).comap (s.aux_sym_1013 i) := by
          rw [AuxStruct71.aux_eq_lem_14680, Scheme.IdealSheafData.comap_comp]
        have h_step_44086 : ((s.center i).support : Set (s.auxDef_136 i)) ⊆
            (s.aux_sym_535 i) ⁻¹' (J.support : Set X) := by
          intro y hy
          have h1 : y ∈ (s.ideal i).support :=
            Scheme.IdealSheafData.support_antitone (s.fld_1781 i hlt) hy
          have h2 : y ∈ (J.comap (s.aux_sym_535 i)).support := by
            rw [hQ, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
              TopologicalSpace.Closeds.coe_sup]
            exact Or.inr h1
          exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp h2
        refine ⟨Q.comap (s.aux_sym_1013 i) * schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcomp, hQ, Scheme.IdealSheafData.aux_sym_10190, ← s.fld_2193 i hlt, mul_assoc]
        · exact (h_step_16689.aux_sym_254 _).mul
            (of_scheme_sheaf_lem_49 (of_scheme_sheaf_lem_269 hb))
        · rw [hcomp]
          exact of_scheme_sheaf_lem_279 aux_lem_22218
            (s.aux_sym_1013 i) (s.center i) hb 0 _ _ (by rw [pow_zero, one_mul]) h_step_39846
        · intro y hy
          rw [SetLike.mem_coe, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
            TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hy
          rw [s.fld_44 i hlt]
          have h_step_36500 : schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i) ∈
              (s.boundary i).map (schemeSheafDef_9 (s.aux_sym_1013 i) (s.center i)) ++
                [schemeSheafComapDef_21 (s.aux_sym_1013 i) (s.center i)] :=
            List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          rcases hy with hy | hy
          · have hy' : s.aux_sym_1013 i y ∈ ⋃ D ∈ s.boundary i, (D.support : Set (s.auxDef_136 i)) :=
              h_step_16276 (Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hy)
            obtain ⟨D, hD, h_step_27721⟩ := Set.mem_iUnion₂.mp hy'
            rcases aux_sym_10090 (s.aux_sym_1013 i) (s.center i) D h_step_27721 with h | h
            · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨D, hD, rfl⟩)), h⟩
            · exact Set.mem_iUnion₂.mpr ⟨_, h_step_36500, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨_, h_step_36500, hy⟩
        · rw [s.fld_44 i hlt]
          intro y hy
          obtain ⟨D', hD', h_step_25302⟩ := Set.mem_iUnion₂.mp hy
          rw [AuxStruct71.aux_eq_lem_14680, Set.mem_preimage, Scheme.Hom.comp_apply]
          rcases List.mem_append.mp hD' with hD' | hD'
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
            have h1 := AuxNs2948.subset_of_scheme_sheaf_lem_11 (s.aux_sym_1013 i)
              (s.center i) D h_step_25302
            exact h_step_29197 (Set.mem_iUnion₂.mpr ⟨D, hD, h1⟩)
          · rw [List.mem_singleton] at hD'
            subst hD'
            rw [comap_eq_of_scheme_sheaf_lem_77] at h_step_25302
            exact h_step_44086 (Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp h_step_25302)
        · have h_step_35543 : (s.center i).comap g = ⊤ := by
            rw [Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10]
            ext u
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hu
            have h1 := h_step_44086 (Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hu)
            have h2 : s.aux_sym_535 i (g u) = U₀.ι u := by
              rw [← Scheme.Hom.comp_apply, hg]
            rw [Set.mem_preimage, h2] at h1
            exact u.2 h1
          have h_step_47782 : AuxNs5008 ((s.center i).comap g) := by
            rw [h_step_35543]
            exact sheaf_of_scheme_lem_3 _
          obtain ⟨h', hh', -⟩ := hb.2 U₀.toScheme g h_step_47782
          refine ⟨h', ?_⟩
          rw [AuxStruct71.aux_eq_lem_14680, ← Category.assoc, hh', hg]
  obtain ⟨Q, hQ, h_step_16689, h_step_7182, h_step_16276, h_step_29197, g, -⟩ := inv s.length le_rfl
  rw [htop, Scheme.IdealSheafData.mul_top] at hQ
  have aux_sym_4595 : Smooth (s.toAuxStruct71.auxDef_109 ≫ f) := by
    have := s.aux_lem_22090 s.length le_rfl
    rwa [AuxNs1599.aux_eq_lem_14771, ← AuxStruct71.aux_eq_lem_7528] at this
  haveI : IsReduced s.toAuxStruct71.top := of_scheme_lem_304 _ aux_sym_4595
  have hB : AuxNs918 (s.toAuxStruct71.auxDef_109 ≫ f) (s.boundary s.length) := by
    have := s.aux_le_lem_7672 hE s.length le_rfl
    rwa [AuxNs1599.aux_eq_lem_14771, ← AuxStruct71.aux_eq_lem_7528] at this
  refine ⟨s.toAuxStruct71, ?_, aux_sym_4595, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ (J.support : Set X) := by
      by_contra hc
      push_neg at hc
      exact h_step_8379 (Set.eq_univ_of_forall hc)
    exact ⟨g ⟨x, hx⟩⟩
  · rw [AuxStruct71.aux_eq_lem_7528, hQ]
    refine of_scheme_sheaf_lem_17 h_step_16689 ?_
    rw [← hQ]
    exact h_step_7182
  · have hsupp : (((s.boundary s.length).prod).support : Set s.toAuxStruct71.top) =
        s.toAuxStruct71.auxDef_109 ⁻¹' (J.support : Set X) := by
      rw [i_union_prod_eq_of_scheme_lem, AuxStruct71.aux_eq_lem_7528]
      refine Set.Subset.antisymm h_step_29197 ?_
      intro y hy
      apply h_step_16276
      have h1 : y ∈ (J.comap (s.aux_sym_535 s.length)).support :=
        Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hy
      rwa [hQ] at h1
    rw [eq_of_scheme_sheaf_lem_342 _ _ _ hsupp]
    exact prod_of_scheme_sheaf_lem _ _ hB

end aux_sym_5167.AuxNs5459.AuxNs376
