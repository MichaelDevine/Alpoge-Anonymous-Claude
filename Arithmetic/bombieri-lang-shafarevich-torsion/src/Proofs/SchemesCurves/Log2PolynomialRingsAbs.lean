import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart17
import Proofs.SchemesCurves.Log2OffBoundary

noncomputable section

open CategoryTheory AlgebraicGeometry SchemesCurvesNs936

namespace Arithmetic2.Hyperbolic.Log2

theorem polynomial_rings_prop_of_abs_lem_12 : IsSchemesCurvesExistsPred := by
  obtain ⟨R, hR, -, -⟩ := schemes_curves_prop_lem_1086.{0}
  exact ⟨R, hR⟩

namespace SchemesCurvesNs580

def SchemesCurvesNs114 {X : Scheme.{0}} (Q : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ g : Γ(X, V.1), Q.ideal V = Ideal.span {g}

theorem schemes_curves_le_of_scheme_lem_104 {X : Scheme.{0}} {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ O := by
  obtain ⟨U, hU, hxU, h_mem_hyp_2976⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  exact ⟨⟨U, hU⟩, hxU, h_mem_hyp_2976⟩

theorem ideal_eq_of_scheme_lem_14 {X : Scheme.{0}} (Q : X.IdealSheafData) {V W : X.affineOpens}
    (h : W.1 ≤ V.1) {g : Γ(X, V.1)} (hg : Q.ideal V = Ideal.span {g}) :
    ∃ g' : Γ(X, W.1), Q.ideal W = Ideal.span {g'} := by
  have e := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 Q (𝟙 X) V W h
  rw [Scheme.IdealSheafData.comap_id, hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨_, e⟩

theorem ideal_eq_of_scheme_lem_50 (X : Scheme.{0}) : SchemesCurvesNs114 (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨V, hV⟩ := Scheme.schemes_curves_mem_of_scheme_lem_12 x
  exact ⟨V, hV, 1, by rw [Ideal.span_singleton_one, Scheme.IdealSheafData.ideal_top]; rfl⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_92 {X : Scheme.{0}} {Q : X.IdealSheafData}
    (h : SchemesCurvesNs714 Q) : SchemesCurvesNs114 Q := by
  intro x
  obtain ⟨U, f, hx, -, hf⟩ := h x
  exact ⟨U, hx, f, hf⟩

theorem SchemesCurvesNs114.mul {X : Scheme.{0}} {Q R : X.IdealSheafData} (hQ : SchemesCurvesNs114 Q)
    (hR : SchemesCurvesNs114 R) : SchemesCurvesNs114 (Q * R) := by
  intro x
  obtain ⟨V₁, hx₁, g₁, h₁⟩ := hQ x
  obtain ⟨V₂, hx₂, g₂, h₂⟩ := hR x
  obtain ⟨W, hxW, hW⟩ := schemes_curves_le_of_scheme_lem_104 (show x ∈ V₁.1 ⊓ V₂.1 from ⟨hx₁, hx₂⟩)
  obtain ⟨a, ha⟩ := ideal_eq_of_scheme_lem_14 Q (hW.trans inf_le_left) h₁
  obtain ⟨b, hb⟩ := ideal_eq_of_scheme_lem_14 R (hW.trans inf_le_right) h₂
  refine ⟨W, hxW, a * b, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ha, hb,
    Ideal.span_singleton_mul_span_singleton]

theorem SchemesCurvesNs114.tensorLiouvilleDef_10 {X Y : Scheme.{0}} {Q : Y.IdealSheafData} (hQ : SchemesCurvesNs114 Q)
    (f : X ⟶ Y) : SchemesCurvesNs114 (Q.comap f) := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ (f x)
  obtain ⟨W, hxW, hW⟩ := schemes_curves_le_of_scheme_lem_104 (show x ∈ f ⁻¹ᵁ V.1 from hxV)
  have e := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 Q f V W hW
  rw [hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨W, hxW, _, e⟩

theorem schemes_curves_prop_of_ideal_scheme_lem_26 {X : Scheme.{0}} [IsReduced X] {Q : X.IdealSheafData}
    (hQ : SchemesCurvesNs114 Q) (hnz : SchemesCurvesNs420 Q) : SchemesCurvesNs714 Q := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ x
  refine ⟨V, g, hxV, ?_, hg⟩
  have key : ∀ h : Γ(X, V.1), h * g = 0 → h = 0 := by
    intro h hh
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X.basicOpen h := by
      by_contra hc
      apply coeff_ne_zero_of_val_lem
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
    by_contra h_eq_hyp_6320
    obtain ⟨z, -, h_mem_hyp_2126, h_step_hyp_31988⟩ := hC.1.isPreirreducible _ _ (X.basicOpen h).isOpen
      (Q.support.isClosed.isOpen_compl) ⟨y, mem_irreducibleComponent, hy⟩ ⟨c, hc, h_eq_hyp_6320⟩
    exact h_step_hyp_31988 (hsub h_mem_hyp_2126)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun h hh => key h (by rw [mul_comm]; exact hh), key⟩

theorem supp_subset_of_ideal_scheme_lem_40 {X X₁ : Scheme.{0}} [IsNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    π ⁻¹' (D.support : Set X) ⊆
      ((idealIdealSchemeDef_4 π Z D).support : Set X₁) ∪ ((Z.comap π).support : Set X₁) := by
  intro y hy
  by_cases h_step_hyp_43908 : y ∈ (Z.comap π).support
  · exact Or.inr h_step_hyp_43908
  · left
    have hyU : y ∈ idealSuppSchemeDef π Z := by
      rw [← SetLike.mem_coe, supp_eq_of_ideal_scheme_lem_24]
      exact h_step_hyp_43908
    have h1 : (⟨y, hyU⟩ : (idealSuppSchemeDef π Z).toScheme) ∈
        ((D.comap π).comap (idealSuppSchemeDef π Z).ι).support := by
      exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr
        (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hy)
    rw [← scheme_eq_of_ideal_lem_38 π Z D] at h1
    exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp h1

theorem supp_mem_of_ideal_scheme_lem {X : Scheme.{0}} (L : List X.IdealSheafData) :
    (L.prod.support : Set X) = ⋃ D ∈ L, (D.support : Set X) := by
  induction L with
  | nil =>
      simp [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ih]
      simp

theorem schemes_curves_prop_of_ideal_scheme_lem_234 {W Y : Scheme.{0}} (φ : Y ⟶ W) [IsIso φ] (D : W.IdealSheafData)
    (h : SchemesCurvesNs636 (D.comap φ).radical) : SchemesCurvesNs636 D.radical := by
  have e : D.radical.comap φ = (D.comap φ).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := D),
      ideal_scheme_eq_lem_38,
      ← Scheme.IdealSheafData.vanishingIdeal_support (I := D.comap φ)]
    congr 1
    apply SetLike.ext'
    ext z
    rw [schemes_curves_eq_of_scheme_lem_504]
    exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.symm
  refine SchemesCurvesNs636.schemes_curves_prop_of_ideal_scheme_lem_66 _ (fun _ : PUnit.{1} => Y) (fun _ => φ)
    (fun _ => inferInstance) ?_ (fun _ => by rw [e]; exact h)
  intro x
  refine ⟨PUnit.unit, (inv φ) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem schemes_curves_prop_of_ideal_scheme_lem_282 {k : Type} [Field k] {W : Scheme.{0}} (p : W ⟶ Spec (CommRingCat.of k))
    [Smooth p] (E : List W.IdealSheafData) (hE : SchemesCurvesNs108 p E) : SchemesCurvesNs636 E.prod.radical := by
  have IsConvexMeasureExistsPred82 : SchemesCurvesBaseNs2 p (⊥ : W.IdealSheafData) E := by
    intro x _
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    refine ⟨U, hxU, m, c, a, ∅, h1, h2, h3, ?_⟩
    rw [schemes_curves_eq_of_ideal_scheme_lem_962, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, schemes_curves_eq_lem_3544]
    simp
  haveI : IsIso (⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents
      ↥(⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).toScheme,
      ¬ (((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι).base '' C ⊆ (D.support : Set W)) := by
    intro D hD C hC h_step_hyp_6472
    have hc : SchemesCurvesNs714 (D.comap (asIso ((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι)).hom) :=
      (hE.1 D hD).1.schemes_curves_prop_of_ideal_scheme_lem_388 _
    apply hc.supp_subset_of_ideal_scheme_lem_26 hC
    intro c h_eq_zero_hyp_128
    exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr (h_step_hyp_6472 ⟨c, h_eq_zero_hyp_128, rfl⟩)
  have h := schemes_curves_eq_lem_2910 k W p E ⊥ hE IsConvexMeasureExistsPred82 ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ) hcomp
  exact schemes_curves_prop_of_ideal_scheme_lem_234 _ _ h

end SchemesCurvesNs580

open SchemesCurvesNs580 in
theorem schemes_curves_eq_lem_520 : IdealSuppSchemeStruct := by
  intro k _ _ X f _ _ _ J matrix_eq_zero_lem_168
  haveI : IsNoetherian X := schemes_curves_prop_of_scheme_lem_724 f
  have h_supp_ne_hyp : (J.support : Set X) ≠ Set.univ := by
    intro h
    apply matrix_eq_zero_lem_168
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    exact SetLike.ext' (by rw [h, TopologicalSpace.Closeds.coe_top])
  have hnz : SchemesCurvesNs420 J := schemes_curves_prop_of_ideal_irred_lem_4 J h_supp_ne_hyp
  have hE : SchemesCurvesNs108 f ([] : List X.IdealSheafData) := ideal_prop_of_scheme_lem_2 f
  let s := schemesCurvesDef_586.{0} k X f J hnz [] hE
  have htop : s.ideal s.length = ⊤ :=
    schemes_curves_eq_lem_790.val_fld_4564 k X f J hnz [] hE
  let U₀ : X.Opens := J.support.compl
  have inv : ∀ i, i ≤ s.length → ∃ Q : (s.IsAbsEqPred4 i).IdealSheafData,
      J.comap (s.schemesCurvesDef_52 i) = Q * s.ideal i ∧ SchemesCurvesNs114 Q ∧
      SchemesCurvesNs420 (J.comap (s.schemesCurvesDef_52 i)) ∧
      (Q.support : Set (s.IsAbsEqPred4 i)) ⊆ ⋃ D ∈ s.boundary i, (D.support : Set (s.IsAbsEqPred4 i)) ∧
      (⋃ D ∈ s.boundary i, (D.support : Set (s.IsAbsEqPred4 i))) ⊆
        (s.schemesCurvesDef_52 i) ⁻¹' (J.support : Set X) ∧
      ∃ g : U₀.toScheme ⟶ s.IsAbsEqPred4 i, g ≫ s.schemesCurvesDef_52 i = U₀.ι := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨⊤, ?_, ideal_eq_of_scheme_lem_50 _, ?_, ?_, ?_, ?_⟩
        · rw [s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, Scheme.IdealSheafData.top_mul]
        · rw [SchemesCurvesNs174.schemes_curves_eq_lem_120]
          exact schemes_curves_prop_of_ideal_scheme_lem_230 s.isoZero J hnz
        · simp [Scheme.IdealSheafData.support_top]
        · rw [s.boundary_zero]
          simp
        · refine ⟨U₀.ι ≫ s.isoZero.inv, ?_⟩
          rw [SchemesCurvesNs174.schemes_curves_eq_lem_120, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | succ i ih =>
        intro hi
        have hlt : i < s.length := hi
        obtain ⟨Q, hQ, h_step_hyp_18888, h_step_hyp_45122, h_step_hyp_18422, h_le_hyp_8136, g, hg⟩ := ih hlt.le
        haveI : IsNoetherian (s.IsAbsEqPred4 (i + 1)) := s.schemes_curves_prop_lem_112 (i + 1) hi
        have hb : SchemesCurvesNs742 (s.schemesCurvesDef_78 i) (s.center i) := s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 i hlt
        have hcomp : J.comap (s.schemesCurvesDef_52 (i + 1)) =
            (J.comap (s.schemesCurvesDef_52 i)).comap (s.schemesCurvesDef_78 i) := by
          rw [SchemesCurvesNs174.schemes_curves_eq_lem_3602, Scheme.IdealSheafData.comap_comp]
        have h_step_hyp_49800 : ((s.center i).support : Set (s.IsAbsEqPred4 i)) ⊆
            (s.schemesCurvesDef_52 i) ⁻¹' (J.support : Set X) := by
          intro y hy
          have h1 : y ∈ (s.ideal i).support :=
            Scheme.IdealSheafData.support_antitone (s.val_fld_4044 i hlt) hy
          have h2 : y ∈ (J.comap (s.schemesCurvesDef_52 i)).support := by
            rw [hQ, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
              TopologicalSpace.Closeds.coe_sup]
            exact Or.inr h1
          exact Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp h2
        refine ⟨Q.comap (s.schemesCurvesDef_78 i) * idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcomp, hQ, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, ← s.prop_fld_1732 i hlt, mul_assoc]
        · exact (h_step_hyp_18888.tensorLiouvilleDef_10 _).mul
            (schemes_curves_prop_of_ideal_scheme_lem_92 (schemes_curves_prop_of_ideal_scheme_lem_522 hb))
        · rw [hcomp]
          exact schemes_curves_prop_of_ideal_scheme_lem_534 ideal_scheme_eq_lem_54
            (s.schemesCurvesDef_78 i) (s.center i) hb 0 _ _ (by rw [pow_zero, one_mul]) h_step_hyp_45122
        · intro y hy
          rw [SetLike.mem_coe, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
            TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hy
          rw [s.prop_fld_34 i hlt]
          have h_step_hyp_41356 : idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i) ∈
              (s.boundary i).map (idealIdealSchemeDef_4 (s.schemesCurvesDef_78 i) (s.center i)) ++
                [idealIdealSchemeDef_24 (s.schemesCurvesDef_78 i) (s.center i)] :=
            List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          rcases hy with hy | hy
          · have hy' : s.schemesCurvesDef_78 i y ∈ ⋃ D ∈ s.boundary i, (D.support : Set (s.IsAbsEqPred4 i)) :=
              h_step_hyp_18422 (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hy)
            obtain ⟨D, hD, h_mem_hyp_2138⟩ := Set.mem_iUnion₂.mp hy'
            rcases supp_subset_of_ideal_scheme_lem_40 (s.schemesCurvesDef_78 i) (s.center i) D h_mem_hyp_2138 with h | h
            · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨D, hD, rfl⟩)), h⟩
            · exact Set.mem_iUnion₂.mpr ⟨_, h_step_hyp_41356, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨_, h_step_hyp_41356, hy⟩
        · rw [s.prop_fld_34 i hlt]
          intro y hy
          obtain ⟨D', hD', h_norm_lt_hyp_46⟩ := Set.mem_iUnion₂.mp hy
          rw [SchemesCurvesNs174.schemes_curves_eq_lem_3602, Set.mem_preimage, Scheme.Hom.comp_apply]
          rcases List.mem_append.mp hD' with hD' | hD'
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
            have h1 := SchemesCurvesNs416.supp_subset_of_ideal_scheme_lem_10 (s.schemesCurvesDef_78 i)
              (s.center i) D h_norm_lt_hyp_46
            exact h_le_hyp_8136 (Set.mem_iUnion₂.mpr ⟨D, hD, h1⟩)
          · rw [List.mem_singleton] at hD'
            subst hD'
            rw [schemes_curves_eq_of_ideal_scheme_lem_404] at h_norm_lt_hyp_46
            exact h_step_hyp_49800 (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp h_norm_lt_hyp_46)
        · have h_exp_hyp_98 : (s.center i).comap g = ⊤ := by
            rw [Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10]
            ext u
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hu
            have h1 := h_step_hyp_49800 (Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mp hu)
            have h2 : s.schemesCurvesDef_52 i (g u) = U₀.ι u := by
              rw [← Scheme.Hom.comp_apply, hg]
            rw [Set.mem_preimage, h2] at h1
            exact u.2 h1
          have h_step_hyp_53988 : SchemesCurvesNs714 ((s.center i).comap g) := by
            rw [h_exp_hyp_98]
            exact ideal_prop_of_scheme_lem_4 _
          obtain ⟨h', hh', -⟩ := hb.2 U₀.toScheme g h_step_hyp_53988
          refine ⟨h', ?_⟩
          rw [SchemesCurvesNs174.schemes_curves_eq_lem_3602, ← Category.assoc, hh', hg]
  obtain ⟨Q, hQ, h_step_hyp_18888, h_step_hyp_8176, h_step_hyp_18422, h_le_hyp_8136, g, -⟩ := inv s.length le_rfl
  rw [htop, Scheme.IdealSheafData.mul_top] at hQ
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : Smooth (s.toSchemesCurvesNs174.schemesCurvesDef_12 ≫ f) := by
    have := s.schemes_curves_prop_lem_1084 s.length le_rfl
    rwa [SchemesCurvesNs226.schemes_curves_eq_lem_3626, ← SchemesCurvesNs174.scheme_le_lem_6] at this
  haveI : IsReduced s.toSchemesCurvesNs174.top := schemes_curves_prop_of_scheme_lem_508 _ polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hB : SchemesCurvesNs108 (s.toSchemesCurvesNs174.schemesCurvesDef_12 ≫ f) (s.boundary s.length) := by
    have := s.schemes_curves_le_lem_328 hE s.length le_rfl
    rwa [SchemesCurvesNs226.schemes_curves_eq_lem_3626, ← SchemesCurvesNs174.scheme_le_lem_6] at this
  refine ⟨s.toSchemesCurvesNs174, ?_, polynomial_rings_eq_of_mvpoly_poly_lem_560, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ (J.support : Set X) := by
      by_contra hc
      push_neg at hc
      exact h_supp_ne_hyp (Set.eq_univ_of_forall hc)
    exact ⟨g ⟨x, hx⟩⟩
  · rw [SchemesCurvesNs174.scheme_le_lem_6, hQ]
    refine schemes_curves_prop_of_ideal_scheme_lem_26 h_step_hyp_18888 ?_
    rw [← hQ]
    exact h_step_hyp_8176
  · have hsupp : (((s.boundary s.length).prod).support : Set s.toSchemesCurvesNs174.top) =
        s.toSchemesCurvesNs174.schemesCurvesDef_12 ⁻¹' (J.support : Set X) := by
      rw [supp_mem_of_ideal_scheme_lem, SchemesCurvesNs174.scheme_le_lem_6]
      refine Set.Subset.antisymm h_le_hyp_8136 ?_
      intro y hy
      apply h_step_hyp_18422
      have h1 : y ∈ (J.comap (s.schemesCurvesDef_52 s.length)).support :=
        Scheme.IdealSheafData.supp_mem_of_ideal_lem_30.mpr hy
      rwa [hQ] at h1
    rw [schemes_curves_eq_of_ideal_supp_lem_46 _ _ _ hsupp]
    exact schemes_curves_prop_of_ideal_scheme_lem_282 _ _ hB

end Arithmetic2.Hyperbolic.Log2
