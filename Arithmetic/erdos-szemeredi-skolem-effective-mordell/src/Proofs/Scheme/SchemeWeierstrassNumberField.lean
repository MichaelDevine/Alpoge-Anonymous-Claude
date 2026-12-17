import Proofs.Scheme.SchemeNumberFieldRingHom3
import Proofs.Scheme.SchemeSheafNumberFieldEq2
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField2
import Proofs.Weierstrass.WeierstrassIntermediateFieldMvpoly
import Proofs.Scheme.SchemeWeierstrassNumberFieldEq2
import Proofs.Weierstrass.WeierstrassAlgHom
import Proofs.General.AuxLemmas995
import Proofs.Scheme.SchemeWeierstrassMvpoly
import Proofs.IntermediateField.IntermediateFieldNumberFieldRingHom6

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs289
open CategoryTheory Limits AlgebraicGeometry NumberField AuxNs4886 Dual AuxNs4104 AuxNs1944 AuxNs372 aux_sym_1701 MvPolynomial AuxNs4304

theorem of_ideal_lem_77 {O : Type} [CommRing O] {a : O} (hΔ : IsUnit (aux_sym_3836 a).Δ)
    (M : AuxNs3132 (Ideal.span {(aux_sym_3836 a).polynomial})) : AuxNs652 M.space.hom := by
  have := M.proper
  refine of_scheme_ideal_lem_3 _ fun R B _ _ _ _ _ _ z Q hQ gen q _ => ?_
  obtain ⟨r, rfl⟩ := Spec.map_surjective z
  obtain ⟨⟨e, y, h⟩, H⟩ := (aux_lem_32359 O _ _ 3 M (AuxNs5699.of_weierstrass_lem_5 _)).1 _ Q
  have aux_sym_1626 : ∀ e y, auxDef_1945 M Q e y → e = (algebraMap R _).comp r.hom := fun e y h => congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((H e y h).2.2.1.symm.trans (hQ.trans (Spec.map_comp _ _).symm)))
  obtain rfl := aux_sym_1626 e y h
  obtain ⟨y₀, eq, -, par⟩ := H _ y h
  obtain ⟨t, m, c, ψ, k, u, one, zero, o, e⟩ := mvpoly_ideal_eq_zero_of_eval_lem r.hom hΔ y₀ eq (fun p _ b => by
    obtain ⟨c, g, hg⟩ := gen p b
    obtain ⟨k, w⟩ := M.cover (g (IsLocalRing.closedPoint _))
    obtain ⟨α, hα⟩ := aux_lem_477 g (M.aux_sym_7565 k) w
    have h' : auxDef_1945 M Q ((c.toRingHom.comp α).comp ((M.aux_sym_8476 k).comp C)) fun i => c (α (M.aux_sym_8476 k (X i))) :=
      ⟨k, 1, c.toRingHom.comp α, by rw [← hg, ← hα, ← Category.assoc, aux_eq_lem_10155], fun _ => rfl, fun _ =>
          (one_mul _).symm⟩
    rw [aux_sym_1626 _ _ h'] at h'
    obtain ⟨t, ht⟩ := (par Q _ h').1 rfl
    exact ⟨c, fun i => α (M.aux_sym_8476 k (X i)), k, t, (congrArg α (M.fld_1987 k)).trans (map_one α), ht⟩) q
  obtain ⟨α, rfl⟩ := M.lift k _ ψ one zero
  exact ⟨t, m, c, Spec.map (CommRingCat.ofHom α) ≫ M.aux_sym_7565 k, (par _ _ ⟨k, 1, c.toRingHom.comp α,
    by rw [← Category.assoc, aux_eq_lem_10155], o, fun _ => (one_mul _).symm⟩).2 ⟨u, e⟩⟩

theorem aux_decl_100 {K : Type} [Field K] {A B : AuxNs6036 K} {h_step_34259 : AuxNs4412 A (𝓞 K)} {h_step_45679 : AuxNs4412 B (𝓞 K)}
    (aux_sym_2443 : AuxNs652 h_step_34259.hom) (pB : AuxNs652 h_step_45679.hom) : ∃ 𝒩 : AuxNs4412 (AuxNs3683.aux_decl_100 A B) (𝓞 K), AuxNs652 𝒩.hom := by
  have := h_step_34259.smooth
  have := h_step_45679.smooth
  have := h_step_34259.separated
  have := h_step_45679.separated
  have := h_step_34259.fld_16
  have := h_step_45679.fld_16
  have h_step_20475 : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_step_34259.aux_sym_7162 ≫ h_step_34259.hom :=
    h_step_34259.isPullback.w.symm
  have h_step_45774 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_step_45679.aux_sym_7162 ≫ h_step_45679.hom :=
    h_step_45679.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ h_step_45679.aux_sym_7162) (pullback.fst A.toOver.hom B.toOver.hom)
      h_step_45679.hom (h_step_34259.aux_sym_7162 ≫ h_step_34259.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz h_step_45679.isPullback
    rwa [h_step_20475] at this
  have top : IsPullback (pullback.map _ _ _ _ h_step_34259.aux_sym_7162 h_step_45679.aux_sym_7162 _ h_step_20475 h_step_45774)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst h_step_34259.hom h_step_45679.hom) h_step_34259.aux_sym_7162 :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ h_step_34259.aux_sym_7162 h_step_45679.aux_sym_7162 _ h_step_20475 h_step_45774 ≫ pullback.snd h_step_34259.hom h_step_45679.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ h_step_45679.aux_sym_7162 from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h_step_34259.hom h_step_45679.hom).flip
  exact ⟨{ left := pullback h_step_34259.hom h_step_45679.hom
           hom := pullback.fst h_step_34259.hom h_step_45679.hom ≫ h_step_34259.hom
           smooth := inferInstance
           separated := inferInstance
           fld_16 := inferInstance
           aux_sym_7162 := pullback.map _ _ _ _ h_step_34259.aux_sym_7162 h_step_45679.aux_sym_7162 _ h_step_20475 h_step_45774
           isPullback := top.paste_vert h_step_34259.isPullback }, aux_sym_2443.aux_decl_100 pB⟩

open AuxNs3745 in
theorem aux_lem_12095 : intermediateFieldNumberFieldRingHomDef_5 := by
  intro g
  have hΔ : IsUnit weierstrassDef_62.Δ := by rw [aux_eq_lem_7044]; exact isUnit_one
  obtain ⟨E, c, -, dim, hc, -⟩ := aux_lem_12501 intermediateFieldDef_51 weierstrassAlgHomDef_2
  obtain ⟨M, j, aux_sym_10448, -, pb, -⟩ := aux_lem_31942 intermediateFieldDef_51 weierstrassDef_62 E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h⟩ : ∃ (A : AuxNs6036 intermediateFieldDef_51) (𝒩 : AuxNs4412 A (𝓞 intermediateFieldDef_51)),
      A.dim = g ∧ AuxNs652 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, schemeAlgHomDef_7 _ _, AuxNs3683.aux_eq_zero_lem_779, aux_lem_32464⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h⟩ := ih
      obtain ⟨h_step_36069, h'⟩ := aux_decl_100 (B := ⟨E.X, E.grp, E.proper, E.integral⟩) (h_step_45679 := ⟨M.space.left, M.space.hom, aux_sym_10448,
        inferInstance, inferInstance, j, pb⟩) h (of_ideal_lem_77 (a := auxDef_12515) hΔ M)
      exact ⟨_, h_step_36069, (AuxNs3683.aux_eq_lem_1388 _ _).trans (congrArg₂ (· + ·) d dim), h'⟩
  refine ⟨intermediateFieldDef_51, inferInstance, A, d, fun L _ _ a => ?_⟩
  obtain ⟨ψ, hψ⟩ := AuxNs1536.ring_hom_alg_hom_exists_of_number_field_lem a A
  exact ⟨_, ψ, AuxNs1536.schemeNumberFieldRingHomDef_3 a 𝒩, hψ, h.aux_sym_1827 (.of_hasPullback 𝒩.hom (Spec.map (CommRingCat.ofHom
    (RingOfIntegers.mapRingHom a)))) (AuxNs1536.schemeNumberFieldRingHomDef_3 a 𝒩).isPullback.w⟩

end aux_sym_5167.aux_sym_6953.AuxNs289
