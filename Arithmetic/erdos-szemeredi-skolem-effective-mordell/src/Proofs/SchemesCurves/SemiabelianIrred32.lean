import Proofs.ArtinGalois.SemiabelianArtinGaloisEqPart2
import Proofs.SchemesCurves.CoreArithmeticNs144Ext

noncomputable section
namespace Arithmetic2.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits NumberField Neron

namespace SchemesCurvesNs730

theorem irred_prop_lem_32 {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) : IrreducibleSpace X := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hU, hx, hi⟩ := h x₀
  have IsConvexMeasureExistsPred82 : IsClopen (closure U) := by
    refine ⟨isClosed_closure, isOpen_iff_forall_mem_open.2 fun z hz => ?_⟩
    obtain ⟨V, hV, hzV, h_witt_ne_hyp⟩ := h z
    have coeff_ne_zero_of_val_lem : (V ∩ U).Nonempty := mem_closure_iff.1 hz V hV hzV
    exact ⟨V, fun v core_arithmetic_eq_lem_15176 => closure_mono Set.inter_subset_right
      (subset_closure_inter_of_isPreirreducible_of_isOpen h_witt_ne_hyp.isPreirreducible hU coeff_ne_zero_of_val_lem core_arithmetic_eq_lem_15176), hV, hzV⟩
  have huniv : closure U = Set.univ :=
    (isClopen_iff.1 IsConvexMeasureExistsPred82).resolve_left (Set.Nonempty.ne_empty ⟨x₀, subset_closure hx⟩)
  exact (irreducibleSpace_def X).2 (by rw [Set.top_eq_univ, ← huniv]; exact hi.closure)

theorem schemes_curves_prop_of_scheme_lem_840 {k : Type} [Field k] {Y : Scheme.{0}} (y : Y ⟶ Spec (.of k)) [Smooth y]
    [ConnectedSpace Y] : IsIntegral Y := by
  have : IrreducibleSpace Y := irred_prop_lem_32 fun x => by
    obtain ⟨B, _, _, _, _, κ, q, _, rfl, -⟩ := CoreArithmeticNs144.convex_measure_exists_lem_112 y x
    refine ⟨Set.range κ, κ.isOpenEmbedding.isOpen_range, ⟨q, rfl⟩, ?_⟩
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (PrimeSpectrum B)).image _ κ.continuous.continuousOn
  have : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    obtain ⟨B, _, _, _, _, κ, q, _, rfl, -⟩ := CoreArithmeticNs144.convex_measure_exists_lem_112 y x
    exact isReduced_of_injective _ (asIso (κ.stalkMap q)).commRingCatIsoToRingEquiv.injective
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

theorem surj_prop_lem_34 {k Ω : Type} [Field k] [Field Ω] (a : k →+* Ω) :
    Surjective (Spec.map (CommRingCat.ofHom a)) :=
  ⟨fun _ => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩

end SchemesCurvesNs730

open SchemesCurvesNs730 in
theorem schemes_curves_eq_lem_472 : IsArtinGaloisEqPred2222 := by
  intro h_step_hyp_14294 _ h_eq_hyp_6974 matrix_linear_exists_of_mvpoly_poly_lem_80 K _ A 𝒩 law h_step_hyp_2004 h_step_hyp_28838
  have := 𝒩.smooth
  let G : ArtinGaloisStruct584 (𝓞 K) := .mk (Over.mk 𝒩.hom)
  have e0 : Nonempty (Grp.mk A.toOver ≅ injDef (algebraMap (𝓞 K) K) G) := by
    obtain ⟨φ, hφ⟩ := h_step_hyp_28838
    have hl : φ.hom.hom.left = 𝒩.isPullback.isoPullback.hom := by
      apply pullback.hom_ext
      · exact hφ.trans (IsPullback.isoPullback_hom_fst _).symm
      · exact (Over.w φ.hom.hom).trans (IsPullback.isoPullback_hom_snd _).symm
    have : IsIso ((Over.forget _).map φ.hom.hom) := by
      change IsIso φ.hom.hom.left; rw [hl]; exact Iso.isIso_hom _
    have : IsIso φ.hom.hom := isIso_of_reflects_iso _ (Over.forget _)
    exact ⟨Grp.mkIso' (asIso φ.hom.hom)⟩
  obtain ⟨e0⟩ := e0
  have hconn : ∀ (k : Type) [Field k] (a : 𝓞 K →+* k),
      ConnectedSpace (pullback 𝒩.hom (Spec.map (CommRingCat.ofHom a)) : Scheme.{0}) := by
    intro k _ a
    let Ω := AlgebraicClosure k
    obtain ⟨O, e, h, he⟩ := h_step_hyp_14294 (𝓞 K) K Ω (algebraMap (𝓞 K) K) ((algebraMap k Ω).comp a)
      (IsFractionRing.injective (𝓞 K) K)
    let ι : 𝓞 K →+* O := (algebraMap (𝓞 K) K).codRestrict O h
    have hcomp : Spec.map (CommRingCat.ofHom O.subtype) ≫ Spec.map (CommRingCat.ofHom ι) =
        Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
    have core_arithmetic_le_lem_4728 : Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))) ≅
        Over.pullback (Spec.map (CommRingCat.ofHom ι)) ⋙ Over.pullback (Spec.map (CommRingCat.ofHom O.subtype)) := by
      rw [← hcomp]; exact Over.pullbackComp _ _
    have e1 : Grp.mk A.toOver ≅ injDef O.subtype (injDef ι G) :=
      e0 ≪≫ (Functor.mapGrpNatIso core_arithmetic_le_lem_4728).app G ≪≫ Functor.mapGrpCompIso.app G
    have matrix_linear_mem_lem_2216 : GeometricallyConnected (injDef ι G).X.hom :=
      matrix_linear_exists_of_mvpoly_poly_lem_80 K A O (injDef ι G) (by change IsProper (pullback.snd 𝒩.hom _); infer_instance)
        (by change Flat (pullback.snd 𝒩.hom _); infer_instance) ⟨e1⟩
    have c1 : ConnectedSpace (pullback (pullback.snd 𝒩.hom (Spec.map (CommRingCat.ofHom ι)))
        (Spec.map (CommRingCat.ofHom e)) : Scheme.{0}) :=
      pullback_of_geometrically matrix_linear_mem_lem_2216.geometrically_connectedSpace Ω _
    have h_step_hyp_44318 : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom ι) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ Spec.map (CommRingCat.ofHom a) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg _ (congrArg _ (RingHom.ext he))
    have := surj_prop_lem_34 (algebraMap k Ω)
    let m := (pullbackLeftPullbackSndIso 𝒩.hom _ (Spec.map (CommRingCat.ofHom e))).hom ≫
      (pullback.congrHom rfl h_step_hyp_44318).hom ≫
      (pullbackLeftPullbackSndIso 𝒩.hom _ (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))).inv ≫
        pullback.fst _ _
    exact Function.Surjective.connectedSpace m.surjective m.continuous
  have hint : GeometricallyIntegral 𝒩.hom := by
    refine ⟨geometrically_iff_of_commRing.2 fun k _ _ Y fst snd h => ?_⟩
    have : Smooth snd := by rw [← h.isoPullback_hom_snd]; infer_instance
    have := hconn k (algebraMap (𝓞 K) k)
    have : ConnectedSpace Y :=
      Function.Surjective.connectedSpace h.isoPullback.inv.surjective h.isoPullback.inv.continuous
    exact schemes_curves_prop_of_scheme_lem_840 snd
  refine ⟨hint, law, h_step_hyp_28838, fun κ _ e _ => ⟨injDef e G, 𝟙 _, by dsimp; infer_instance, ?_⟩⟩
  have hi : GeometricallyIntegral (injDef e G).X.hom := by
    change GeometricallyIntegral (pullback.snd 𝒩.hom _); infer_instance
  have hp : IsProper (injDef e G).X.hom := by
    change IsProper (pullback.snd 𝒩.hom _); infer_instance
  exact (h_eq_hyp_6974 κ).2 ⟨(injDef e G).X, inferInstance, hp, hi⟩

end Arithmetic2.AbelianHeights.Semiabelian
