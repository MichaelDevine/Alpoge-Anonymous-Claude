import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart26
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart45
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs562
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme252
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeStruct28
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs892
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme208
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_finite_lem_10 :
    IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) := by
  have h_mvpoly_poly_hyp_12 : HasRingHomProperty (@LocallyOfFiniteType.{u}) RingHom.FiniteType := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) _ h_mvpoly_poly_hyp_12

private theorem schemes_curves_prop_lem_658 :
    IsZariskiLocalAtSource (@Flat.{u}) := by
  have h_mvpoly_poly_hyp_12 : HasRingHomProperty (@Flat.{u}) RingHom.Flat := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Flat.{u}) _ h_mvpoly_poly_hyp_12

private theorem SchemeStruct30 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, LocallyOfFiniteType (f i)) :
    LocallyOfFiniteType (Limits.Sigma.desc f) := by
  have := schemes_curves_finite_lem_10
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem schemes_curves_prop_of_scheme_lem_166 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Flat (f i)) : Flat (Limits.Sigma.desc f) := by
  have := schemes_curves_prop_lem_658
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem schemes_curves_prop_of_scheme_lem_180 (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (k : Type u) [Field k] [CharZero k]
    (h_step_hyp_59650 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → SchemesCurvesNs108 q [])
    (Y V : Scheme.{u}) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    (polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_934] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_934]
    (G : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (P : SchemesCurvesNs562 G)
    (H : SchemesCurvesNs736 k V polynomial_rings_eq_lem_934) (Q : SchemesCurvesNs562 H)
    (u : V ⟶ Y) (r : ℕ) (hu : u ≫ polynomial_rings_eq_lem_6492 = polynomial_rings_eq_lem_934)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (pt : ι → ↥V)
    (ch : ∀ i, SchemeStruct28 P H u r (pt i))
    (N : ℕ) (hN : ∀ i, (ch i).threshold ≤ N)
    (hcov : (⨆ i, (ch i).matrixDef_746) = ⊤) :
    ∃ (V'' : Scheme.{u}) (h_step_hyp_21826 : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType h_step_hyp_21826 ∧ AlgebraicGeometry.QuasiCompact h_step_hyp_21826 ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ polynomial_rings_eq_lem_934 = h_step_hyp_21826 ∧
      (∃ (G' : SchemesCurvesNs736 k V'' h_step_hyp_21826) (f : G'.schemeDef_56 ⟶ G.schemeDef_56),
        Nonempty (SchemesCurvesNs562 G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.idealSchemeDef_48 = G'.idealSchemeDef_48 ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : SchemesCurvesNs736 k V'' h_step_hyp_21826) (g : H'.schemeDef_56 ⟶ H.schemeDef_56),
        Nonempty (SchemesCurvesNs562 H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.idealSchemeDef_48 = H'.idealSchemeDef_48 ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have h_step_hyp_25242 : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have h_step_hyp_39594 : ∀ i, IsAffine (((ch i).matrixDef_746).toScheme) := fun i =>
    (ch i).schemes_curves_prop_lem_528
  have h_step_hyp_46442 : ∀ i, IsAffine ((ch i).schemeDef_56) := fun i => (ch i).val_fld_3576
  have h_step_hyp_57856 : ∀ i, IsAffine ((H.schemeDef_56.basicOpen ((ch i).func)).toScheme) := fun i =>
    (isAffineOpen_top H.schemeDef_56).basicOpen ((ch i).func)
  have h_step_hyp_28078 : IsAffine (schemeSchemeDef_48 V fun i => (ch i).matrixDef_746) :=
    schemes_curves_prop_of_scheme_lem_262 V _ fun i => (ch i).schemes_curves_prop_lem_528
  have h_step_hyp_51900 : CompactSpace ↥(schemeSchemeDef_48 V fun i => (ch i).matrixDef_746) := inferInstance
  obtain ⟨e, he⟩ : ∃ e : ι → k, Function.Injective e := by
    refine ⟨fun i => ((Fintype.equivFin ι i : ℕ) : k), fun a b hab => ?_⟩
    have h2 : (Fintype.equivFin ι a : ℕ) = (Fintype.equivFin ι b : ℕ) := Nat.cast_injective hab
    exact (Fintype.equivFin ι).injective (Fin.eq_of_val_eq h2)
  refine ⟨schemeSchemeDef_48 V (fun i => (ch i).matrixDef_746),
    (schemeDef_148 V fun i => (ch i).matrixDef_746) ≫ polynomial_rings_eq_lem_934,
    schemeDef_148 V (fun i => (ch i).matrixDef_746),
    h_step_hyp_28078, inferInstance, inferInstance,
    schemes_curves_prop_of_scheme_lem_338 .., inferInstance,
    surj_prop_of_scheme_lem_18 V _ hcov, rfl, ?_, ?_⟩
  · have h_step_hyp_19616 : IsPullback (Limits.Sigma.map fun i => (ch i).core_arithmetic_eq_lem_19028)
        ((schemeDef_148 V fun i => (ch i).matrixDef_746) ≫ u)
        (Limits.Sigma.desc fun i => (ch i).val_fld_3492) G.emb := by
      have h0 : IsPullback (Limits.Sigma.map fun i => (ch i).core_arithmetic_eq_lem_19028)
          (Limits.Sigma.desc fun i => ((ch i).matrixDef_746).ι ≫ u)
          (Limits.Sigma.desc fun i => (ch i).val_fld_3492) G.emb :=
        schemes_curves_prop_of_scheme_lem_164 G.emb (fun i => (ch i).schemeDef_56)
          (fun i => ((ch i).matrixDef_746).toScheme) (fun i => (ch i).core_arithmetic_eq_lem_19028)
          (fun i => ((ch i).matrixDef_746).ι ≫ u) (fun i => (ch i).val_fld_3492)
          (fun i => (ch i).isPullback)
      have h_eq_hyp_4258 : (Limits.Sigma.desc fun i => ((ch i).matrixDef_746).ι ≫ u)
          = (schemeDef_148 V fun i => (ch i).matrixDef_746) ≫ u := by
        refine Limits.Sigma.hom_ext _ _ fun i => ?_
        simp
      rwa [h_eq_hyp_4258] at h0
    have h_step_hyp_28458 : Smooth (Limits.Sigma.desc fun i => (ch i).val_fld_3492) :=
      schemes_curves_prop_of_scheme_lem_30 _ fun i => (ch i).val_fld_310
    have h_eq_hyp_1308 : (Limits.Sigma.desc fun i => (ch i).val_fld_3492) ≫ G.idealSchemeDef_48
        = Limits.Sigma.desc fun i => (ch i).idealSchemeDef_48 := by
      refine Limits.Sigma.hom_ext _ _ fun i => ?_
      simp [(ch i).comp_eq]
    have h_step_hyp_11020 :
        Smooth ((Limits.Sigma.desc fun i => (ch i).val_fld_3492) ≫ G.idealSchemeDef_48) := by
      rw [h_eq_hyp_1308]
      exact schemes_curves_prop_of_scheme_lem_30 _ fun i => (ch i).val_fld_2460
    have h_finite_hyp_150 :
        LocallyOfFiniteType ((Limits.Sigma.desc fun i => (ch i).val_fld_3492) ≫ G.idealSchemeDef_48) := by
      rw [h_eq_hyp_1308]
      exact SchemeStruct30 _ fun i => (ch i).val_fld_3324
    have h_step_hyp_9632 : IsAffine (∐ fun i => (ch i).schemeDef_56) := inferInstance
    have h_step_hyp_48428 : CompactSpace ↥(∐ fun i => (ch i).schemeDef_56) := inferInstance
    have h_step_hyp_11010 :
        QuasiCompact ((Limits.Sigma.desc fun i => (ch i).val_fld_3492) ≫ G.idealSchemeDef_48) :=
      schemes_curves_prop_of_scheme_lem_338 ..
    have h_closed_hyp_70 : IsClosedImmersion (Limits.Sigma.map fun i => (ch i).core_arithmetic_eq_lem_19028) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        h_step_hyp_19616.flip G.closed_fld
    have h_step_hyp_27090 : QuasiCompact G.emb := inferInstance
    have h_step_hyp_60616 : QuasiCompact (Limits.Sigma.map fun i => (ch i).core_arithmetic_eq_lem_19028) :=
      schemes_curves_prop_of_scheme_lem_746 h_step_hyp_19616.flip
    have h_step_hyp_26974 : Flat (Limits.Sigma.desc fun i => (ch i).val_fld_3492) :=
      schemes_curves_prop_of_scheme_lem_166 _ fun i => inferInstance
    have h_eq_hyp_1986 : (Limits.Sigma.map fun i => (ch i).core_arithmetic_eq_lem_19028).ker
        = G.emb.ker.comap (Limits.Sigma.desc fun i => (ch i).val_fld_3492) :=
      schemes_curves_eq_of_scheme_lem_1090 h_step_hyp_19616.flip
    have h_step_hyp_51972 : SchemesCurvesNs420 (Limits.Sigma.map fun i => (ch i).core_arithmetic_eq_lem_19028).ker := by
      rw [h_eq_hyp_1986]
      exact SchemesCurvesNs420.schemes_curves_prop_of_ideal_scheme_lem_542 G.val_fld_4150 _
    have h_eq_hyp_6254 : (Limits.Sigma.map fun i => (ch i).core_arithmetic_eq_lem_19028) ≫
        ((Limits.Sigma.desc fun i => (ch i).val_fld_3492) ≫ G.idealSchemeDef_48)
        = (schemeDef_148 V fun i => (ch i).matrixDef_746) ≫ polynomial_rings_eq_lem_934 := by
      rw [← Category.assoc, h_step_hyp_19616.w, Category.assoc, G.comp_eq, Category.assoc, hu]
    refine ⟨idealClosedDef_2 (∐ fun i => (ch i).schemeDef_56)
        ((Limits.Sigma.desc fun i => (ch i).val_fld_3492) ≫ G.idealSchemeDef_48)
        (Limits.Sigma.map fun i => (ch i).core_arithmetic_eq_lem_19028) h_step_hyp_51972 h_eq_hyp_6254 (h_step_hyp_59650 _ _ h_step_hyp_11020),
      Limits.Sigma.desc fun i => (ch i).val_fld_3492, ⟨?_⟩, h_step_hyp_28458, rfl, h_step_hyp_19616⟩
    have hpres : ∀ i, ∃ σ : (ch i).schemeDef_56 ⟶ schemeDef_222 k (ULift.{u, 0} (Fin (P.dim + N + 1))),
        IsClosedImmersion σ ∧
        σ ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin (P.dim + N + 1))) = (ch i).idealSchemeDef_48 ∧
        SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
          (P.val_fld_4398 + (N - r) + 1) := fun i => (ch i).presentation N (hN i)
    choose σ h_step_hyp_24262 h_step_hyp_34996 h_step_hyp_15322 using hpres
    have h_closed_hyp_90 : ∀ i, IsClosedImmersion (σ i) := h_step_hyp_24262
    have h_closed_hyp_42 :
        IsClosedImmersion (schemeDef_248 k (P.dim + N + 1) e (fun i => (ch i).schemeDef_56) σ) :=
      closed_prop_of_inj_lem k (P.dim + N + 1) e he (fun i => (ch i).schemeDef_56) σ
    have h_closed_hyp_74 :
        IsClosedImmersion (schemeDef_202 k (P.dim + N + 1) e (fun i => (ch i).schemeDef_56) σ) :=
      inferInstance
    refine ⟨P.val_fld_4398 + (N - r) + 1 + 1, P.dim + N + 1 + 1,
      schemeDef_202 k (P.dim + N + 1) e (fun i => (ch i).schemeDef_56) σ, by omega, by omega,
      h_closed_hyp_74, ?_, ?_⟩
    · refine schemes_curves_eq_of_scheme_lem_350 k (P.dim + N + 1) e (fun i => (ch i).schemeDef_56) σ _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (ch j).schemeDef_56) i ≫
          ((Limits.Sigma.desc fun j => (ch j).val_fld_3492) ≫ G.idealSchemeDef_48) =
          σ i ≫ schemesCurvesDef_584 k (ULift.{u, 0} (Fin (P.dim + N + 1)))
      simp [(ch i).comp_eq, h_step_hyp_34996 i]
    · exact schemes_curves_prop_of_closed_inj_lem polynomial_rings_eq_of_mvpoly_poly_lem_560 k (P.dim + N + 1)
        (P.val_fld_4398 + (N - r) + 1) e he (fun i => (ch i).schemeDef_56) σ h_step_hyp_15322
  · have h_step_hyp_29852 : IsPullback
        (Limits.Sigma.map fun i => (H.emb ∣_ H.schemeDef_56.basicOpen ((ch i).func)))
        (schemeDef_148 V fun i => (ch i).matrixDef_746)
        (schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) H.emb :=
      schemes_curves_prop_of_scheme_lem_164 H.emb
        (fun i => (H.schemeDef_56.basicOpen ((ch i).func)).toScheme)
        (fun i => ((ch i).matrixDef_746).toScheme)
        (fun i => H.emb ∣_ H.schemeDef_56.basicOpen ((ch i).func))
        (fun i => ((ch i).matrixDef_746).ι)
        (fun i => (H.schemeDef_56.basicOpen ((ch i).func)).ι)
        (fun i => (ch i).schemes_curves_prop_lem_410)
    have h_step_hyp_12068 : Smooth (schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) :=
      schemes_curves_prop_of_scheme_lem_30 _ fun i => inferInstance
    have h_finite_hyp_92 : LocallyOfFiniteType
        (schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) :=
      inferInstance
    have h_step_hyp_61238 : Flat (schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) :=
      schemes_curves_prop_of_scheme_lem_166 _ fun i => inferInstance
    have h_step_hyp_44470 : IsAffine (schemeSchemeDef_48 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) :=
      schemes_curves_prop_of_scheme_lem_262 H.schemeDef_56 _ fun i =>
        (isAffineOpen_top H.schemeDef_56).basicOpen ((ch i).func)
    have h_step_hyp_32980 :
        CompactSpace ↥(schemeSchemeDef_48 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) :=
      inferInstance
    have h_step_hyp_12524 : Smooth
        ((schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) ≫
          H.idealSchemeDef_48) := inferInstance
    have h_finite_hyp_62 : LocallyOfFiniteType
        ((schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) ≫
          H.idealSchemeDef_48) := inferInstance
    have h_step_hyp_16742 : QuasiCompact
        ((schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) ≫
          H.idealSchemeDef_48) := schemes_curves_prop_of_scheme_lem_338 ..
    have h_closed_hyp_130 : IsClosedImmersion
        (Limits.Sigma.map fun i => (H.emb ∣_ H.schemeDef_56.basicOpen ((ch i).func))) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        h_step_hyp_29852.flip H.closed_fld
    have h_step_hyp_5030 : QuasiCompact H.emb := inferInstance
    have h_step_hyp_18526 : QuasiCompact
        (Limits.Sigma.map fun i => (H.emb ∣_ H.schemeDef_56.basicOpen ((ch i).func))) :=
      schemes_curves_prop_of_scheme_lem_746 h_step_hyp_29852.flip
    have h_mem_hyp_490 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.schemeDef_56.basicOpen ((ch i).func))).ker
          = H.emb.ker.comap
            (schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) :=
      schemes_curves_eq_of_scheme_lem_1090 h_step_hyp_29852.flip
    have h_step_hyp_50168 : SchemesCurvesNs420
        (Limits.Sigma.map fun i => (H.emb ∣_ H.schemeDef_56.basicOpen ((ch i).func))).ker := by
      rw [h_mem_hyp_490]
      exact SchemesCurvesNs420.schemes_curves_prop_of_ideal_scheme_lem_542 H.val_fld_4150 _
    have h_eq_hyp_4236 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.schemeDef_56.basicOpen ((ch i).func))) ≫
          ((schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) ≫
            H.idealSchemeDef_48)
          = (schemeDef_148 V fun i => (ch i).matrixDef_746) ≫ polynomial_rings_eq_lem_934 := by
      rw [← Category.assoc, h_step_hyp_29852.w, Category.assoc, H.comp_eq]
    refine ⟨idealClosedDef_2
        (schemeSchemeDef_48 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func))
        ((schemeDef_148 H.schemeDef_56 fun i => H.schemeDef_56.basicOpen ((ch i).func)) ≫ H.idealSchemeDef_48)
        (Limits.Sigma.map fun i => (H.emb ∣_ H.schemeDef_56.basicOpen ((ch i).func)))
        h_step_hyp_50168 h_eq_hyp_4236 (h_step_hyp_59650 _ _ h_step_hyp_12524),
      schemeDef_148 H.schemeDef_56 (fun i => H.schemeDef_56.basicOpen ((ch i).func)), ⟨?_⟩, h_step_hyp_12068, rfl,
      h_step_hyp_29852⟩
    have h_closed_hyp_132 : ∀ i, IsClosedImmersion
        (schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) :=
      fun i => inferInstance
    have h_step_hyp_43662 : ∀ i,
        (schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            schemesCurvesDef_584 k (ULift.{u, 0} (Fin (Q.dim + 1)))
          = (H.schemeDef_56.basicOpen ((ch i).func)).ι ≫ H.idealSchemeDef_48 := by
      intro i
      rw [Category.assoc, schemes_curves_eq_lem_3318]
      exact schemes_curves_eq_of_closed_scheme_lem_10 k Q.dim Q.toAffine ((ch i).func) H.idealSchemeDef_48
        Q.val_fld_4614
    have h_step_hyp_16594 : ∀ i,
        SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u, 0} (Fin (Q.dim + 1))))
          (schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
            (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
          (Q.val_fld_4398 + 1) :=
      fun i => schemes_curves_prop_of_closed_scheme_lem_46 polynomial_rings_eq_of_mvpoly_poly_lem_560 k Q.dim Q.val_fld_4398 Q.toAffine
        ((ch i).func) Q.val_fld_1810
    have h_closed_hyp_102 : IsClosedImmersion
        (schemeDef_248 k (Q.dim + 1) e (fun i => (H.schemeDef_56.basicOpen ((ch i).func)).toScheme)
          (fun i => schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
            (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      closed_prop_of_inj_lem k (Q.dim + 1) e he
        (fun i => (H.schemeDef_56.basicOpen ((ch i).func)).toScheme)
        (fun i => schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
    have h_closed_hyp_54 : IsClosedImmersion
        (schemeDef_202 k (Q.dim + 1) e (fun i => (H.schemeDef_56.basicOpen ((ch i).func)).toScheme)
          (fun i => schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
            (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      inferInstance
    refine ⟨Q.val_fld_4398 + 1 + 1, Q.dim + 1 + 1,
      schemeDef_202 k (Q.dim + 1) e (fun i => (H.schemeDef_56.basicOpen ((ch i).func)).toScheme)
        (fun i => schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom),
      by omega, by omega, h_closed_hyp_54, ?_, ?_⟩
    · refine schemes_curves_eq_of_scheme_lem_350 k (Q.dim + 1) e
        (fun i => (H.schemeDef_56.basicOpen ((ch i).func)).toScheme)
        (fun i => schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (H.schemeDef_56.basicOpen ((ch j).func)).toScheme) i ≫
          ((schemeDef_148 H.schemeDef_56 fun j => H.schemeDef_56.basicOpen ((ch j).func)) ≫
            H.idealSchemeDef_48) =
          (schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
            (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            schemesCurvesDef_584 k (ULift.{u, 0} (Fin (Q.dim + 1)))
      rw [h_step_hyp_43662 i]
      simp
    · exact schemes_curves_prop_of_closed_inj_lem polynomial_rings_eq_of_mvpoly_poly_lem_560 k (Q.dim + 1) (Q.val_fld_4398 + 1) e he
        (fun i => (H.schemeDef_56.basicOpen ((ch i).func)).toScheme)
        (fun i => schemeClosedSchemeDef_4 k Q.dim Q.toAffine ((ch i).func) ≫
          (schemesCurvesDef_128 (schemesCurvesDef_370.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
        h_step_hyp_16594

theorem schemes_curves_prop_of_scheme_lem_434
    (hS : ClosedSchemeStruct6.{u}) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : SchemesCurvesStruct202.{u})
    (k : Type u) [Field k] [CharZero k]
    (h_step_hyp_59650 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → SchemesCurvesNs108 q [])
    (Y V : Scheme.{u}) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    (polynomial_rings_eq_lem_934 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_934] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_934]
    (G : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (P : SchemesCurvesNs562 G)
    (H : SchemesCurvesNs736 k V polynomial_rings_eq_lem_934) (Q : SchemesCurvesNs562 H)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ polynomial_rings_eq_lem_6492 = polynomial_rings_eq_lem_934) :
    ∃ (V'' : Scheme.{u}) (h_step_hyp_21826 : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType h_step_hyp_21826 ∧ AlgebraicGeometry.QuasiCompact h_step_hyp_21826 ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ polynomial_rings_eq_lem_934 = h_step_hyp_21826 ∧
      (∃ (G' : SchemesCurvesNs736 k V'' h_step_hyp_21826) (f : G'.schemeDef_56 ⟶ G.schemeDef_56),
        Nonempty (SchemesCurvesNs562 G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.idealSchemeDef_48 = G'.idealSchemeDef_48 ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : SchemesCurvesNs736 k V'' h_step_hyp_21826) (g : H'.schemeDef_56 ⟶ H.schemeDef_56),
        Nonempty (SchemesCurvesNs562 H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.idealSchemeDef_48 = H'.idealSchemeDef_48 ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have h_step_hyp_51900 : CompactSpace ↥V := inferInstance
  have hch : ∀ y : ↥V, Nonempty (SchemeStruct28 P H u r y) := fun y =>
    schemes_curves_prop_of_scheme_lem_574 hS polynomial_rings_eq_of_mvpoly_poly_lem_560 k Y V polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934 G P H u r hu y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ↥V => ((((hch y).some.matrixDef_746) : V.Opens) : Set ↥V))
    (fun y => ((hch y).some.matrixDef_746).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, (hch x).some.mem_domain⟩)
  have hfin : Fintype { y : ↥V // y ∈ t } := FinsetCoe.fintype t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : { y : ↥V // y ∈ t }, ((hch i.1).some).threshold ≤ N :=
    ⟨Finset.univ.sup fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold,
      fun i => Finset.le_sup
        (f := fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold) (Finset.mem_univ i)⟩
  refine schemes_curves_prop_of_scheme_lem_180 polynomial_rings_eq_of_mvpoly_poly_lem_560 k h_step_hyp_59650 Y V polynomial_rings_eq_lem_6492 polynomial_rings_eq_lem_934 G P H Q u r hu
    { y : ↥V // y ∈ t } (fun i => i.1) (fun i => (hch i.1).some) N hN ?_
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

end SchemesCurvesNs936

end
