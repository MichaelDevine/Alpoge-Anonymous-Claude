module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ArtinGalois.ArtinGaloisNs2598SumExists78
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1888

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_lem_876 : ∀ inf_place_fld_8 : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ r : ℕ, E.SchemesCurvesNs40 m r q' → ∀ k : κ, ∃ Ê : towerBound → convexMeasureDef_696 E.w.D (E.P ^ r),
      MatrixLinearNs1134 (fun o => (Ê o, (fun k' => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k' o), fun b : {b : ι // b ≠ core_arithmetic_eq_lem_17920 k} => artinGaloisDef_1172 b.1 o)) ∧
      card_abs_prod_le_lem (fun o => Ê o ≠ E.tensor_liouville_le_lem_2 r (X k) o) ≤ E.sc.τ / 8 := by
  intro inf_place_fld_8
  obtain ⟨c, hc⟩ := SchemesCurvesNs564.artin_galois_ne_lem_10 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF r hS k
  obtain ⟨hU, hV⟩ := core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF
  have hU' : MatrixLinearNs1134 (fun o => (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k) o, ((fun k' => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k' o),
      fun b : {b : ι // b ≠ core_arithmetic_eq_lem_17920 k} => artinGaloisDef_1172 b.1 o))) := by
    have h1 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
      ((Equiv.prodCongr (Equiv.piSplitAt (core_arithmetic_eq_lem_17920 k) fun _ : ι => convexMeasureDef_696 E.w.D q') (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
    exact h1
  obtain ⟨W, hWU, hW⟩ := hc E hE r q' (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k))
    (fun o => ((fun k' => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k' o), fun b : {b : ι // b ≠ core_arithmetic_eq_lem_17920 k} => artinGaloisDef_1172 b.1 o)) hU' hS.2.1
  let G : ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k} → convexMeasureDef_696 E.w.D q')) → convexMeasureDef_696 E.w.D (E.P ^ r) :=
    fun v => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (E.P ^ r) (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (v.1 k))
  let e : convexMeasureDef_696 E.w.D (E.P ^ r) × ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k} → convexMeasureDef_696 E.w.D q')) ≃
      convexMeasureDef_696 E.w.D (E.P ^ r) × ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k} → convexMeasureDef_696 E.w.D q')) :=
    { toFun := fun p => (p.1 + G p.2, p.2)
      invFun := fun p => (p.1 - G p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun o => W o + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k) o, ?_, ?_⟩
  · exact PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hWU e
  · have hk := (hV k).2.2 r
    have h0 := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_3616 fun o => W o ≠ E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) o
    have hle := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_le_lem_1206 (A := fun o => W o + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k) o ≠ E.tensor_liouville_le_lem_2 r (X k) o)
      (B := fun o => W o ≠ E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) o)
      (C := fun o => E.tensor_liouville_le_lem_2 r (X k) o ≠ E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 (core_arithmetic_eq_lem_17920 k)) o + E.tensor_liouville_le_lem_2 r (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k) o)
      (fun o hB hC hA => by
        push_neg at hB hC
        exact hA (by rw [hB, hC]))
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs1888

end
