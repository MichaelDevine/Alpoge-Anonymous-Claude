module
public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ConvexMeasure.ArtinGaloisNs764ConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs616
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 AnalyticZeroFree AnalyticZeroFree.Field

theorem convex_measure_prop_lem_1490 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q q' : ι → ℕ}
    [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (Θ : ι → Type) [∀ z, Fintype (Θ z)] [∀ z, Nonempty (Θ z)]
    (f : ∀ z, convexMeasureDef_696 D (q z) → Θ z → convexMeasureDef_696 D (q' z))
    (hf : ∀ z (X : towerBound → convexMeasureDef_696 D (q z)) (W : towerBound → Θ z) {Γ : Type} [Fintype Γ] (V : towerBound → Γ),
      MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X W) V) → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => f z (X o) (W o)) V))
    (X : ∀ z, towerBound → convexMeasureDef_696 D (q z)) (hX : MatrixLinearNs1134 (fun o z => X z o)) :
    ∃ W : ∀ z, towerBound → Θ z, MatrixLinearNs1134 (fun o z => (X z o, W z o)) ∧ MatrixLinearNs1134 (fun o z => f z (X z o) (W z o)) := by
  classical
  obtain ⟨CoreArithmeticNs2910, h_eq_hyp_7034⟩ := ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := ∀ z, Θ z) (fun o z => X z o) hX
  let e : (∀ z, convexMeasureDef_696 D (q z)) × (∀ z, Θ z) ≃ ∀ z, convexMeasureDef_696 D (q z) × Θ z :=
    { toFun := fun p z => (p.1 z, p.2 z)
      invFun := fun p => (fun z => (p z).1, fun z => (p z).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_le_hyp_4652 : MatrixLinearNs1134 (fun o z => (X z o, CoreArithmeticNs2910 o z)) := convex_measure_eq_lem_4042 h_eq_hyp_7034 e
  refine ⟨fun z o => CoreArithmeticNs2910 o z, h_le_hyp_4652, ?_⟩
  have hE : ∀ z, MatrixLinearNs1134 (fun o => (X z o, CoreArithmeticNs2910 o z)) := (convex_measure_iff_lem_316.mp h_le_hyp_4652).1
  have h_step_hyp_48842 : ∀ z, CoreArithmeticNs118 (fun p : convexMeasureDef_696 D (q z) × Θ z => f z p.1 p.2) := by
    intro z c
    have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (X z) (fun o => CoreArithmeticNs2910 o z)) (fun _ : towerBound => ())) :=
      convex_measure_eq_lem_4042 (hE z) (Equiv.prodPUnit _).symm
    have h2 := convex_measure_eq_lem_6298 (hf z (X z) (fun o => CoreArithmeticNs2910 o z) (fun _ : towerBound => ()) h1)
    have h3 := h2.2 c
    have h4 := convex_measure_eq_lem_1192 (hE z) (fun p => f z p.1 p.2 = c)
    have h5 : ComplexAnalyticNs196.card_abs_prod_le_lem (fun p : convexMeasureDef_696 D (q z) × Θ z => f z p.1 p.2 = c) =
        1 / Fintype.card (convexMeasureDef_696 D (q' z)) := h4.symm.trans h3
    simp only [ComplexAnalyticNs196.card_abs_prod_le_lem] at h5
    have hΓ : (0 : ℝ) < Fintype.card (convexMeasureDef_696 D (q z) × Θ z) := by exact_mod_cast Fintype.card_pos
    have hΔ : (0 : ℝ) < Fintype.card (convexMeasureDef_696 D (q' z)) := by exact_mod_cast Fintype.card_pos
    rw [div_eq_div_iff hΓ.ne' hΔ.ne', one_mul] at h5
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have core_arithmetic_eq_lem_23628 : ((Finset.univ.filter fun p : convexMeasureDef_696 D (q z) × Θ z => f z p.1 p.2 = c).card : ℝ) *
        Fintype.card (convexMeasureDef_696 D (q' z)) = Fintype.card (convexMeasureDef_696 D (q z) × Θ z) := by
      convert h5 using 4
      ext p
      simp only [Finset.mem_filter]
    exact_mod_cast core_arithmetic_eq_lem_23628
  have hG : CoreArithmeticNs118 (fun p : (∀ z, convexMeasureDef_696 D (q z) × Θ z) => fun z => f z (p z).1 (p z).2) := by
    intro c
    have e2 : {p : ∀ z, convexMeasureDef_696 D (q z) × Θ z // (fun z => f z (p z).1 (p z).2) = c} ≃
        ∀ z, {b : convexMeasureDef_696 D (q z) × Θ z // f z b.1 b.2 = c z} :=
      (Equiv.subtypeEquivRight (fun p => funext_iff)).trans
        (Equiv.subtypePiEquivPi (β := fun z => convexMeasureDef_696 D (q z) × Θ z) (p := fun z b => f z b.1 b.2 = c z))
    rw [Nat.card_congr e2, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => h_step_hyp_48842 z (c z)
  exact MatrixLinearNs1134.comp h_le_hyp_4652 hG

end ArtinDedekindLSeries.SchemesCurvesNs564.ConvexMeasureNs616

end
