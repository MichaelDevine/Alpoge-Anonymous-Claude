module

public import Proofs.CombinatoricsGraph.FieldCombinatoricsGraphPred4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CombinatoricsGraphAbs

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field.CombinatoricsGraphNs216
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field CombinatoricsGraphNs48

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem combinatorics_graph_eq_of_zmod_lem_104 {h N : ℕ} [NeZero h] [NeZero N] {v v' : convexMeasureDef_696 D (h ^ 2)} {y y' : convexMeasureDef_696 D N}
    (he : (fun j => (((v j).val * N + (y j).val : ℕ) : ZMod (N * h ^ 2))) =
      fun j => (((v' j).val * N + (y' j).val : ℕ) : ZMod (N * h ^ 2))) : v = v' ∧ y = y' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have k : ∀ j, v j = v' j ∧ y j = y' j := fun j => by
    have e := congrFun he j
    have := ConvexMeasureNs2150.convex_measure_eq_of_zmod_lem_24 (ConvexMeasureNs2150.combinatorics_graph_lt_lem_484 (ZMod.val_lt (v j)) (y j).val_lt)
      (ConvexMeasureNs2150.combinatorics_graph_lt_lem_484 (ZMod.val_lt (v' j)) (y' j).val_lt) e
    obtain ⟨h1, h2⟩ := ConvexMeasureNs2150.combinatorics_graph_prop_of_abs_sum_lem_8 hN (y j).val_lt (y' j).val_lt this
    exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩
  exact ⟨funext fun j => (k j).1, funext fun j => (k j).2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q val_fld_1148 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (val_fld_1148 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

theorem core_arithmetic_eq_of_zmod_lem_140 (X : towerBound → ∀ α, convexMeasureDef_696 D (q α)) (Rx : towerBound → ∀ α, Γ α)
    (U : towerBound → ∀ α, convexMeasureDef_696 D (val_fld_1148 α)) (V₀ : towerBound → ∀ _ : ι, convexMeasureDef_696 D (h ^ 2)) (H : towerBound → ∀ _ : ι, convexMeasureDef_696 D h)
    (Lt : towerBound → ∀ α, convexMeasureDef_696 D (n α)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 D (n α))
    (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt))) Y₀))) :
    MatrixLinearNs1134 (fun ω α => (X ω α, IsCombinatoricsGraphPropPred4 (fun _ => h) n V₀ Y₀ ω α)) := by
  let artinGaloisDef_864 : ∀ α, convexMeasureDef_696 D (h ^ 2) → convexMeasureDef_696 D (n α) → convexMeasureDef_696 D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, convexMeasureDef_696 D (q α)) × (∀ α, Γ α)) × (((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × ((∀ _ : ι, convexMeasureDef_696 D (h ^ 2)) ×
      ((∀ _ : ι, convexMeasureDef_696 D h) × (∀ α, convexMeasureDef_696 D (n α))))) × (∀ α, convexMeasureDef_696 D (n α))) →
      (∀ α, convexMeasureDef_696 D (q α) × convexMeasureDef_696 D (n α * h ^ 2)) × ((∀ α, Γ α) × ((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) ×
        ((∀ _ : ι, convexMeasureDef_696 D h) × (∀ α, convexMeasureDef_696 D (n α))))) := fun p =>
    (fun α => (p.1.1 α, artinGaloisDef_864 α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, polynomial_rings_eq_lem_2610, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_hyp_30788, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_log_height_hyp, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ polynomial_rings_eq_lem_2610 α = h_step_hyp_30788 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := combinatorics_graph_eq_of_zmod_lem_104 e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_eq_hyp_9068 : polynomial_rings_eq_lem_2610 = h_step_hyp_30788 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu h_log_height_hyp hl hx h_eq_hyp_9068 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 core_arithmetic_eq_lem_15176 (Equiv.ofBijective f hf))

theorem core_arithmetic_eq_of_zmod_lem_88 (b : Module.Basis D ℤ O) (π : O) (X : towerBound → ∀ α, convexMeasureDef_696 D (q α)) (Rx : towerBound → ∀ α, Γ α)
    (U : towerBound → ∀ α, convexMeasureDef_696 D (val_fld_1148 α)) (V₀ : towerBound → ∀ _ : ι, convexMeasureDef_696 D (h ^ 2)) (H : towerBound → ∀ _ : ι, convexMeasureDef_696 D h)
    (Lt : towerBound → ∀ α, convexMeasureDef_696 D (n α)) (Y₀ : towerBound → ∀ α, convexMeasureDef_696 D (n α))
    (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H Lt))) Y₀))) :
    MatrixLinearNs1134 (fun ω α => (IsCombinatoricsGraphPropPred22 b q val_fld_1148 (fun _ => h) n (fun _ => π) X U (IsCombinatoricsGraphPropPred4 (fun _ => h) n V₀ Y₀) ω α,
      U ω α - zmodDef_370 b (val_fld_1148 α) (π * core_arithmetic_iff_lem_206 b (IsCombinatoricsGraphPropPred4 (fun _ => h) n V₀ Y₀ ω α)),
      IsCombinatoricsGraphPropPred4 (fun _ => h) n V₀ Y₀ ω α)) := by
  let artinGaloisDef_864 : ∀ α, convexMeasureDef_696 D (h ^ 2) → convexMeasureDef_696 D (n α) → convexMeasureDef_696 D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, convexMeasureDef_696 D (q α)) × (∀ α, Γ α)) × (((∀ α, convexMeasureDef_696 D (val_fld_1148 α)) × ((∀ _ : ι, convexMeasureDef_696 D (h ^ 2)) ×
      ((∀ _ : ι, convexMeasureDef_696 D h) × (∀ α, convexMeasureDef_696 D (n α))))) × (∀ α, convexMeasureDef_696 D (n α))) →
      (∀ α, convexMeasureDef_696 D (q α) × convexMeasureDef_696 D (val_fld_1148 α) × convexMeasureDef_696 D (n α * h ^ 2)) × ((∀ α, Γ α) ×
        ((∀ _ : ι, convexMeasureDef_696 D h) × (∀ α, convexMeasureDef_696 D (n α)))) := fun p =>
    (fun α => (p.1.1 α + zmodDef_370 b (q α) (π * core_arithmetic_iff_lem_206 b (artinGaloisDef_864 α (p.2.1.2.1 α) (p.2.2 α))) -
        zmodDef_370 b (q α) (core_arithmetic_iff_lem_206 b (p.2.1.1 α)),
      p.2.1.1 α - zmodDef_370 b (val_fld_1148 α) (π * core_arithmetic_iff_lem_206 b (artinGaloisDef_864 α (p.2.1.2.1 α) (p.2.2 α))),
      artinGaloisDef_864 α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, polynomial_rings_eq_lem_2610, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_hyp_30788, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, h_log_height_hyp, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ polynomial_rings_eq_lem_2610 α = h_step_hyp_30788 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, combinatoricsGraphDef_120, zmodDef_270⟩ := e
        obtain ⟨e1, e2⟩ := combinatorics_graph_eq_of_zmod_lem_104 zmodDef_270
        rw [e1, e2] at eZ combinatoricsGraphDef_120
        have norm_sum_le_lem_4 := sub_left_inj.1 combinatoricsGraphDef_120
        rw [norm_sum_le_lem_4] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), norm_sum_le_lem_4, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have h_eq_hyp_9068 : polynomial_rings_eq_lem_2610 = h_step_hyp_30788 := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr h_log_height_hyp hl hx hu h_eq_hyp_9068 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 core_arithmetic_eq_lem_15176 (Equiv.ofBijective f hf))

end AnalyticZeroFree.Field.CombinatoricsGraphNs216
