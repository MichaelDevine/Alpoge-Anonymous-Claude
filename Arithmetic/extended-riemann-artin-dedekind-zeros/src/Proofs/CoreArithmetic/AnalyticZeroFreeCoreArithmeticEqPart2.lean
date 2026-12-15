module

public import Proofs.CombinatoricsGraph.AnalyticZeroFreeArtinGaloisPred10
public import Proofs.ConvexMeasure.ConvexMeasureNs2150CombinatoricsGraphAbs

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3052

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → WittSubspaceNs8 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (S α).convex_measure_eq_lem_2594} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem core_arithmetic_eq_of_zmod_lem_126 {h D : ℕ} [NeZero h] [NeZero D] [NeZero (D * h ^ 2)] {v v' : ZMod (h ^ 2)}
    {y y' : ZMod D}
    (he : ((v.val * D + y.val : ℕ) : ZMod (D * h ^ 2)) = ((v'.val * D + y'.val : ℕ) : ZMod (D * h ^ 2))) :
    v = v' ∧ y = y' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have := ConvexMeasureNs2150.convex_measure_eq_of_zmod_lem_24 (ConvexMeasureNs2150.combinatorics_graph_lt_lem_484 (ZMod.val_lt v) y.val_lt)
    (ConvexMeasureNs2150.combinatorics_graph_lt_lem_484 (ZMod.val_lt v') y'.val_lt) he
  obtain ⟨h1, h2⟩ := ConvexMeasureNs2150.combinatorics_graph_prop_of_abs_sum_lem_8 hD y.val_lt y'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem core_arithmetic_eq_of_zmod_lem_54 {h D : ℕ} [NeZero h] [NeZero D] {a a' : ZMod h} {l l' : ZMod D} (y : ZMod D)
    (he : ((a.val * D + l.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D)) =
      ((a'.val * D + l'.val : ℕ) : ZMod (h * D)) - ((y.val : ℕ) : ZMod (h * D))) : a = a' ∧ l = l' := by
  have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne _)
  have matrix_linear_eq_zero_lem_1192 := sub_left_inj.1 he
  have hlt : ∀ {b x : ℕ}, b < h → x < D → b * D + x < h * D := fun hb hx => by
    rw [mul_comm h]; exact ConvexMeasureNs2150.combinatorics_graph_lt_lem_484 hb hx
  have := ConvexMeasureNs2150.convex_measure_eq_of_zmod_lem_24 (hlt a.val_lt l.val_lt) (hlt a'.val_lt l'.val_lt) matrix_linear_eq_zero_lem_1192
  obtain ⟨h1, h2⟩ := ConvexMeasureNs2150.combinatorics_graph_prop_of_abs_sum_lem_8 hD l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

private theorem core_arithmetic_eq_of_zmod_lem_140 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (U : towerBound → ∀ α, ZMod (ST.val_fld_1148 α))
    (V₀ : towerBound → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : towerBound → ∀ _ : σ, ZMod ST.h) (L : towerBound → ∀ α, ZMod (ST.D α))
    (Y₀ : towerBound → ∀ α, ZMod (ST.D α)) (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀))) :
    MatrixLinearNs1134 (fun ω α => (X ω α, IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.val_fld_1148 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.val_fld_1148 α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.1 α).val * ST.D α + (p.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))),
      (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, polynomial_rings_eq_lem_2610, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_hyp_30788, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_log_height_hyp, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ polynomial_rings_eq_lem_2610 α = h_step_hyp_30788 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := core_arithmetic_eq_of_zmod_lem_126 e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_eq_hyp_9068 : polynomial_rings_eq_lem_2610 = h_step_hyp_30788 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu h_log_height_hyp hl hx h_eq_hyp_9068 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 core_arithmetic_eq_lem_15176 (Equiv.ofBijective f hf))

private theorem core_arithmetic_eq_of_zmod_lem_88 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (U : towerBound → ∀ α, ZMod (ST.val_fld_1148 α))
    (V₀ : towerBound → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : towerBound → ∀ _ : σ, ZMod ST.h) (L : towerBound → ∀ α, ZMod (ST.D α))
    (Y₀ : towerBound → ∀ α, ZMod (ST.D α)) (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀))) :
    MatrixLinearNs1134 (fun ω α => (IsCombinatoricsGraphPropPred22 q ST.val_fld_1148 (fun _ => ST.h) ST.D P X U (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀) ω α,
      U ω α - ((P * (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀ ω α).val : ℕ) : ZMod (ST.val_fld_1148 α)),
      IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀ ω α)) := by
  let artinGaloisDef_864 : ∀ α, ZMod (ST.h ^ 2) → ZMod (ST.D α) → ZMod (ST.D α * ST.h ^ 2) := fun α a b =>
    ((a.val * ST.D α + b.val : ℕ) : ZMod (ST.D α * ST.h ^ 2))
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.val_fld_1148 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.val_fld_1148 α) × ZMod (ST.D α * ST.h ^ 2)) × ((∀ α, Fin (v α)) ×
        ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α)))) := fun p =>
    (fun α => (p.1.1 α + ((P * (artinGaloisDef_864 α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (q α)) -
        (((p.2.1.1 α).val : ℕ) : ZMod (q α)),
      p.2.1.1 α - ((P * (artinGaloisDef_864 α (p.2.1.2.1 α) (p.2.2 α)).val : ℕ) : ZMod (ST.val_fld_1148 α)),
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
        obtain ⟨e1, e2⟩ := core_arithmetic_eq_of_zmod_lem_126 zmodDef_270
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
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 core_arithmetic_eq_lem_15176 (Equiv.ofBijective f hf))

private theorem combinatorics_graph_eq_lem_5946 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (U : towerBound → ∀ α, ZMod (ST.val_fld_1148 α))
    (V₀ : towerBound → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : towerBound → ∀ _ : σ, ZMod ST.h) (L : towerBound → ∀ α, ZMod (ST.D α))
    (Y₀ : towerBound → ∀ α, ZMod (ST.D α)) (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀))) :
    MatrixLinearNs1134 (fun ω α => (X ω α, IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H L Y₀ ω α)) := by
  let f : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (ST.val_fld_1148 α)) × ((∀ _ : σ, ZMod (ST.h ^ 2)) ×
      ((∀ _ : σ, ZMod ST.h) × (∀ α, ZMod (ST.D α))))) × (∀ α, ZMod (ST.D α))) →
      (∀ α, ZMod (q α) × ZMod (ST.h * ST.D α)) × ((∀ α, Fin (v α)) × ((∀ α, ZMod (ST.val_fld_1148 α)) ×
        ((∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ α, ZMod (ST.D α))))) := fun p =>
    (fun α => (p.1.1 α, (((p.2.1.2.2.1 α).val * ST.D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (ST.h * ST.D α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, polynomial_rings_eq_lem_2610, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_step_hyp_30788, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_eq_hyp_9068, hy⟩ := he
      subst hr hu h_eq_hyp_9068 hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := core_arithmetic_eq_of_zmod_lem_54 (y α) e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_step_hyp_32114 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx h_step_hyp_32114 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib,
        Finset.prod_pow]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 core_arithmetic_eq_lem_15176 (Equiv.ofBijective f hf))

theorem core_arithmetic_prop_of_zmod_lem_42 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (U : towerBound → ∀ α, ZMod (ST.val_fld_1148 α))
    (V₀ : towerBound → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : towerBound → ∀ _ : σ, ZMod ST.h) (L : towerBound → ∀ α, ZMod (ST.D α))
    (Y₀ : towerBound → ∀ α, ZMod (ST.D α)) (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀))) :
    let IsArtinGaloisLtPred22 := IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := IsCombinatoricsGraphPropPred22 q ST.val_fld_1148 (fun _ => ST.h) ST.D P X U IsArtinGaloisLtPred22
    let U₀ : towerBound → ∀ α, ZMod (ST.val_fld_1148 α) := fun ω α => U ω α - ((P * (IsArtinGaloisLtPred22 ω α).val : ℕ) : ZMod (ST.val_fld_1148 α))
    MatrixLinearNs1134 (fun ω α => (Z ω α, U₀ ω α, IsArtinGaloisLtPred22 ω α)) ∧ MatrixLinearNs1134 U₀ ∧
      (∀ α, IsConvexMeasureEqPred184 (fun ω => X ω α) (fun ω => (Z ω α, U₀ ω α, IsArtinGaloisLtPred22 ω α))) ∧
      (∀ α, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X ω α) (fun ω => IsArtinGaloisLtPred22 ω α))) ∧
      ∀ α, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (fun ω => X ω α) ω ≠ core_arithmetic_iff_lem_206 (fun ω => Z ω α) ω + core_arithmetic_iff_lem_206 (fun ω => U₀ ω α) ω) ≤
        4 * (sc.T ^ 40)⁻¹ := by
  intro IsArtinGaloisLtPred22 Z U₀
  have hT : MatrixLinearNs1134 (fun ω α => (Z ω α, U₀ ω α, IsArtinGaloisLtPred22 ω α)) := core_arithmetic_eq_of_zmod_lem_88 ST X Rx U V₀ H L Y₀ core_arithmetic_eq_lem_15176
  have hXY : MatrixLinearNs1134 (fun ω α => (X ω α, IsArtinGaloisLtPred22 ω α)) := core_arithmetic_eq_of_zmod_lem_140 ST X Rx U V₀ H L Y₀ core_arithmetic_eq_lem_15176
  have h_step_hyp_2584 : MatrixLinearNs1134 U := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 core_arithmetic_eq_lem_15176))
  have k : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (IsArtinGaloisLtPred22 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [Z, IsCombinatoricsGraphPropPred22]
    ring
  refine ⟨hT, ?_, ?_, fun α => (convex_measure_iff_lem_316.1 hXY).1 α, ?_⟩
  · let e : (∀ α, ZMod (q α) × ZMod (ST.val_fld_1148 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.val_fld_1148 α)) × (∀ α, ZMod (q α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t => (fun α => (t α).2.1, fun α => ((t α).1, (t α).2.2))
        invFun := fun p α => ((p.2 α).1, p.1 α, (p.2 α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hT e)
  · intro α ω ω' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨eZ, combinatoricsGraphDef_120, zmodDef_270⟩ := he
    have hU : U ω α = U ω' α := by
      have h1 : U ω α = U₀ ω α + ((P * (IsArtinGaloisLtPred22 ω α).val : ℕ) : ZMod (ST.val_fld_1148 α)) := (sub_add_cancel _ _).symm
      have h2 : U ω' α = U₀ ω' α + ((P * (IsArtinGaloisLtPred22 ω' α).val : ℕ) : ZMod (ST.val_fld_1148 α)) := (sub_add_cancel _ _).symm
      rw [h1, h2, combinatoricsGraphDef_120, zmodDef_270]
    show X ω α = X ω' α
    rw [k ω α, k ω' α, eZ, hU, zmodDef_270]
  · intro α
    have h_step_hyp_26140 : MatrixLinearNs1134 (fun ω => Z ω α) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 ((convex_measure_iff_lem_316.1 hT).1 α)
    have h_step_hyp_4644 : MatrixLinearNs1134 (fun ω => U ω α) := (convex_measure_iff_lem_316.1 h_step_hyp_2584).1 α
    have hPN : (0 : ℝ) < (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) :=
      mul_pos (by exact_mod_cast P.2.pos) (by exact_mod_cast NeZero.pos _)
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ ST.val_fld_1148 α := Nat.cast_nonneg _
    have h1 : (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ 40)⁻¹ * ST.val_fld_1148 α :=
      calc (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ 4 * (P : ℝ) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by linarith
        _ ≤ ST.sc'.τ * ST.val_fld_1148 α := ST.prop_fld_392 α
        _ ≤ (sc.T ^ 40)⁻¹ * ST.val_fld_1148 α := mul_le_mul_of_nonneg_right ST.τ''.2.2.2 polynomial_rings_eq_lem_1442
    have hpos : 0 < sc.T ^ 40 := by
      rcases (show (0 : ℝ) ≤ sc.T ^ 40 by positivity).lt_or_eq with hlt | heq
      · exact hlt
      · rw [← heq, inv_zero, zero_mul] at h1
        linarith
    have h2 : (ST.val_fld_1148 α : ℝ) ≤ (sc.T ^ 40)⁻¹ * q α := by
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      exact ST.prop_fld_2316 α
    have hb := ConvexMeasureNs2150.zmod_ne_lem_40 (P := (P : ℕ)) (Y := fun ω => IsArtinGaloisLtPred22 ω α) h_step_hyp_26140 h_step_hyp_4644 (fun ω => k ω α) h1 h2
    have hi : (0 : ℝ) ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.2 hpos.le
    exact hb.trans (by linarith)

theorem core_arithmetic_eq_of_zmod_lem_230 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (U : towerBound → ∀ α, ZMod (ST.val_fld_1148 α))
    (V₀ : towerBound → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : towerBound → ∀ _ : σ, ZMod ST.h) (L : towerBound → ∀ α, ZMod (ST.D α))
    (Y₀ : towerBound → ∀ α, ZMod (ST.D α)) (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀))) :
    MatrixLinearNs1134 (IsArtinGaloisPropPred10 ST V₀ H L) ∧ ∀ α, card_abs_prod_le_lem (fun ω => IsCombinatoricsGraphPropPred18 (fun _ => ST.h) ST.D (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀)
      (IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H L Y₀) ω α ≠ IsArtinGaloisPropPred10 ST V₀ H L ω α) ≤ 2 / ST.h := by
  have hG : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 core_arithmetic_eq_lem_15176)
  refine ⟨ConvexMeasureNs2150.zmod_eq_lem_598 hG, fun α => ?_⟩
  have h_step_hyp_7690 : MatrixLinearNs1134 H := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hG))
  have hH : MatrixLinearNs1134 (fun ω => H ω α) := (convex_measure_iff_lem_316.1 h_step_hyp_7690).1 α
  have hb := ConvexMeasureNs2150.zmod_ne_lem_92 (D := ST.D α) (V₀ := fun ω => V₀ ω α) (L := fun ω => L ω α)
    (Y₀ := fun ω => Y₀ ω α) hH
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  exact hb.trans (div_le_div_of_nonneg_right (by norm_num) hh.le)

theorem core_arithmetic_prop_of_zmod_lem_30 (ST : ArtinGaloisNs2076 w sc g S hi q J P s cS) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (X : towerBound → ∀ α, ZMod (q α)) (Rx : towerBound → ∀ α, Fin (v α)) (U : towerBound → ∀ α, ZMod (ST.val_fld_1148 α))
    (V₀ : towerBound → ∀ _ : σ, ZMod (ST.h ^ 2)) (H : towerBound → ∀ _ : σ, ZMod ST.h) (L : towerBound → ∀ α, ZMod (ST.D α))
    (Y₀ : towerBound → ∀ α, ZMod (ST.D α)) (core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X Rx) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 V₀ (mvpoly_poly_eq_lem_28 H L))) Y₀)))
    (h_step_hyp_570 : convexMeasureDef_312)
    (h_step_hyp_32206 : convex_measure_eq_lem_1760 h_step_hyp_570 (IsCombinatoricsGraphPropPred22 q ST.val_fld_1148 (fun _ => ST.h) ST.D P X U (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀)) =
      IsCombinatoricsGraphPropPred22 q ST.val_fld_1148 (fun _ => ST.h) ST.D P X U (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀))
    (h_step_hyp_23708 : convex_measure_eq_lem_1760 h_step_hyp_570 U = U) (h_step_hyp_30960 : convex_measure_eq_lem_1760 h_step_hyp_570 (IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H L Y₀) = IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H L Y₀)
    (h_step_hyp_60038 : convex_measure_eq_lem_1760 h_step_hyp_570 (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀) =
      IsCombinatoricsGraphPropPred18 (fun _ => ST.h) ST.D (IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀) (IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H L Y₀)) :
    MatrixLinearNs1134 (fun ω α => (X ω α, IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H L Y₀ ω α)) ∧
      ∀ α, card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 h_step_hyp_570 X ω α ≠ mvpolyPolyDef_12 (fun ω => X ω α)
        (fun ω => -((P : ℤ) * ((IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H L Y₀ ω α).val : ℤ))) ω) ≤ 1 / ST.h := by
  refine ⟨combinatorics_graph_eq_lem_5946 ST X Rx U V₀ H L Y₀ core_arithmetic_eq_lem_15176, fun α => ?_⟩
  have h_step_hyp_47370 : MatrixLinearNs1134 (fun ω => IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀ ω α) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 ((convex_measure_iff_lem_316.1 (core_arithmetic_eq_of_zmod_lem_140 ST X Rx U V₀ H L Y₀ core_arithmetic_eq_lem_15176)).1 α)
  set IsArtinGaloisLtPred22 := IsCombinatoricsGraphPropPred4 (fun _ => ST.h) ST.D V₀ Y₀ with h_step_hyp_5208
  set W := IsCombinatoricsGraphPropPred8 (fun _ => ST.h) ST.D H L Y₀ with hW
  set Z := IsCombinatoricsGraphPropPred22 q ST.val_fld_1148 (fun _ => ST.h) ST.D P X U IsArtinGaloisLtPred22 with IsConvexMeasureExistsPred82
  have k : ∀ ω, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (IsArtinGaloisLtPred22 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω
    rw [IsConvexMeasureExistsPred82]
    simp only [IsCombinatoricsGraphPropPred22]
    ring
  have hX' : ∀ ω, convex_measure_eq_lem_1760 h_step_hyp_570 X ω α = X ω α + (((P : ℕ) * (IsArtinGaloisLtPred22 ω α).val : ℕ) : ZMod (q α)) -
      (((P : ℕ) * (IsArtinGaloisLtPred22 ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2))).val : ℕ) : ZMod (q α)) := by
    intro ω
    have eZ : Z (h_step_hyp_570.1.symm ω) α = Z ω α := congrFun (congrFun h_step_hyp_32206 ω) α
    have combinatoricsGraphDef_120 : U (h_step_hyp_570.1.symm ω) α = U ω α := congrFun (congrFun h_step_hyp_23708 ω) α
    have zmodDef_270 : IsArtinGaloisLtPred22 (h_step_hyp_570.1.symm ω) α = IsArtinGaloisLtPred22 ω α + (((W ω α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)) :=
      congrFun (congrFun h_step_hyp_60038 ω) α
    show X (h_step_hyp_570.1.symm ω) α = _
    rw [k (h_step_hyp_570.1.symm ω), eZ, combinatoricsGraphDef_120, zmodDef_270, k ω]
    ring
  have hh : (0 : ℝ) < ST.h := by exact_mod_cast NeZero.pos ST.h
  have hM : ((ST.h * ST.D α : ℕ) : ℝ) ≤ 1 / ST.h * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
    rw [show ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) = ST.h * ((ST.h * ST.D α : ℕ) : ℝ) by push_cast; ring,
      ← mul_assoc, one_div_mul_cancel hh.ne', one_mul]
  have hb := ConvexMeasureNs2150.convex_measure_ne_of_abs_lem (X := fun ω => X ω α) (X' := fun ω => convex_measure_eq_lem_1760 h_step_hyp_570 X ω α)
    (W := fun ω => W ω α) h_step_hyp_47370 hX' hM
  convert hb using 6
  push_cast
  ring

end AnalyticZeroFree
