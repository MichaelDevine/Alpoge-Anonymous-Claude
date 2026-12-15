module
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618BoxConvexMeasureLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem core_arithmetic_prop_lem_3750 {α β γ : Type} {A : towerBound → α} {B : towerBound → β} {Z : towerBound → γ} (ha : IsConvexMeasureEqPred184 A Z)
    (hb : IsConvexMeasureEqPred184 B Z) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 A B) Z :=
  fun ω ω' e => Prod.ext (ha ω ω' e) (hb ω ω' e)

theorem core_arithmetic_prop_lem_2654 {α β γ : Type} {A : towerBound → α} {B : towerBound → β} {Z : towerBound → γ} (h₁ : IsConvexMeasureEqPred184 A B)
    (h₂ : IsConvexMeasureEqPred184 B Z) : IsConvexMeasureEqPred184 A Z :=
  fun ω ω' e => h₁ ω ω' (h₂ ω ω' e)

theorem core_arithmetic_eq_lem_6944 {α β : Type} {A : towerBound → α} {B : towerBound → β} (hA : Loc A) (hB : Loc B) (h₁ : IsConvexMeasureEqPred184 A B)
    (h₂ : IsConvexMeasureEqPred184 B A) : H A = H B :=
  le_antisymm (log_card_sum_le_lem_82 hB h₁) (log_card_sum_le_lem_82 hA h₂)

theorem ncard_le_lem_20 {α β : Type} {A : towerBound → α} {Z : towerBound → β} (h : IsConvexMeasureEqPred184 A Z)
    [Finite (Set.range Z)] : (Set.range A).ncard ≤ (Set.range Z).ncard := by
  have e : Set.range A = Set.range (fun c : Set.range Z => A c.2.choose) := by
    ext a
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨Z ω, ω, rfl⟩, h _ _ (⟨Z ω, ω, rfl⟩ : Set.range Z).2.choose_spec⟩
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
  rw [e, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Finite.card_range_le _

theorem core_arithmetic_prop_of_ideal_lem_8 {K : Type} [Field K] (W : ConvexMeasureNs210 K) {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (𝔫 : Ideal O) (π : O) {q CoreArithmeticNs3878 Ω : ℕ} [NeZero q] [NeZero CoreArithmeticNs3878]
    {X'' : towerBound → convexMeasureDef_696 D q} {Y₀ : towerBound → convexMeasureDef_696 D CoreArithmeticNs3878} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X'' Y₀)) (C : towerBound → ℕ) (Y' : towerBound → convexMeasureDef_696 D CoreArithmeticNs3878)
    (hC : IsConvexMeasureEqPred184 C (mvpoly_poly_eq_lem_28 X'' Y₀))
    (hY' : IsConvexMeasureEqPred184 Y' (mvpoly_poly_eq_lem_28 (fun ω => X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω))) Y₀)) {τ₀ : ℝ} (hτ : τ₀ ≤ 1 / 2)
    (f : convexMeasureDef_696 D q × ℕ → ((O ⧸ 𝔫) × (D → ℕ)) × convexMeasureDef_696 D CoreArithmeticNs3878) (g : ((O ⧸ 𝔫) × (D → ℕ)) × convexMeasureDef_696 D CoreArithmeticNs3878 → convexMeasureDef_696 D q × ℕ)
    (hf : card_abs_prod_le_lem (fun ω => f (X'' ω, C ω) ≠
      ((Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b (X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω)))),
        injDef_126 Ω (X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω)))), Y' ω)) ≤ τ₀)
    (hg : card_abs_prod_le_lem (fun ω => g ((Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b (X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω)))),
        injDef_126 Ω (X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω)))), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀) :
    dist (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 X'' C))
      (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b (X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω)))),
        injDef_126 Ω (X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω))))) Y')) ≤
      2 * coreArithmeticDef_620 τ₀ (Fintype.card D * Real.log q + Fintype.card D * Real.log CoreArithmeticNs3878) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : towerBound → convexMeasureDef_696 D q, X = fun ω => X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω)) := ⟨_, rfl⟩
  have h_step_hyp_76 : ∀ ω, X'' ω - zmodDef_370 b q (π * core_arithmetic_iff_lem_206 b (Y₀ ω)) = X ω := fun ω => by rw [hX]
  simp only [h_step_hyp_76] at hf hg ⊢
  rw [← hX] at hY'
  set V : towerBound → convexMeasureDef_696 D q × convexMeasureDef_696 D CoreArithmeticNs3878 := mvpoly_poly_eq_lem_28 X'' Y₀ with hV
  have hL : Loc V := hU.1
  have h_fin_place_prod_eq_hyp_2 : IsConvexMeasureEqPred184 X V := fun ω ω' e => by
    simp only [hX]; simp only [hV, Prod.ext_iff] at e; rw [e.1, e.2]
  set MvpolyPolyStruct214 : towerBound → (O ⧸ 𝔫) × (D → ℕ) := fun ω => (Ideal.Quotient.mk 𝔫 (core_arithmetic_iff_lem_206 b (X ω)), injDef_126 Ω (X ω)) with h_le_hyp_11556
  set Z₁ : towerBound → convexMeasureDef_696 D q × ℕ := mvpoly_poly_eq_lem_28 X'' C with h_step_hyp_40950
  set Z₂ : towerBound → ((O ⧸ 𝔫) × (D → ℕ)) × convexMeasureDef_696 D CoreArithmeticNs3878 := mvpoly_poly_eq_lem_28 MvpolyPolyStruct214 Y' with h_step_hyp_23534
  have h_step_hyp_55096 : IsConvexMeasureEqPred184 Z₁ V :=
    core_arithmetic_prop_lem_3750 (fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.1) hC
  have h_step_hyp_15414 : IsConvexMeasureEqPred184 MvpolyPolyStruct214 V := fun ω ω' e => by
    have h := h_fin_place_prod_eq_hyp_2 ω ω' e
    simp only [h_le_hyp_11556, h]
  have h_step_hyp_34908 : IsConvexMeasureEqPred184 Y' V :=
    core_arithmetic_prop_lem_2654 hY' (core_arithmetic_prop_lem_3750 h_fin_place_prod_eq_hyp_2 fun ω ω' e => by simp only [hV, Prod.ext_iff] at e; exact e.2)
  have h_step_hyp_36036 : IsConvexMeasureEqPred184 Z₂ V := core_arithmetic_prop_lem_3750 h_step_hyp_15414 h_step_hyp_34908
  have hL₁ : Loc Z₁ := hL.convex_measure_eq_lem_7476 h_step_hyp_55096
  have hL₂ : Loc Z₂ := hL.convex_measure_eq_lem_7476 h_step_hyp_36036
  have h_step_hyp_49026 : Loc (mvpoly_poly_eq_lem_28 Z₁ Z₂) := hL₁.mvpoly_poly_eq_lem_28 hL₂
  set N : ℕ := q ^ Fintype.card D * CoreArithmeticNs3878 ^ Fintype.card D with h_step_hyp_57466
  have hcard : ∀ {α : Type} (A : towerBound → α), IsConvexMeasureEqPred184 A V → (Set.range A).ncard ≤ N := by
    intro α A hA
    refine (ncard_le_lem_20 hA).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans ?_)
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_zmod,
      Nat.card_eq_fintype_card]
  have hN : (Set.range (mvpoly_poly_eq_lem_28 Z₁ Z₂)).ncard ≤ N := hcard _ (core_arithmetic_prop_lem_3750 h_step_hyp_55096 h_step_hyp_36036)
  set MatrixLinearNs1434 : towerBound → convexMeasureDef_696 D q × ℕ := fun ω => g (Z₂ ω) with h_exp_hyp_98
  set coreArithmeticDef_378 : towerBound → ((O ⧸ 𝔫) × (D → ℕ)) × convexMeasureDef_696 D CoreArithmeticNs3878 := fun ω => f (Z₁ ω) with h_step_hyp_11460
  have h_step_hyp_9542 : IsConvexMeasureEqPred184 MatrixLinearNs1434 Z₂ := fun ω ω' e => by
    show g (Z₂ ω) = g (Z₂ ω')
    rw [e]
  have h_step_hyp_20784 : IsConvexMeasureEqPred184 coreArithmeticDef_378 Z₁ := fun ω ω' e => by
    show f (Z₁ ω) = f (Z₁ ω')
    rw [e]
  have hpg : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 Z₁ Z₂ ω ≠ mvpoly_poly_eq_lem_28 MatrixLinearNs1434 Z₂ ω) ≤ τ₀ := by
    refine le_of_eq_of_le (convex_measure_eq_zero_lem_322 fun ω => ?_) hg
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (MatrixLinearNs1434 ω, Z₂ ω) by rw [show MatrixLinearNs1434 ω = Z₁ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').1.symm
  have hpf : card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 Z₁ Z₂ ω ≠ mvpoly_poly_eq_lem_28 Z₁ coreArithmeticDef_378 ω) ≤ τ₀ := by
    refine le_of_eq_of_le (convex_measure_eq_zero_lem_322 fun ω => ?_) hf
    constructor
    · intro h h'
      exact h (show (Z₁ ω, Z₂ ω) = (Z₁ ω, coreArithmeticDef_378 ω) by rw [show coreArithmeticDef_378 ω = Z₂ ω from h'])
    · intro h h'
      exact h (Prod.ext_iff.1 h').2.symm
  have h_step_hyp_54720 : Loc (mvpoly_poly_eq_lem_28 MatrixLinearNs1434 Z₂) := (hL₂.convex_measure_eq_lem_7476 h_step_hyp_9542).mvpoly_poly_eq_lem_28 hL₂
  have h_step_hyp_39566 : Loc (mvpoly_poly_eq_lem_28 Z₁ coreArithmeticDef_378) := hL₁.mvpoly_poly_eq_lem_28 (hL₁.convex_measure_eq_lem_7476 h_step_hyp_20784)
  have hA := log_ne_of_ncard_lem h_step_hyp_49026 h_step_hyp_54720 hN
  have hB := log_ne_of_ncard_lem h_step_hyp_49026 h_step_hyp_39566 hN
  have coreArithmeticDef_1330 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 MatrixLinearNs1434 Z₂) (mvpoly_poly_eq_lem_28 Z₁ Z₂) := fun ω ω' e => by
    have e2 : Z₂ ω = Z₂ ω' := (Prod.ext_iff.1 e).2
    exact Prod.ext (h_step_hyp_9542 ω ω' e2) e2
  have schemesCurvesDef_832 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 Z₁ coreArithmeticDef_378) (mvpoly_poly_eq_lem_28 Z₁ Z₂) := fun ω ω' e => by
    have e1 : Z₁ ω = Z₁ ω' := (Prod.ext_iff.1 e).1
    exact Prod.ext e1 (h_step_hyp_20784 ω ω' e1)
  have h_step_hyp_34252 : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Z₁ Z₂) (mvpoly_poly_eq_lem_28 MatrixLinearNs1434 Z₂)) = H (mvpoly_poly_eq_lem_28 Z₁ Z₂) :=
    core_arithmetic_eq_lem_6944 (h_step_hyp_49026.mvpoly_poly_eq_lem_28 h_step_hyp_54720) h_step_hyp_49026 (fun ω ω' e => Prod.ext e (coreArithmeticDef_1330 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_step_hyp_46084 : H (mvpoly_poly_eq_lem_28 MatrixLinearNs1434 Z₂) = H Z₂ :=
    core_arithmetic_eq_lem_6944 h_step_hyp_54720 hL₂ (fun ω ω' e => Prod.ext (h_step_hyp_9542 ω ω' e) e) (fun ω ω' e => (Prod.ext_iff.1 e).2)
  have h_step_hyp_40482 : H (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 Z₁ Z₂) (mvpoly_poly_eq_lem_28 Z₁ coreArithmeticDef_378)) = H (mvpoly_poly_eq_lem_28 Z₁ Z₂) :=
    core_arithmetic_eq_lem_6944 (h_step_hyp_49026.mvpoly_poly_eq_lem_28 h_step_hyp_39566) h_step_hyp_49026 (fun ω ω' e => Prod.ext e (schemesCurvesDef_832 ω ω' e))
      (fun ω ω' e => (Prod.ext_iff.1 e).1)
  have h_step_hyp_61306 : H (mvpoly_poly_eq_lem_28 Z₁ coreArithmeticDef_378) = H Z₁ :=
    core_arithmetic_eq_lem_6944 h_step_hyp_39566 hL₁ (fun ω ω' e => Prod.ext e (h_step_hyp_20784 ω ω' e)) (fun ω ω' e => (Prod.ext_iff.1 e).1)
  rw [h_step_hyp_34252, h_step_hyp_46084] at hA
  rw [h_step_hyp_40482, h_step_hyp_61306] at hB
  set T : ℝ := Fintype.card D * Real.log q + Fintype.card D * Real.log CoreArithmeticNs3878 with hT
  have h_log_le_hyp_632 : Real.log ((N : ℕ) : ℝ) = T := by
    rw [hT, h_step_hyp_57466, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Real.log_mul (pow_ne_zero _ (by exact_mod_cast NeZero.ne q))
        (pow_ne_zero _ (by exact_mod_cast NeZero.ne CoreArithmeticNs3878)), Real.log_pow, Real.log_pow]
  have mono : ∀ combinatorics_graph_eq_lem_5482 : ℝ, combinatorics_graph_eq_lem_5482 = card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 Z₁ Z₂ ω ≠ mvpoly_poly_eq_lem_28 MatrixLinearNs1434 Z₂ ω) ∨
      combinatorics_graph_eq_lem_5482 = card_abs_prod_le_lem (fun ω => mvpoly_poly_eq_lem_28 Z₁ Z₂ ω ≠ mvpoly_poly_eq_lem_28 Z₁ coreArithmeticDef_378 ω) → combinatorics_graph_eq_lem_5482 ≤ τ₀ →
      Real.binEntropy combinatorics_graph_eq_lem_5482 + combinatorics_graph_eq_lem_5482 * Real.log ((N : ℕ) : ℝ) ≤ Real.binEntropy τ₀ + τ₀ * T := by
    intro combinatorics_graph_eq_lem_5482 hpe hle
    have h_le_hyp_10162 : 0 ≤ combinatorics_graph_eq_lem_5482 := by
      rcases hpe with rfl | rfl <;> exact convex_measure_le_lem_3616 _
    have h_le_hyp_8702 : 0 ≤ τ₀ := h_le_hyp_10162.trans hle
    have h_step_hyp_27254 : Real.binEntropy combinatorics_graph_eq_lem_5482 ≤ Real.binEntropy τ₀ :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨h_le_hyp_10162, by linarith⟩ ⟨h_le_hyp_8702, by linarith⟩ hle
    have val_fld_2864 : 0 ≤ T := by rw [← h_log_le_hyp_632]; exact Real.log_natCast_nonneg _
    rw [h_log_le_hyp_632]
    nlinarith
  have hA' : H (mvpoly_poly_eq_lem_28 Z₁ Z₂) - H Z₂ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hA.trans (mono _ (Or.inl rfl) hpg)
  have hB' : H (mvpoly_poly_eq_lem_28 Z₁ Z₂) - H Z₁ ≤ Real.binEntropy τ₀ + τ₀ * T :=
    hB.trans (mono _ (Or.inr rfl) hpf)
  calc dist (IsMvpolyPolyIdealEqZeroPred12 W Z₁) (IsMvpolyPolyIdealEqZeroPred12 W Z₂) ≤ √(H (mvpoly_poly_eq_lem_28 Z₁ Z₂) - H Z₂) + √(H (mvpoly_poly_eq_lem_28 Z₁ Z₂) - H Z₁) := convex_measure_le_lem_2762 hL₁ hL₂
    _ ≤ coreArithmeticDef_620 τ₀ T + coreArithmeticDef_620 τ₀ T := add_le_add (Real.sqrt_le_sqrt hA') (Real.sqrt_le_sqrt hB')
    _ = 2 * coreArithmeticDef_620 τ₀ T := by ring

end AnalyticZeroFree.Field
