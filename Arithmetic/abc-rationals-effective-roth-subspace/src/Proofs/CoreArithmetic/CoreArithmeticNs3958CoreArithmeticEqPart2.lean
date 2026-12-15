import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticLe
import Proofs.ConvexMeasure.CoreArithmeticNs3958PointsConvexMeasureZmod
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticLePart2

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

def IsCoreArithmeticEqPred2114 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    CoreArithmeticNs2784 S Z a y e p m → CoreArithmeticNs2784 S Z a y.matrix_linear_eq_lem_3254 e p m

theorem core_arithmetic_eq_lem_19770 : IsCoreArithmeticEqPred2114 := by
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := core_arithmetic_eq_lem_25494 S Z _ y e p m h
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  have hc : (S.IsAbsExistsPred204 P E a).matrix_linear_eq_lem_3254 = S.IsAbsExistsPred204 P E a := by
    simp [FilteredRingGrading.matrix_linear_eq_lem_3254, (S.prop_fld_56 P hP).mean E a hE.1]
  simpa only [hc] using hq P hP h_le_hyp_15198 E hE

def IsCoreArithmeticEqZeroPred54 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    CoreArithmeticNs2784 S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m →
        (∀ x, x.1 ∉ Set.range i → a x = 0) → CoreArithmeticNs2784 S Z a y e p m

theorem core_arithmetic_eq_lem_5410 : IsCoreArithmeticEqZeroPred54 := by
  intro A d n S σ _ _ τ _ _ i Z a y e p m ⟨B, hB, hq⟩ ha
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  dsimp only
  rw [(S.prop_fld_56 P hP).sub E i a hE.1 ha]
  exact hq P hP h_le_hyp_15198 (E ∘ i) (zmod_eq_lem_460 _ Z E p hE i)

def IsCoreArithmeticEqPred2664 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    CoreArithmeticNs2784 S Z a y e p m → CoreArithmeticNs2784 S Z (ξ • a) (ξ • y) (ξ * e) p m

theorem core_arithmetic_eq_lem_22136 : IsCoreArithmeticEqPred2664 := by
  intro A d n S σ _ _ Z a y e p m ξ ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  dsimp only
  rw [MatrixLinearNs110.convex_measure_eq_lem_6320, (S.prop_fld_56 P hP).smul E ξ a hE.1, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  exact mul_le_mul_of_nonneg_left (hq P hP h_le_hyp_15198 E hE) ξ.coe_nonneg

def IsSumEqPred16 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    CoreArithmeticNs2784 S Z a y e p m →
        CombinatoricsGraphNs180 S Z (fun P E => S.prime_eq_fld P E a) y (e + S.coreArithmeticDef_684 * ∑ x, (a x : ℝ)) p m

theorem core_arithmetic_le_lem_6386 : IsSumEqPred16 := by
  intro A d n S σ _ _ Z a y e p m ⟨B, hB, hq⟩
  refine ⟨B, hB, fun P hP h_le_hyp_15198 E hE => ?_⟩
  calc dist (A.primeDef_126 P y) (S.prime_eq_fld P E a)
      ≤ dist (A.primeDef_126 P y) (S.IsAbsExistsPred204 P E a) + dist (S.IsAbsExistsPred204 P E a) (S.prime_eq_fld P E a) := dist_triangle
          _ _ _
    _ ≤ e + S.coreArithmeticDef_684 * ∑ x, (a x : ℝ) := add_le_add (hq P hP h_le_hyp_15198 E hE)
        ((dist_comm _ _).le.trans (S.prop_fld_1700 P hP E a hE.1))

def IsExpAbsNeZeroPred2 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T :
          ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, core_arithmetic_eq_of_matrix_lem_476 (fun j => a (α, j)) l ≤ core_arithmetic_eq_of_matrix_lem_476 (fun j => a (γ, j)) l) →
    (CoreArithmeticNs2784 S Z a y e p m → CoreArithmeticNs2784 S (convexMeasureDef_582 Z α γ β χ) a y e p (m + 2 *
        T)) ∧
      (CoreArithmeticNs2784 S (convexMeasureDef_582 Z α γ β χ) a y e p m → CoreArithmeticNs2784 S Z a y e p (m + 2 *
          T))

theorem core_arithmetic_eq_lem_23472 : IsExpAbsNeZeroPred2 := by
  intro A d n S σ _ _ Z a y e p m α γ β χ T coeff_ne_zero_of_val_lem hβ hT h_step_hyp_24042
  have hunit := prime_card_le_lem_4 S β T hβ (by simpa [Int.cast_abs] using hT)
  refine ⟨fun h => combinatorics_graph_eq_lem_5418 S _ _ _ _ (card_le_lem_216 S _ _ _ _ h hunit) le_rfl ?_,
    fun h => combinatorics_graph_eq_lem_5418 S _ _ _ _ (card_le_lem_216 S _ _ _ _ h hunit) le_rfl ?_⟩
  · rintro P hP ⟨h, -, hu⟩ E' h_exp_le_hyp_114
    obtain ⟨E, hE, rfl⟩ := convex_measure_eq_lem_7310 _ Z E' p α γ β χ coeff_ne_zero_of_val_lem hu h_exp_le_hyp_114
    dsimp only
    rw [(S.prop_fld_56 P hP).wittSubspaceDef_454 E a α γ _ _ coeff_ne_zero_of_val_lem hu hE.1 h_step_hyp_24042]
    exact h E hE
  · rintro P hP ⟨h, -, hu⟩ E hE
    dsimp only
    rw [← (S.prop_fld_56 P hP).wittSubspaceDef_454 E a α γ _ _ coeff_ne_zero_of_val_lem hu hE.1 h_step_hyp_24042]
    exact h _ (zmod_eq_lem_732 _ Z E p α γ β χ hE coeff_ne_zero_of_val_lem hu)

def IsExpAbsProdNeZeroPred2 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → convexMeasureDef_228) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    CoreArithmeticNs2784 S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    CoreArithmeticNs2784 S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

theorem core_arithmetic_eq_lem_5970 : IsExpAbsProdNeZeroPred2 := by
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have hunit := prime_card_le_lem_4 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine combinatorics_graph_eq_lem_5418 S _ _ _ _ (card_le_lem_216 S _ _ _ _ h hunit) le_rfl ?_
  rintro P hP ⟨h, -, hu⟩ E' h_exp_le_hyp_114
  have hu' (α : σ) : IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom _) (Finset.dvd_prod_of_mem β
      (Finset.mem_univ α))) hu
  let u (α : σ) : (ZMod ((P : ℕ) ^ n))ˣ := (hu' α).unit
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => ((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) * v α
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun v w => by funext α; simp [mul_add] }
  have hE := convex_measure_eq_lem_1502 _ (fun α ω => β α * Z α ω) E' p Z Φ h_exp_le_hyp_114
    (fun w => ⟨fun α => u α * w α, funext fun α => (u α).inv_mul_cancel_left (w α)⟩)
    (fun ω => funext fun α => by
      simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
      rw [← (hu' α).unit_spec]
      exact (u α).inv_mul_cancel_left _)
  have h_zmod_eq_hyp_14 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' :=
    funext fun α => funext fun ω => (u α).mul_inv_cancel_left (E' α ω)
  dsimp only
  rw [← h_zmod_eq_hyp_14, S.prop_fld_2242 P hP _ a u hE.1]
  exact h _ hE

end ExplicitBounds.CoreArithmeticNs3958
