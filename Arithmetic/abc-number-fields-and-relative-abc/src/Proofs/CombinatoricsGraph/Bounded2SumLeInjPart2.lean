import Proofs.CoreArithmetic.Bounded2PairSumLeInjPart2
import Proofs.MatrixLinear.Bounded2WittMatrixMatrixNePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.CoreArithmeticNs2532 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20 CoreArithmeticNs82)

namespace CombinatoricsGraphNs724
theorem sum_le_of_inj_lem_28 {σ B : Type} [Fintype σ] [Fintype B] {top : B → σ}
    (inj : Function.Injective top) (o : σ → ℕ) :
    cardDef_82 top o ≤ ∑ α, o α := by
  classical
  rw [cardDef_82, Finset.card_filter]
  refine (Finset.sum_le_sum (g := fun β => o (top β)) fun β _ => by split_ifs <;> omega).trans ?_
  rw [← Finset.sum_image (s := Finset.univ) (g := top) (f := o) fun _ _ _ _ h => inj h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem combinatorics_graph_prop_of_log_exp_lem (convexMeasureDef_102 : IsCoreArithmeticEqPred2042) (house : WittSubspaceNs340) {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}
    (hN : L.WittSubspaceNs36) {K k : ℕ}
    (un : CoreArithmeticNs2644 L K k) {N : Fin (K + 2) → ℤ} {u : Fin (K + 2) → A.M.F}
    (C : A.CoreArithmeticNs2430 (K + 2) L.ρ (K + 2) N u) {s : A.CoreArithmeticNs16}
    {q m : ℕ} (hq : 0 < q) (h_ideal_hyp_46 : Real.log q ≤ L.x) (hu : ∑ v, A.D (u v) ≤ k * L.top)
    (hs : logHeightFinrankDef_2 s ≤ 2 * L.J)
    (ne : ∀ v, s ≠ N v * (q ^ m : ℕ)) (le : ∀ v, |((N v * (q ^ m : ℕ) : ℤ) : ℝ)| ≤
        Real.exp (2 * L.J)) :
    L.S.ConvexMeasureNs2124 L.μ₁ fun P => ∃ t : WittSubspaceNs46 P.1, IsUnit ((q ^ m : ℕ) : WittSubspaceNs46 P.1) ∧
        (q ^ m : ℕ) * t = P.2 s ∧
      (∀ v, IsUnit (t - (N v : WittSubspaceNs46 P.1))) ∧ dist (A.primeDef_126 P (coreArithmeticDef_210 C s (q ^ m)))
        (primeDef_4 P.1 (fun v => zmodZmodDef_250 (N v : ZMod P.1)) (fun v => A.primeDef_126 P (u v))
                 (coeffDef_52 t)) ≤ 1 := by
  have M := convexMeasureDef_102 L.S
  have ConvexMeasureNs1344 := un.range.2.2.2.1.trans un.range.2.2.2.2
  obtain ⟨f, g, below, sum, red⟩ := hN.core_arithmetic_eq_lem_20108.1.red C
  have int := (house (0 : A.CoreArithmeticNs16) 0).2.2.2.2.2.2.1
  have units := M.all Finset.univ _ (fun (v : Fin (K + 2)) P =>
      IsUnit (P.2 (s - N v * (q ^ m : ℕ)))) fun v _ =>
    M.unit _ (5 * L.J) (sub_ne_zero.2 (ne v)) ((house _ 0).2.1.trans (by
      have a := (house s (-((N v : A.CoreArithmeticNs16) * (q ^ m : ℕ)))).2.2.2.1
      have b := int _ _ (by linarith) (le v)
      rw [Int.cast_mul, Int.cast_natCast] at b
      rw [(house _ 0).2.2.2.2.1, ← sub_eq_add_neg] at a
      linarith))
  have prime := M.unit (q : A.CoreArithmeticNs16) L.J (by exact_mod_cast hq.ne') ((house _ 0).2.1.trans (by
    have := int q L.J (by linarith) (by
      simpa using (Real.log_le_iff_le_exp (by exact_mod_cast hq)).1 (h_ideal_hyp_46.trans un.range.2.2.2.2))
    rwa [Int.cast_natCast] at this))
  refine M.mono (M.and (M.prop_fld_698 below ⟨sum.1, fun 𝒮 => (sum.2 𝒮).trans (mul_le_mul_of_nonneg_left
    ((add_le_add hu le_rfl).trans un.height.2.2.2.2.2.1) (by positivity))⟩ L.S.val_fld_6058)
        (M.and units prime))
    (by rw [Finset.card_fin]; exact un.coreArithmeticDef_1400.1) fun P hP ⟨small, nodes, hq'⟩ => ?_
  rw [map_natCast] at hq'
  have unit : IsUnit ((q ^ m : ℕ) : WittSubspaceNs46 P.1) := by rw [Nat.cast_pow]; exact hq'.pow m
  obtain ⟨t, ht⟩ := unit.dvd (a := P.2 s)
  have off : ∀ v, IsUnit (t - (N v : WittSubspaceNs46 P.1)) := fun v => by
    have := nodes v (Finset.mem_univ v)
    rw [map_sub, map_mul, map_intCast, map_natCast, ht, mul_comm (N v : WittSubspaceNs46 P.1),
        ← mul_sub] at this
    exact isUnit_of_mul_isUnit_right this
  refine ⟨t, unit, ht.symm, off, (pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero).1
      ((red P s _ t ?_ unit ht.symm off).trans
    ((mul_le_mul_of_nonneg_left small (by positivity)).trans un.schemes_curves_prop_lem_482.2.1))⟩
  exact ((Nat.mul_le_mul_left 2 un.weight.2.2.1).trans_lt hN.low.2.2.2).trans_le (L.S.hP P hP).1
end CombinatoricsGraphNs724
open CombinatoricsGraphNs724

set_option maxHeartbeats 600000 in
theorem combinatorics_graph_eq_lem_4400 : IsCoreArithmeticEqPred1322 := by
  intro convexMeasureDef_102 house point move core_arithmetic_prop_lem_420 metric gram det_eq_lem_278 finish order CombinatoricsGraphNs350 full aux val_fld_102 A n L hN 𝒜
      σ _ _ _ _ B _ z w o top
    bot s Y D c exp_eventually_lem_18 scheme_eq_lem_200 core_arithmetic_exists_lem_1016 hs hY off lift Z val_fld_160
  obtain ⟨y, ⟨fin, convexMeasureDef_462, hD⟩, rep⟩ := lift Z val_fld_160
  obtain ⟨K, k, un⟩ : ∃ K k, CoreArithmeticNs2644 L K k := ⟨_, _, matrix_linear_le_lem_2140 hN⟩
  have M := convexMeasureDef_102 L.S
  obtain ⟨sq, weights, levels, -⟩ := order L.S o exp_eventually_lem_18.order
  obtain ⟨h0, h_step_hyp_20404, hT, below, errs, -, AbelianHeightsNs490, PolynomialRingsNs736⟩ := un.height
  obtain ⟨-, h_le_hyp_14038, h_eq_hyp_6052, space⟩ := un.coreArithmeticDef_1400
  obtain ⟨polynomial_rings_eq_lem_3886, linear_recurrence_exists_lem_78, linear_recurrence_exists_lem_38, x1, h_le_hyp_14828⟩ := un.range
  have sep : CoreArithmeticNs82 top bot := ⟨fun β β' h =>
      Sum.inl_injective (scheme_eq_lem_200.1 (a₁ := .inl β) (a₂ := .inl β') h),
    fun β β' h => Sum.inl_ne_inr (scheme_eq_lem_200.1 (a₁ := .inl β) (a₂ := .inr β') h)⟩
  have h_le_hyp_6934 : (c : ℝ) + 10 ≤ L.U := by exact_mod_cast exp_eventually_lem_18.card_le_of_mvpoly_poly_lem_20
  have coreArithmeticDef_426 : ∑ α, o α ≤ L.U := le_of_add_le_left exp_eventually_lem_18.sum
  have card : Fintype.card 𝒜 ≤ L.N := le_of_add_le_left exp_eventually_lem_18.card
  have h_eq_hyp_8246 := hN.normDef_24.1
  have h_eq_hyp_8616 := un.schemes_curves_prop_lem_482.1
  have core_arithmetic_ne_zero_lem_264 : 0 ≤ L.μ₁ := by linarith
  have h_le_hyp_14670 : c * L.ε + 10 * L.ε ≤ L.U * L.ε :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_le_hyp_6934 (by linarith))
  have val_fld_852 : c * L.μ₁ + 10 * L.μ₁ ≤ L.U * L.μ₁ :=
      (add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h_le_hyp_6934 core_arithmetic_ne_zero_lem_264)
  have lin_indep_exists_lem : ∀ p, L.π ≤ p → L.S.ConvexMeasureNs1988 Z p :=
      fun p hp P hP => ((core_arithmetic_prop_lem_420 Z _ L.x val_fld_160).1 L.S exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134 P hP).imp fun E h =>
    ⟨h.1, h.2.trans (((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.2 card) zero_le_two)
      (Real.exp_pos _).le).trans un.normDef_24).trans hp)⟩
  have frames : ∀ P ∈ L.S.W, ConvexMeasureNs2250 P w → ∀ t, ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot (fun _ => t) w) :=
      fun P hP f t =>
    let ⟨E, hE⟩ := lin_indep_exists_lem _ le_rfl P hP
    ((point L.S P w E hP f hE.1).wittSubspaceDef_454 top bot _ sep).1
  rcases Nat.eq_zero_or_pos (∑ α, o α) with zero | pos
  · have none : ∀ α, o α = 0 := fun α => Finset.sum_eq_zero_iff.1 zero α (Finset.mem_univ α)
    refine ⟨y, ⟨fin, convexMeasureDef_462, hD.trans (by push_cast; linarith)⟩,
        M.mono rep (by push_cast; linarith) fun P hP h =>
      ⟨frames P hP h.1 s, fun E hE => ?_⟩⟩
    rw [((point L.S P w E hP h.1 hE.1).wittSubspaceDef_454 top bot _ sep).2 _ fun β =>
        .inr fun l => by rw [levels, levels, none, none]]
    exact (h.2 E hE).trans (by push_cast; linarith)
  have linear_recurrence_eq_lem_476 := L.S.prop_fld_2326
  have h_sum_le_hyp_76 : ((∑ α, o α : ℕ) : ℝ) ≤ L.U := Nat.cast_le.2 coreArithmeticDef_426
  have h_le_hyp_7146 : cardDef_82 top o * L.S.κ ≤ tac_step_4 L.S (coreArithmeticDef_992 o) 0 ^ 2 :=
    sq ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 (sum_le_of_inj_lem_28 sep.1 o)) linear_recurrence_eq_lem_476
  have IsSubmoduleIffPred36 : tac_step_4 L.S (coreArithmeticDef_992 o) 0 ^ 2 ≤ L.U * L.S.κ := sq ▸ mul_le_mul_of_nonneg_right h_sum_le_hyp_76 linear_recurrence_eq_lem_476
  obtain ⟨small, h_step_hyp_61146, IsCoreArithmeticLePred472, schemes_curves_eq_lem_2522⟩ := un.norm (tac_step_4 L.S (coreArithmeticDef_992 o) 0) (Real.sqrt_nonneg _)
    (sq ▸ le_mul_of_one_le_left linear_recurrence_eq_lem_476 (by exact_mod_cast pos)) IsSubmoduleIffPred36
  have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have abelianHeightsDef_526 : 0 < tac_step_4 L.S (coreArithmeticDef_992 o) 0 := by linarith
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have mvpolyPolyDef_862 := un.weight.1
  have h_sum_hyp_294 : ∑ v : Fin (K + 2), tendstoCardNcardDef v = (k : ℝ≥0) :=
      NNReal.eq (by rw [NNReal.coe_sum, core_arithmetic_eq_of_sum_lem_70, NNReal.coe_natCast, mvpolyPolyDef_862])
  have obj : A.ConvexMeasureNs4 L.ρ L.top y := ⟨fin, convexMeasureDef_462, hD.trans (below D c exp_eventually_lem_18.ht (by linarith))⟩
  have MatrixLinearNs2180 := h0.trans hT
  have matrix_exists_lem_38 : (L.U : ℝ) ^ 32 * L.top ≤ k * ((L.U : ℝ) ^ 32 * L.top) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
  have low : ∀ {R : ℕ} {X : ℝ} {x : A.M.F}, A.ConvexMeasureNs4 (R * L.ρ) X x → R ≤ K + 2 → X ≤
      k * ((L.U : ℝ) ^ 32 * L.top) → L.S.AbelianHeightsNs112 x :=
    fun h hR hX => ⟨h.1, h.2.1.mono ((Nat.mul_le_mul_right _ hR).trans polynomial_rings_eq_lem_3886),
        h.2.2.trans (hX.trans AbelianHeightsNs490)⟩
  have statement_type_bridge : MatrixLinearNs2764 (convexMeasureDef_90 1 (matrix_linear_exists_lem_20 id Z)) Z L.π :=
    le_trans (show card_abs_prod_le_lem (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [MatrixLinearNs370.card_abs_prod_le_lem]) h_eq_hyp_8246.le
  have combinatorics_graph_eq_of_sum_lem_38 : IsCoreArithmeticPropPred62 id (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_198 top bot (fun _ => s) w) :=
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
  obtain ⟨g, convex_measure_prop_lem_1110⟩ := core_arithmetic_exists_lem_1016 Z val_fld_160
  have label : ∀ P ∈ L.S.W, L.S.AbelianHeightsLogDerivNs P Z w (coreArithmeticDef_992 o) y (c * L.ε) (100 * L.π) → ∀ N :
      ℤ, |(N : ℝ)| ≤ Real.exp Y →
      L.S.AbelianHeightsLogDerivNs P Z (coreArithmeticDef_198 top bot (fun _ => N) w) (coreArithmeticDef_992 o) (g N • y) (c * L.ε) (95 * L.π) :=
          fun P hP h N hN' => by
    obtain ⟨φ, o₁, o₂⟩ := convex_measure_prop_lem_1110 N hN'
    have := (move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g N) _ val_fld_160.1 o₁ o₂
    exact ⟨this.1, fun E hE => this.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩
  have s0 : 0 ≤ logHeightFinrankDef_2 s := (house s 0).1.trans (house s 0).2.1
  have node : ∀ {v j : ℕ}, v < j → |((-((v : ℤ) + 1) : ℤ) : ℝ)| ≤ j := fun {v j} h => by
    rw [← Int.cast_abs, abs_neg, abs_of_nonneg (by omega)]
    exact_mod_cast h
  have val_fld_6230 : ((L.U ^ 13 : ℕ) : ℝ) ≤ Real.exp L.x := by exact_mod_cast linear_recurrence_exists_lem_38
  obtain ⟨C₀, hC₀⟩ := full L hN Z w o top bot y
      (fun v => g (-((v : ℕ) + 1))) c _ exp_eventually_lem_18.order coreArithmeticDef_426 scheme_eq_lem_200 obj
    (M.mono rep le_rfl fun P hP h => ⟨h.1, fun v => label P hP h _
      ((node v.2).trans (val_fld_6230.trans (Real.exp_le_exp.2 (by linarith))))⟩)
  obtain ⟨h_step_hyp_28976, val_fld_2600⟩ := hC₀ s (by linarith) fun v core_arithmetic_eq_lem_15176 => off _ (by exact_mod_cast node core_arithmetic_eq_lem_15176)
  obtain ⟨y', obj', coeff_deg_le_of_mvpoly_poly_lem⟩ := finish L hN Z Z id _ _ (coreArithmeticDef_992 o) (C₀.convex_measure_eq_lem_120 s) 1 ((L.U ^ 13 : ℕ) : ℝ≥0)
      ((L.U : ℝ) ^ 32 * L.top)
    (c * L.ε + L.ε / 2) _ (Nat.cast_pos.2 (lt_of_lt_of_le (by omega) un.weight.2.2.1)) h_step_hyp_28976.1
    (h_step_hyp_28976.2.2.trans_eq (by push_cast; ring)) (M.mono val_fld_2600 le_rfl fun P hP h =>
      ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩).trans_eq (by push_cast; ring)⟩)
          (lin_indep_exists_lem _ le_rfl) val_fld_160.1 statement_type_bridge
    combinatorics_graph_eq_of_sum_lem_38 card (weights.trans h_sum_le_hyp_76)
  have h_step_hyp_29392 : L.S.AbelianHeightsNs112 y := low (R := 1) (by rwa [one_mul]) (by omega) (by linarith)
  have h_step_hyp_47142 : L.S.AbelianHeightsNs112 y' := low (R := 1) (by rwa [one_mul]) (by omega) matrix_exists_lem_38
  have ny := abs_le.1 (metric L.S Z _ _ _ y y _ _ _ _ _ (lin_indep_exists_lem _ (by linarith)) h_step_hyp_29392 h_step_hyp_29392 rep rep
      (by linarith)).2.2.1
  have h_eq_hyp_4662 := abs_le.1 (metric L.S Z _ _ _ y' y' _ _ _ _ _ (lin_indep_exists_lem _ (by linarith)) h_step_hyp_47142 h_step_hyp_47142 coeff_deg_le_of_mvpoly_poly_lem coeff_deg_le_of_mvpoly_poly_lem
      (by linarith)).2.2.1
  have sne : s ≠ 0 := by simpa using off 0 (by positivity)
  obtain ⟨q, h_step_hyp_55190, qx, core_arithmetic_eq_of_prime_lem_4, twist⟩ := aux L hN Z z w o top bot y y' g
      (fun v : Fin (K + 2) => -((v : ℕ) + 1)) s Y c val_fld_160
    ⟨exp_eventually_lem_18.card, exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134, exp_eventually_lem_18.order, exp_eventually_lem_18.sum, le_trans (by simp) exp_eventually_lem_18.ht,
        le_of_add_le_right exp_eventually_lem_18.card_le_of_mvpoly_poly_lem_20⟩
    (le_of_add_le_left exp_eventually_lem_18.card_le_of_mvpoly_poly_lem_20) scheme_eq_lem_200 obj rep convex_measure_prop_lem_1110 hY (by simpa using un.weight.2.2.1)
        (fun v =>
      ⟨neg_dvd.2 (by exact_mod_cast Nat.dvd_factorial (Nat.succ_pos v)
                       (le_trans v.2 un.weight.2.2.1)), by
        refine (mul_le_mul ((node (v.2.trans_le un.weight.2.2.1)).trans val_fld_6230) linear_recurrence_exists_lem_38 (by positivity)
            (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith⟩) obj' (by linarith [h_eq_hyp_4662.2]) sne (by linarith)
  have witt_subspace_eq_lem_336 : (1 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  obtain ⟨m, m0, lo, hi⟩ := core_arithmetic_le_lem_344 (a := NumberField.house (s : A.F)) witt_subspace_eq_lem_336
      ((le_max_right 1 _).trans_eq
    (Real.exp_log (one_pos.trans_le (le_max_left _ _))).symm) (Real.one_le_exp s0)
  have convex_measure_eq_zero_lem_160 : ((K + 2 : ℕ) : ℝ) * ((q : ℕ) : ℝ) ^ m ≤ Real.exp Y := by
    have a := mul_le_mul linear_recurrence_exists_lem_78 (mul_le_mul_of_nonneg_right
        ((Real.log_le_iff_le_exp (by linarith)).1 qx)
      (Real.exp_pos (logHeightFinrankDef_2 s)).le) (by positivity) (Real.exp_pos _).le
    rw [← Real.exp_add, ← Real.exp_add] at a
    refine le_trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq ?_)
        (a.trans (Real.exp_le_exp.2 (by linarith)))
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_comm _ _))
  have submoduleDef_50 : ∀ v : Fin (K + 2), |((-(((v : ℕ) : ℤ) + 1) : ℤ) : ℝ)| * ((q : ℕ) : ℝ) ^ m ≤
      Real.exp Y := fun v =>
    (mul_le_mul_of_nonneg_right (node v.2) (by positivity)).trans convex_measure_eq_zero_lem_160
  have mvpolyPolyMvpolyDef_106 : m * Real.log (q : ℕ) ≤ 2 * L.J := by
    rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity)]
    exact ((le_mul_of_one_le_left (by positivity) (by push_cast; linarith)).trans convex_measure_eq_zero_lem_160).trans
        (Real.exp_le_exp.2 hY)
  have h_log_le_hyp_254 : 0 ≤ m * Real.log (q : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨prop_fld_1612, sum_ne_zero_of_abs_lem⟩ := twist m m0
  obtain ⟨N, h_step_hyp_38658⟩ : ∃ N : Fin (K + 2) → ℤ, N = fun v : Fin (K + 2) => -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, rfl⟩
  have MatrixLinearNs996 : ∀ v, N v ≠ 0 := fun v => by rw [h_step_hyp_38658]; simp only; omega
  have MvpolyPolyIdealStruct154 : ∀ v, |((N v * ((q : ℕ) ^ m : ℕ) : ℤ) : ℝ)| ≤ Real.exp Y := fun v => by
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast, Nat.cast_pow, h_step_hyp_38658]
    exact submoduleDef_50 v
  choose p abs_exists_lem_108 close using core_arithmetic_exists_lem_444 fin convexMeasureDef_462 un.weight.2.2.2 (K := K)
  obtain ⟨G, hG⟩ : ∃ G : Fin (K + 2) → SchemesCurvesNs400, G = fun v => g (N v * ((q : ℕ) ^ m : ℕ)) := ⟨_, rfl⟩
  obtain ⟨C⟩ := L.S.witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem.card_exists_fld (K + 2) L.ρ (K + 2) N (fun v => G v • p v)
    (fun v v' h => Fin.ext (by rw [h_step_hyp_38658] at h; simp only at h; omega))
        (fun v => by rw [h_step_hyp_38658]; exact_mod_cast node v.2) (by omega)
    fun v => ⟨(abs_exists_lem_108 v).1.matrix_linear_eq_lem_120 _, CoreArithmeticNs1618.convex_measure_le_lem_210 (abs_exists_lem_108 v).2.1 _⟩
  have h_sum_hyp_298 : ∑ v, A.D (G v • p v) ≤ k * A.D y := by
    refine (Finset.sum_le_sum fun v _ =>
        (A.convex_measure_eq_lem_2552 (G v) (abs_exists_lem_108 v).1).trans_le (abs_exists_lem_108 v).2.2).trans_eq ?_
    rw [← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70, mvpolyPolyDef_862]
  have ne : ∀ v, s ≠ N v * ((q : ℕ) ^ m : ℕ) :=
      fun v => core_arithmetic_ne_lem_108 (pow_pos q.2.pos m) (MatrixLinearNs996 v) (by exact_mod_cast lo)
  have polynomialRingsDef_92 := mul_le_mul_of_nonneg_left obj.2.2 (Nat.cast_nonneg (α := ℝ) k)
  have good := M.and rep (combinatorics_graph_prop_of_log_exp_lem convexMeasureDef_102 house hN un C q.2.pos qx (h_sum_hyp_298.trans polynomialRingsDef_92)
      (by linarith) ne fun v =>
    (MvpolyPolyIdealStruct154 v).trans (Real.exp_le_exp.2 hY))
  obtain ⟨h_step_hyp_26018, h_step_hyp_36968⟩ := hN.core_arithmetic_eq_lem_20108.1.fin C s _ ne (pow_pos q.2.pos m)
  have close' : ∀ v, dist (G v • p v) (tendstoCardNcardDef v • G v • y) ≤ 2 := fun v => by
    rw [show (tendstoCardNcardDef v • G v • y : A.M.F) =
        G v • tendstoCardNcardDef v • y from (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 _ _ _).symm, _root_.dist_smul]
    exact close v
  have IsConvexMeasureExistsPred58 : ∀ P ∈ L.S.W, L.S.AbelianHeightsLogDerivNs P Z w (coreArithmeticDef_992 o) y (c * L.ε) (100 * L.π) → ∀ E,
      IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (Function.Injective fun v => (N v : ZMod P.1)) ∧ (∀ v, dist (A.primeDef_126 P (G v • y))
        (L.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => (N v : A.CoreArithmeticNs16) * ((q : ℕ) ^ m : ℕ)) w) (coreArithmeticDef_992 o) P E) ≤
            c * L.ε) ∧
      ∀ v, dist (A.primeDef_126 P (G v • p v)) (tendstoCardNcardDef v • A.primeDef_126 P (G v • y)) ≤ 2 := fun P hP h E hE => by
    refine ⟨h_step_hyp_38658 ▸ zmod_eq_of_inj_lem_24 ?_, fun v => ?_, fun v => ?_⟩
    · have := hN.low.2.2.2.trans_le (L.S.hP P hP).1
      have := un.weight.2.2.1
      omega
    · have := (label P hP h _ (MvpolyPolyIdealStruct154 v)).2 E ⟨hE.1, hE.2.trans (by linarith)⟩
      rw [Int.cast_mul, Int.cast_natCast] at this
      rw [hG]
      exact this
    · rw [← ConvexMeasureReductionNs.convex_measure_eq_lem_6320]
      exact ((ConvexMeasureReductionNs.convex_measure_le_lem_2554 P).dist_le_mul _ _).trans
          (by rw [NNReal.coe_one, one_mul]; exact close' v)
  have h_step_hyp_4476 : L.S.MatrixLinearCommNs Z (coreArithmeticDef_198 top bot (fun _ => s) w) ((k : ℝ≥0) • coreArithmeticDef_992 o)
      (coreArithmeticDef_210 C s ((q : ℕ) ^ m))
      ((k : ℝ≥0) * (c * L.ε + L.ε / 2)) (90 * L.π) (c * L.μ₁ + L.μ₁) :=
    M.mono good le_rfl fun P hP ⟨h, t, unit, ht, nodes, hx⟩ => ⟨frames P hP h.1 s, fun E hE => by
      obtain ⟨inj, l₁, l₂⟩ := IsConvexMeasureExistsPred58 P hP h E hE
      have := sum_le_of_inj_lem_24 l₁ l₂ hx inj
          (((CombinatoricsGraphNs350 L.S P w E top bot o hP h.1 hE.1 scheme_eq_lem_200 exp_eventually_lem_18.order).fibre K _ N tendstoCardNcardDef s t
        unit ht inj nodes (if_pos (by simp)) (if_pos (by simp)) fun v => by
          unfold tendstoCardNcardDef; split_ifs <;> norm_num).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_le_hyp_7146.trans IsSubmoduleIffPred36) zero_le_two)))
      rw [h_sum_hyp_294, ← mvpolyPolyDef_862] at this
      rw [CoreArithmeticNs106.IsConvexMeasureExistsPred2, (L.S.cont P hP).IsAbsExistsPred204.smul E _ k _ hE.1 (frames P hP h.1 s), NNReal.coe_natCast]
      exact this.trans (by linarith [un.schemes_curves_prop_lem_482.2.2])⟩
  obtain ⟨P, hP, ⟨⟨h, t, unit, ht, nodes, hx⟩, h'⟩, us⟩ := M.card_exists_fld (M.and (M.and good coeff_deg_le_of_mvpoly_poly_lem)
    (M.unit s (2 * L.J) sne ((house s 0).2.1.trans (by linarith)))) (by linarith)
  obtain ⟨E, hE⟩ := lin_indep_exists_lem (90 * L.π) (by linarith) P hP
  have h_exp_le_hyp_114 : IsZmodZmodExistsPred4 ((P.1 : ℕ) ^ n) Z E (100 * L.π) := ⟨hE.1, hE.2.trans (by linarith)⟩
  obtain ⟨inj, l₁, l₂⟩ := IsConvexMeasureExistsPred58 P hP h E hE
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := CombinatoricsGraphNs350 L.S P w E top bot o hP h.1 hE.1 scheme_eq_lem_200 exp_eventually_lem_18.order
  have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (coreArithmeticDef_992 o) (coreArithmeticDef_992 o)).2
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass_2
  have IsSumEqZeroPred6 : ∀ (a : SchemesCurvesNs400) (x : A.M.F), norm_integral_eq_of_measurable_lem (a • x) = norm_integral_eq_of_measurable_lem x := fun a x =>
    (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1
        (by rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266]; exact A.toConvexMeasureNs210.convex_measure_eq_lem_6266 a x x)
  have lower := core_arithmetic_le_of_sum_zmod_lem_2 (fun v => (l₁ v).trans (show _ ≤ L.U * L.ε by linarith)) l₂ hx
      det_eq_lem_278 abelianHeightsDef_526 small
    (fun v => (ConvexMeasureReductionNs.convex_measure_eq_lem_3584 P _).trans (IsSumEqZeroPred6 _ y)) (fun v => (hr _).1) (hr s).1 (hr s).2.1
    (witt_subspace_eq_of_mvpoly_poly_lem_350.polynomial_rings_mem_of_has_deriv_deriv_lem _ _ N _ s t unit ht inj nodes)
  rw [← core_arithmetic_eq_zero_lem_838, ConvexMeasureReductionNs.convex_measure_eq_lem_3584] at lower
  have upper : norm_integral_eq_of_measurable_lem (coreArithmeticDef_210 C s ((q : ℕ) ^ m)).matrix_linear_eq_lem_3254 ≤ k * (tac_step_4 L.S (coreArithmeticDef_992 o) 0 + L.U * L.ε) := by
    have d := sum_le_of_inj_lem_24 l₁ l₂ hx inj
        ((witt_subspace_eq_of_mvpoly_poly_lem_350.fibre K _ N tendstoCardNcardDef s t unit ht inj nodes (if_pos (by simp))
      (if_pos (by simp)) fun v => by unfold tendstoCardNcardDef; split_ifs <;> norm_num).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (h_le_hyp_7146.trans IsSubmoduleIffPred36) zero_le_two)))
    have det_eq_lem_342 : norm_integral_eq_of_measurable_lem (A.primeDef_126 P (coreArithmeticDef_210 C s ((q : ℕ) ^ m))) ≤ _ + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
        ((∑ v : Fin (K + 2), tendstoCardNcardDef v) •
      L.S.IsConvexMeasureExistsPred2 (coreArithmeticDef_198 top bot (fun _ => s) w) (coreArithmeticDef_992 o) P E) := dist_triangle _ _ 0
    rw [ConvexMeasureReductionNs.convex_measure_eq_lem_3584, convex_measure_eq_lem_6884, (hr s).1] at det_eq_lem_342
    rw [h_sum_hyp_294, ← mvpolyPolyDef_862] at d
    rw [h_sum_hyp_294, NNReal.coe_natCast] at det_eq_lem_342
    linarith [FilteredRingGrading.matrix_linear_le_lem_668 hm (coreArithmeticDef_210 C s ((q : ℕ) ^ m)), un.schemes_curves_prop_lem_482.2.2,
      mul_le_mul_of_nonneg_left (show c * L.ε + L.ε / 2 ≤ L.U * L.ε by linarith)
          (Nat.cast_nonneg (α := ℝ) k)]
  have matrix_norm_abs_exists_lem : ∑ v, norm_integral_eq_of_measurable_lem (G v • p v).matrix_linear_eq_lem_3254 ≤ (2 + K / 2) * norm_integral_eq_of_measurable_lem y + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (tendstoCardNcardDef v : ℝ) * norm_integral_eq_of_measurable_lem y + 2) fun v _ =>
        ?_).trans_eq ?_
    · have det_eq_lem_342 : norm_integral_eq_of_measurable_lem (p v) ≤ _ + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (tendstoCardNcardDef v • y) := dist_triangle (p v) (tendstoCardNcardDef v • y) 0
      rw [convex_measure_eq_lem_6884] at det_eq_lem_342
      linarith [FilteredRingGrading.matrix_linear_le_lem_668 hm (G v • p v), IsSumEqZeroPred6 (G v) (p v), close v]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, core_arithmetic_eq_of_sum_lem_70]
      simp
      ring
  have prod := core_arithmetic_le_lem_1428 P (e := L.U * L.ε) ((h.2 E h_exp_le_hyp_114).trans (by linarith))
      ((h'.2 E h_exp_le_hyp_114).trans (by linarith))
    ((point L.S P _ E hP h.1 hE.1).metric (coreArithmeticDef_992 o) (coreArithmeticDef_992 o)).2.2.1
  have h_eq_hyp_6744 := witt_subspace_eq_of_mvpoly_poly_lem_350.gram s us
  simp only [show coreArithmeticDef_198 top bot (fun _ => (0 : A.CoreArithmeticNs16)) w = w by funext α l; simp [coreArithmeticDef_198]] at h_eq_hyp_6744
  rw [h_eq_hyp_6744, (hr s).1] at prod
  obtain ⟨h_step_hyp_59440, h_step_hyp_43768⟩ := un.small
  have μ₀ : 0 ≤ cardDef_82 top o * L.S.κ := mul_nonneg (Nat.cast_nonneg _) linear_recurrence_eq_lem_476
  generalize cardDef_82 top o * L.S.κ = μ at *
  generalize tac_step_4 L.S (coreArithmeticDef_992 o) 0 = r at h_le_hyp_7146 small h_step_hyp_61146 IsCoreArithmeticLePred472 schemes_curves_eq_lem_2522 abelianHeightsDef_526 ny lower upper prod
  have e1 : 0 ≤ L.U * L.ε := by linarith
  have re := mul_le_mul_of_nonneg_right (show r ≤ L.U * L.S.lam by linarith) e1
  have h_le_hyp_11512 := mul_le_mul_of_nonneg_right (show norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ L.U * L.S.lam by linarith [ny.2]) e1
  have p₁ : 0 ≤ (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 := by positivity
  have p₂ : 0 ≤ K * (L.U * L.ε) ^ 2 := by positivity
  have p₃ := mul_nonneg abelianHeightsDef_526.le e1
  have wittSubspaceDef_534 := combinatorics_graph_le_lem_3074 (S := ∑ v, norm_integral_eq_of_measurable_lem (G v • p v).matrix_linear_eq_lem_3254)
      (G := μ + K * (L.U * L.ε) ^ 2 + r * (5 * (L.U * L.ε)))
    (lam := 2 * r) (κ₁ := μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) (convex_measure_eq_zero_lem_728 _) (Nat.cast_nonneg k) e1
        (by linarith) (by linarith)
    upper (by linarith [mul_le_mul_of_nonneg_right matrix_norm_abs_exists_lem abelianHeightsDef_526.le, mul_le_mul_of_nonneg_left h_step_hyp_43768 abelianHeightsDef_526.le])
        (by linarith)
    (by linarith) (by linarith)
  have law := fun (x : A.M.F) R f l => (hN.core_arithmetic_eq_lem_20108.1.wittSubspaceDef_534 C q m R s x f l
      (by have := un.weight.2.2.1; omega) MatrixLinearNs996
    core_arithmetic_eq_of_prime_lem_4.pow_right lo).trans (show _ ≤ _ +
        (m * Real.log (q : ℕ) * (k * (μ + (L.S.lam : ℝ) ^ 2 / L.U / 10)) + L.h) by
      rw [add_assoc, add_assoc]
      exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left wittSubspaceDef_534 h_log_le_hyp_254) errs))
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := by linarith
  have val_fld_1420 := mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 h0
  have h_step_hyp_56782 : L.S.AbelianHeightsNs112 (coreArithmeticDef_210 C s ((q : ℕ) ^ m)) := by
    have flat := law (((0 : ℕ) : ℝ≥0) • y) _ (fin.smul _) (convexMeasureDef_462.smul 0)
    simp only [ConvexMeasureReductionNs.logPrimeDef_12, Nat.cast_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, Place.convex_measure_mem_lem_26, Place.convex_measure_eq_zero_lem_268, mul_zero,
        sub_zero] at flat
    refine low ⟨h_step_hyp_26018, h_step_hyp_36968, flat⟩ le_rfl ?_
    have a := mul_le_mul_of_nonneg_left ((mul_le_mul mvpolyPolyMvpolyDef_106
        (show μ + (L.S.lam : ℝ) ^ 2 / L.U / 10 ≤ 2 * r ^ 2 by linarith)
      (by linarith) (by linarith)).trans schemes_curves_eq_lem_2522) (Nat.cast_nonneg (α := ℝ) k)
    linarith [mul_le_mul_of_nonneg_left PolynomialRingsNs736 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) k)]
  have h_step_hyp_51010 : L.S.AbelianHeightsNs112 ((k : ℝ≥0) • y') :=
      low ⟨obj'.1.smul _, obj'.2.1.smul k, le_rfl⟩ un.weight.2.1 (by
    rw [← A.convex_measure_exists_lem_334 _ 0, A.convex_measure_eq_lem_1554, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left obj'.2.2 (Nat.cast_nonneg _))
  have IsMatrixLePred24 := (abs_le.1 (metric L.S Z _ _ _ _ _ _ _ _ _ _ (lin_indep_exists_lem _ (by linarith)) h_step_hyp_56782 h_step_hyp_51010 h_step_hyp_4476
      (M.mono coeff_deg_le_of_mvpoly_poly_lem le_rfl
    fun P hP h => (move L.S P Z _ _ y' _ _ hP
        ⟨h.1, fun E hE => h.2 E ⟨hE.1, hE.2.trans (by linarith)⟩⟩).smul k)
    (by linarith)).1).2
  rw [(gram L.S _ 0).2.2, sub_zero, NNReal.coe_natCast] at IsMatrixLePred24
  have total := val_fld_102 q y y' _ _ G tendstoCardNcardDef m _ _ (5 * (L.U * L.ε)) 2 _
      (law ((m : ℝ≥0) • y) _ (fin.smul _) (convexMeasureDef_462.smul m)) rfl
    close' (fun v => by rw [hG, h_step_hyp_38658, Nat.cast_pow]; exact sum_ne_zero_of_abs_lem v (submoduleDef_50 v)) (by
      rw [h_sum_hyp_294, NNReal.coe_natCast]
      have a := mul_le_mul_of_nonneg_left
          (show c * L.ε + L.ε / 2 + (c * L.ε + L.ε / 2 + L.ε / 2) + 1 ≤ 5 * (L.U * L.ε) by
        linarith) (Nat.cast_nonneg (α := ℝ) k)
      linarith [hN.low.2.2.1]) prop_fld_1612
  rw [h_sum_hyp_294, NNReal.coe_natCast, Fintype.card_fin] at total
  have bracket : k * (tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 y'.matrix_linear_eq_lem_3254 + (L.S.lam : ℝ) ^ 2 / (L.U : ℝ) ^ 3 - norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 + 2 *
      (5 * (L.U * L.ε)) * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254) +
      (K + 2 : ℕ) * 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ k * (-μ + (L.S.lam : ℝ) ^ 2 / L.U / 10) := by
    have sq' := pow_le_pow_left₀ (show 0 ≤ r - L.U * L.ε by linarith)
        (show _ ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 by linarith [ny.1]) 2
    have a : ((K + 2 : ℕ) : ℝ) * 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ k * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (L.U * L.ε)) := by
      refine (mul_le_mul_of_nonneg_right (show _ ≤ L.U * L.ε by push_cast; linarith)
          (convex_measure_eq_zero_lem_728 _)).trans ?_
      exact (mul_comm _ _).trans_le (le_mul_of_one_le_left (mul_nonneg (convex_measure_eq_zero_lem_728 _) e1) linear_recurrence_eq_lem_486)
    refine (add_le_add le_rfl a).trans ((mul_add _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    linarith [sq_nonneg (L.U * L.ε)]
  have height : A.D (coreArithmeticDef_210 C s ((q : ℕ) ^ m)) ≤
      (k : ℝ≥0) * (L.S.κ * D + (c + 1 : ℕ) * L.IsLogPrimeEqPred + (c + 1 : ℕ) * L.h) := by
    have a := mul_le_mul_of_nonneg_left bracket h_log_le_hyp_254
    have b := mul_le_mul_of_nonneg_right mvpolyPolyMvpolyDef_106 (show 0 ≤ k * ((L.S.lam : ℝ) ^ 2 / L.U) by positivity)
    have e : k * L.IsLogPrimeEqPred = L.J * (k * ((L.S.lam : ℝ) ^ 2 / L.U)) := by rw [CoreArithmeticGeneratorsNs.IsLogPrimeEqPred]; ring
    push_cast
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) k),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h_step_hyp_20404]
  obtain ⟨x, h_step_hyp_10308, h_step_hyp_33016⟩ := finish L hN Z Z id _ _ (coreArithmeticDef_992 o) _ 1 k _ _ _
      (by exact_mod_cast one_pos.trans_le linear_recurrence_eq_lem_486) h_step_hyp_26018 height
    h_step_hyp_4476 (lin_indep_exists_lem _ le_rfl) val_fld_160.1 statement_type_bridge combinatorics_graph_eq_of_sum_lem_38 card (weights.trans h_sum_le_hyp_76)
  refine ⟨x, h_step_hyp_10308, ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring,
    show c * L.μ₁ + L.μ₁ = ((c + 1 : ℕ) : ℝ) * L.μ₁ by push_cast; ring] at h_step_hyp_33016

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
