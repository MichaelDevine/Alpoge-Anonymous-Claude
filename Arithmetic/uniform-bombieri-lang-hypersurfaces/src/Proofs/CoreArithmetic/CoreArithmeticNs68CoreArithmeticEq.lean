module

public import Proofs.CoreArithmetic.CoreArithmeticNs68CoreArithmeticNe

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs68
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : ConvexMeasureNs1988 B Z W V X} {y : V → EuclideanPlaneR2}
  (h0 : T ≠ 0) (hy : 0 < Flat.PolynomialRingsNs1990 y) {D : ConvexMeasureNs2180 B} {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀)
include h0 hy hD

theorem core_arithmetic_eq_lem_7202 (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y) (N n : ℕ) :
    IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost ((T.tensorPower N).tensorKronecker (T.tensorPower n)) y D.node D.pos
      ((N + n) * MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.mvpoly_poly_val_exists_lem b)) fun b => integralDef_36 (D.mvpoly_poly_val_exists_lem b) := by
  have hP : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) fun b => convexHull ℝ (D.mvpoly_poly_val_exists_lem b) := fun b =>
    ⟨(core_arithmetic_eq_lem_11468 hD b).convexHull, (core_arithmetic_eq_lem_532 D b).isCompact_convexHull ℝ, convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, zmodDef_48⟩ := core_arithmetic_exists_of_closed_abs_lem F h0 hy hP
  have hmem : ∀ a, D.pos a ∈ D.mvpoly_poly_val_exists_lem (D.node a) := fun a => ⟨a, rfl, rfl⟩
  have h := hψ.tensor_liouville_eq_lem_410 F hy (core_arithmetic_ne_zero_lem_108 (core_arithmetic_ne_zero_lem_650 h0 N) (core_arithmetic_ne_zero_lem_650 h0 n)) (tensorLiouvilleDef_54 y) D.node
    (fun a => ⟨D.pos a, hR _ (hmem a)⟩) fun a => subset_convexHull ℝ _ (hmem a)
  rw [ψ.mul _ (core_arithmetic_ne_zero_lem_650 h0 N) (core_arithmetic_ne_zero_lem_650 h0 n), ψ.pow, ψ.pow, zmodDef_48, ← add_mul] at h
  simpa only [convex_measure_eq_lem_2460 (core_arithmetic_eq_lem_532 D _).isBounded] using! h

theorem sum_le_lem_1222 (hγ : 0 < γ₀) {K : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K) (h_ne_zero_hyp_1494 : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (h_sum_hyp_86 : κ * ∑ b, integralDef_36 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K' → (∀ b, K' b ⊆ K b) → δ ≤ ∑ b, (integralDef_36 (K b) - integralDef_36 (K' b)) →
      MatrixLinearNs1182 F T y K + θ ≤ MatrixLinearNs1182 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    MatrixLinearNs1182 F T y K - κ * δ + κ * ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b)) ≤
      MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.IsAbsSumLePred12 t b) := by
  obtain ⟨hX, core_arithmetic_eq_lem_712⟩ := core_arithmetic_subset_lem_46 hK (core_arithmetic_eq_lem_8538 D t) (core_arithmetic_eq_lem_14528 hD hγ t) fun b =>
    (core_arithmetic_subset_lem_54 hD ht b).trans (convexHull_min (h_ne_zero_hyp_1494 b) (hK b).2.2.1)
  have h_step_hyp_50860 : ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b)) ≤ ∑ b, (integralDef_36 (K b) - integralDef_36 (convexHull ℝ (D.IsAbsSumLePred12 t b))) :=
    sum_le_sum fun b _ => by
      rw [convex_measure_eq_lem_2460 (core_arithmetic_eq_lem_8538 D t b).isBounded]
      linarith [abs_le_lem_514 (h_ne_zero_hyp_1494 b) (hK b).2.1.isBounded]
  rcases le_total δ (∑ b, (integralDef_36 (K b) - integralDef_36 (convexHull ℝ (D.IsAbsSumLePred12 t b)))) with hle | hle
  · have core_arithmetic_eq_lem_7230 : ∑ b, (integralDef_36 (K b) - integralDef_36 (convexHull ℝ (D.IsAbsSumLePred12 t b))) ≤ ∑ b, integralDef_36 (K b) :=
      sum_le_sum fun b _ => sub_le_self _ (abs_le_lem_2134 (hX b).2.1.isBounded)
    linarith [hθ _ hX core_arithmetic_eq_lem_712 hle, mul_le_mul_of_nonneg_left (h_step_hyp_50860.trans core_arithmetic_eq_lem_7230) hκ, mul_nonneg hκ hδ]
  · linarith [tensor_liouville_le_lem_104 F h0 hy hX hK core_arithmetic_eq_lem_712, mul_le_mul_of_nonneg_left (h_step_hyp_50860.trans hle) hκ]

theorem core_arithmetic_prop_of_log_card_lem_22 [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y) {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h_log_hyp_244 : Flat.PolynomialRingsNs1990 y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b)) * Real.log (Fintype.card W) ≤
      F.val (core_arithmetic_eq_lem_4396 (T.coreArithmeticDef_24 D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b)) ≤ MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.IsAbsSumLePred12 t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.mvpoly_poly_val_exists_lem b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt (max 0 (Fintype.card D.C * (Flat.PolynomialRingsNs1990 y * Real.log 2) / η))
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, h_le_hyp_10248, zmodDef_48⟩ := core_arithmetic_prop_of_sum_lem_148 F h0 hy hD hγ hR hκ he hε' (q * r)
    (mul_pos hq (by exact_mod_cast (le_max_left _ _).trans_lt hr))
  obtain ⟨n, hn⟩ : ∃ n, n = r * m := ⟨_, rfl⟩
  have h_le_hyp_12796 : ((q * r * m : ℕ) : ℝ) = q * n := by rw [hn, mul_assoc, Nat.cast_mul]
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hn ▸ Nat.le_mul_of_pos_right r (Nat.pos_of_mul_pos_left hN)
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := ((le_max_left _ _).trans_lt hr).trans_le hrn
  have diff_on_diff_exists_lem_8 : ∀ (L : Type) [Fintype L], Real.log (Fintype.card (Fin n → L)) = n * Real.log (Fintype.card L) :=
    fun L _ => by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_exists_hyp_160 := core_arithmetic_le_of_log_card_lem F hD (T.tensorPower (q * r * m)) (T.tensorPower n) (core_arithmetic_ne_zero_lem_650 h0 n) y (core_arithmetic_le_lem_4712 hD hR) t hact
    (core_arithmetic_eq_lem_7202 F h0 hy hD hR _ n) fun i => le_trans (by
      rw [diff_on_diff_exists_lem_8, h_le_hyp_12796]
      have h1 := mul_le_mul_of_nonneg_left h_log_hyp_244 core_arithmetic_le_lem_1142.le
      have h2 := mul_le_mul_of_nonneg_left (hD.prop_fld_390 i) (by positivity : 0 ≤ κ * (q * n))
      linarith) (h_le_hyp_10248 i)
  have h_step_hyp_19802 := (mul_le_mul_of_nonneg_left hs core_arithmetic_le_lem_1142.le).trans (core_arithmetic_le_lem_1144 F T D.node n _)
  have h_eq_hyp_126 : Fintype.card D.C * (Flat.PolynomialRingsNs1990 y * Real.log 2) ≤ n * η :=
    (div_le_iff₀ hη).1 (((le_max_right _ _).trans hr.le).trans hrn)
  rw [diff_on_diff_exists_lem_8, diff_on_diff_exists_lem_8, h_le_hyp_12796] at h_exists_hyp_160
  rw [h_le_hyp_12796] at zmodDef_48
  refine le_of_mul_le_mul_left ?_ core_arithmetic_le_lem_1142
  linarith

omit hD in
theorem core_arithmetic_le_of_log_surj_lem [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlaneR2), Function.Surjective node →
      s + (∑ b, integralDef_36 (IsAbsLePred4 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (core_arithmetic_eq_lem_4396 (T.coreArithmeticDef_24 node) (Sum.elim y pos))) : s ≤ MatrixLinearNs1182 F T y fun _ => tensorLiouvilleDef_92 y := by
  obtain ⟨K, hK, hE, hθ⟩ := sum_le_lem_1264 F h0 hy
  have IsConvexMeasureExistsPred82 := Real.log_natCast_nonneg (Fintype.card Z)
  suffices main : ∀ ε > 0, s ≤ MatrixLinearNs1182 F T y K + ε * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) by
    refine hE ▸ le_of_forall_pos_le_add fun η hη => ?_
    have hc : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
    exact div_mul_cancel₀ η hc.ne' ▸ main _ (div_pos hη hc)
  intro ε hε
  obtain ⟨γ₀, hγ, h_step_hyp_36710⟩ := convex_measure_subset_of_compact_convex_lem K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) hε
  obtain ⟨c, hc, h_lt_hyp_1422⟩ : ∃ c > 0, c * γ₀ = Flat.PolynomialRingsNs1990 y * (1 + Real.log (Fintype.card Z)) :=
    ⟨_, by positivity, div_mul_cancel₀ _ hγ.ne'⟩
  obtain ⟨θ, h_ne_zero_hyp_2022, hθ⟩ := hθ (ε / c) (div_pos hε hc)
  obtain ⟨q, hq⟩ := exists_nat_gt (max 0 (c * (∑ b, integralDef_36 (K b)) / θ))
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := (le_max_left _ _).trans_lt hq
  have h_sum_hyp_86 : c / q * ∑ b, integralDef_36 (K b) ≤ θ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' polynomial_rings_eq_lem_1442]
    exact (div_le_iff₀ h_ne_zero_hyp_2022).1 ((le_max_right _ _).trans hq.le)
  have hε' : 0 < ε / (2 * q + 1) := by positivity
  obtain ⟨S, hS, h_coeff_mem_hyp_10⟩ := tensor_liouville_le_lem_260 F h0 hy hK hε'
  obtain ⟨D, hD, h_step_hyp_56438⟩ := h_step_hyp_36710 S fun b => (hS b).2
  have hΦ := (tensor_liouville_le_lem_104 F h0 hy
    (core_arithmetic_subset_lem_46 hK (fun b => (S b).finite_toSet) (fun b => (hS b).1) fun b => (hS b).2).1
    (core_arithmetic_subset_lem_46 hK (core_arithmetic_eq_lem_532 D) (core_arithmetic_eq_lem_11468 hD) fun b => (h_step_hyp_56438 b).2).1
    fun b => convexHull_mono (h_step_hyp_56438 b).1).trans h_coeff_mem_hyp_10
  have h_exists_hyp_160 := core_arithmetic_prop_of_log_card_lem_22 F h0 hy hD hγ (fun b => (h_step_hyp_56438 b).2.trans (hK b).2.2.2) (Nat.cast_pos.1 polynomial_rings_eq_lem_1442)
    (div_pos hc polynomial_rings_eq_lem_1442).le (by rw [div_mul_cancel₀ c polynomial_rings_eq_lem_1442.ne', h_lt_hyp_1422]; linarith) (h D.A D.node D.pos hD.combinatorics_graph_eq_lem_462)
    (sum_le_lem_1222 F h0 hy hD hγ hK (fun b => (h_step_hyp_56438 b).2) (div_pos hε hc).le (div_pos hc polynomial_rings_eq_lem_1442).le h_sum_hyp_86 hθ) hε'
  have h1 : q * (c / q * (ε / c)) = ε := by field_simp
  have h2 := mul_div_cancel₀ ε (by positivity : (2 * q + 1 : ℝ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left hΦ (by positivity : (0 : ℝ) ≤ q + 1)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs68
