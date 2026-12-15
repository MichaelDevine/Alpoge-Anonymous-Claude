module

public import Proofs.CoreArithmetic.CoreArithmeticNs68CoreArithmeticNe
import Proofs.CoreArithmetic.CoreArithmeticNs726CoreArithmeticNePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs68
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : ConvexMeasureNs1988 B Z W V X} {y : V → EuclideanPlaneR2}
  (h0 : T ≠ 0) (hy : 0 < Flat.PolynomialRingsNs1990 y) {D : ConvexMeasureNs2180 B} {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀)
include h0 hy hD

theorem core_arithmetic_eq_lem_7202 (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y) (N n : ℕ) :
    IsCoreArithmeticPropPred92 F.toLogPlacedTensorCost ((T.tensorPower N).tensorKronecker (T.tensorPower n)) y D.node D.pos
      ((N + n) * MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.mvpoly_poly_val_exists_lem b)) fun b => integralDef_36 (D.mvpoly_poly_val_exists_lem b) := by
  have hB : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) fun b => convexHull ℝ (D.mvpoly_poly_val_exists_lem b) := fun b =>
    ⟨(core_arithmetic_eq_lem_11468 hD b).convexHull, (core_arithmetic_eq_lem_532 D b).isCompact_convexHull (𝕜 := ℝ),
      convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, core_arithmetic_eq_lem_15176⟩ := core_arithmetic_exists_of_closed_abs_lem F h0 hy hB
  have hN := CoreArithmeticNs726.core_arithmetic_ne_zero_lem_650 h0 N
  have hn := CoreArithmeticNs726.core_arithmetic_ne_zero_lem_650 h0 n
  have := ConvexMeasureNs1540.tensor_liouville_eq_lem_410 F hy hψ (core_arithmetic_ne_zero_lem_108 hN hn) (tensorLiouvilleDef_54 y) D.node
    (fun a => ⟨D.pos a, hR _ ⟨a, rfl, rfl⟩⟩) fun a => subset_convexHull ℝ _ ⟨a, rfl, rfl⟩
  simp only [ψ.mul _ hN hn, ψ.pow, core_arithmetic_eq_lem_15176, ← add_mul, convex_measure_eq_lem_2460 (core_arithmetic_eq_lem_532 D _).isBounded] at this
  exact this

theorem sum_le_lem_1222 (hγ : 0 < γ₀) {K : B → Set EuclideanPlaneR2} (hK : IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K)
    (h_ne_zero_hyp_1494 : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (h_sum_hyp_86 : κ * ∑ b, integralDef_36 (K b) ≤ θ)
    (hθ : ∀ K' : B → Set EuclideanPlaneR2, IsCompactConvexSubsetPred (tensorLiouvilleDef_92 y) K' → (∀ b, K' b ⊆ K b) →
      δ ≤ ∑ b, (integralDef_36 (K b) - integralDef_36 (K' b)) →
      MatrixLinearNs1182 F T y K + θ ≤ MatrixLinearNs1182 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    MatrixLinearNs1182 F T y K - κ * δ + κ * ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b)) ≤
      MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.IsAbsSumLePred12 t b) := by
  obtain ⟨hK', hsub⟩ := core_arithmetic_subset_lem_46 hK (core_arithmetic_eq_lem_8538 D t) (core_arithmetic_eq_lem_14528 hD hγ t) fun b =>
    (core_arithmetic_subset_lem_54 hD ht b).trans (convexHull_min (h_ne_zero_hyp_1494 b) (hK b).2.2.1)
  have hd : ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b)) ≤
      ∑ b, (integralDef_36 (K b) - integralDef_36 (convexHull ℝ (D.IsAbsSumLePred12 t b))) :=
    sum_le_sum fun b _ => by
      rw [convex_measure_eq_lem_2460 (core_arithmetic_eq_lem_8538 D t b).isBounded]
      linarith [abs_le_lem_514 (h_ne_zero_hyp_1494 b) (hK b).2.1.isBounded]
  by_cases h : δ ≤ ∑ b, (integralDef_36 (K b) - integralDef_36 (convexHull ℝ (D.IsAbsSumLePred12 t b)))
  · have h1 : ∑ b, (integralDef_36 (K b) - integralDef_36 (convexHull ℝ (D.IsAbsSumLePred12 t b))) ≤ ∑ b, integralDef_36 (K b) :=
      sum_le_sum fun b _ => by linarith [abs_le_lem_2134 (hK' b).2.1.isBounded]
    linarith [hθ _ hK' hsub h, mul_le_mul_of_nonneg_left (hd.trans h1) hκ, mul_nonneg hκ hδ]
  · linarith [tensor_liouville_le_lem_104 F h0 hy hK' hK hsub,
      mul_le_mul_of_nonneg_left (hd.trans (not_le.1 h).le) hκ]

theorem core_arithmetic_prop_of_log_card_lem_22 [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y)
    {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (h_log_hyp_244 : Flat.PolynomialRingsNs1990 y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, integralDef_36 (D.mvpoly_poly_val_exists_lem b)) * Real.log (Fintype.card W) ≤
      F.val (core_arithmetic_eq_lem_4396 (T.coreArithmeticDef_24 D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b)) ≤
        MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.IsAbsSumLePred12 t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.mvpoly_poly_val_exists_lem b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  have hc : ∀ (Y : Type) [Fintype Y] (k : ℕ), Real.log (Fintype.card (Fin k → Y)) =
      k * Real.log (Fintype.card Y) := fun Y _ k => by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (Fintype.card D.C * (Flat.PolynomialRingsNs1990 y * Real.log 2)) / (q * ε'))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, polynomial_rings_eq_lem_5442, zmodDef_48⟩ :=
    core_arithmetic_prop_of_sum_lem_148 F h0 hy hD hγ hR hκ he (half_pos hε') (q * r)
      (Nat.mul_pos hq (Nat.cast_pos.1 hr0))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have h_exists_hyp_160 := core_arithmetic_le_of_log_card_lem F hD (T.tensorPower (q * r * m)) (T.tensorPower (r * m)) (CoreArithmeticNs726.core_arithmetic_ne_zero_lem_650 h0 _) y
    (core_arithmetic_le_lem_4712 hD hR) t hact (core_arithmetic_eq_lem_7202 F h0 hy hD hR _ _) fun i => by
      have := mul_le_mul_of_nonneg_left (h_log_hyp_244.trans (mul_le_mul_of_nonneg_left (hD.prop_fld_390 i)
        (by positivity))) (by positivity : (0 : ℝ) ≤ r * m)
      have := polynomial_rings_eq_lem_5442 i
      rw [hc]
      push_cast at *
      linarith
  have := core_arithmetic_le_lem_1144 F T D.node (r * m) (Sum.elim y D.pos)
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r * m)
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < q * ε')).1 hr
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r * (q * ε'))
  rw [hc, hc] at h_exists_hyp_160
  push_cast at *
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < r * m)
  linarith

omit hD in
theorem core_arithmetic_le_of_log_surj_lem [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlaneR2),
      Function.Surjective node →
      s + (∑ b, integralDef_36 (IsAbsLePred4 node pos b)) * Real.log (Fintype.card W) ≤
        F.val (core_arithmetic_eq_lem_4396 (T.coreArithmeticDef_24 node) (Sum.elim y pos))) : s ≤ MatrixLinearNs1182 F T y fun _ => tensorLiouvilleDef_92 y := by
  obtain ⟨K, hK, witt_subspace_eq_lem_1574, artin_galois_exists_of_submodule_matrix_lem⟩ := sum_le_lem_1264 F h0 hy
  rw [← witt_subspace_eq_lem_1574]
  refine le_of_forall_pos_le_add fun e he => ?_
  have hL : 0 ≤ Real.log (Fintype.card Z) := Real.log_natCast_nonneg _
  have hd : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
  set e1 := e / (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z))
  have he1 : 0 < e1 := div_pos he hd
  obtain ⟨g, hg, hcap⟩ := convex_measure_subset_of_compact_convex_lem K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) he1
  set c := Flat.PolynomialRingsNs1990 y * (1 + Real.log (Fintype.card Z)) / g with h2
  have hc : 0 < c := by positivity
  obtain ⟨θ, hθ, h_step_hyp_9248⟩ := artin_galois_exists_of_submodule_matrix_lem (e1 / c) (by positivity)
  have hV : 0 ≤ ∑ b, integralDef_36 (K b) := sum_nonneg fun b _ => abs_le_lem_2134 (hK b).2.1.isBounded
  obtain ⟨q, hq⟩ := exists_nat_gt (c * (∑ b, integralDef_36 (K b)) / θ)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨S, hS, h_step_hyp_36616⟩ := tensor_liouville_le_lem_260 F h0 hy hK (ε := e1 / (2 * q + 1)) (by positivity)
  obtain ⟨D, hD, h_step_hyp_56438⟩ := hcap S fun b => (hS b).2
  have hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ K b := fun b => (h_step_hyp_56438 b).2
  have hP := tensor_liouville_le_lem_104 F h0 hy (core_arithmetic_subset_lem_46 hK (fun b => (S b).finite_toSet)
    (fun b => Finset.coe_nonempty.2 (hS b).1) fun b => (hS b).2).1
    (core_arithmetic_subset_lem_46 hK (core_arithmetic_eq_lem_532 D) (core_arithmetic_eq_lem_11468 hD) hR).1 fun b => convexHull_mono (h_step_hyp_56438 b).1
  have := core_arithmetic_prop_of_log_card_lem_22 F h0 hy hD hg (fun b => (hR b).trans (hK b).2.2.2) (Nat.cast_pos.1 polynomial_rings_eq_lem_1442)
    (κ := c / q) (by positivity)
    (by rw [div_mul_cancel₀ _ polynomial_rings_eq_lem_1442.ne', h2, div_mul_cancel₀ _ hg.ne']; nlinarith)
    (h D.A D.node D.pos hD.combinatorics_graph_eq_lem_462) (sum_le_lem_1222 F h0 hy hD hg hK hR (by positivity) (by positivity)
      (by rw [div_mul_eq_mul_div, div_le_iff₀ polynomial_rings_eq_lem_1442]; linarith [(div_lt_iff₀ hθ).1 hq]) h_step_hyp_9248)
    (ε' := e1 / (2 * q + 1)) (by positivity)
  have : (q : ℝ) * (c / q * (e1 / c)) = e1 := by field_simp
  have : (2 * q + 1) * (e1 / (2 * q + 1)) = e1 := by field_simp
  have : e1 * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) = e := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_le_mul_of_nonneg_left (hP.trans h_step_hyp_36616) (by positivity : (0 : ℝ) ≤ q + 1)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs68
