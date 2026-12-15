import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart16
import Proofs.ConvexMeasure.ExplicitBoundsExpAbsStruct12

open scoped NNReal
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

section
variable {A : MatrixLinearNs110} {q : Nat.Primes} {σ : Type} [Fintype σ] {Z : σ → ExplicitBounds.convexMeasureDef_228} {pt : A.X q}

theorem core_arithmetic_le_lem_3968 : CoreArithmeticNs650 Z pt id 0 0 :=
  ⟨1, (by simp [ExplicitBounds.IsConvexMeasureExistsPred96, MatrixLinearNs370.card_abs_prod_le_lem] : IsConvexMeasureExistsPred96 Z Z 0), by simp⟩

theorem CoreArithmeticNs650.mono {φ : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : CoreArithmeticNs650 Z pt φ p δ) (hp : p ≤ p') (hδ : δ ≤ δ') : CoreArithmeticNs650 Z pt φ p' δ' :=
  let ⟨g, hg, hd⟩ := hφ
  ⟨g, hg.trans hp, hd.trans hδ⟩

theorem CoreArithmeticNs650.comp (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α)) {φ φ' : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : CoreArithmeticNs650 Z pt φ p δ) (hφ' : CoreArithmeticNs650 Z pt φ' p' δ') :
    CoreArithmeticNs650 Z pt (φ' ∘ φ) (p + p') (δ + δ') := by
  obtain ⟨g, hg, hd⟩ := hφ
  obtain ⟨g', hg', hd'⟩ := hφ'
  refine ⟨g * g', ?_, ?_⟩
  · have hloc : ∀ β, Loc (coreArithmeticDef_2882 φ' Z β) := fun β =>
      (MatrixLinearNs370.Loc.coreArithmeticDef_34 IsConvexMeasureExistsPred82).comp fun v => φ' v β
    rw [convex_measure_eq_lem_1642, add_comm]
    exact convex_measure_exists_lem_286 _ _ _ _ _ (convex_measure_eq_lem_4000 _ _ _ g (fun α => (IsConvexMeasureExistsPred82 α).convex_measure_eq_lem_1760 g') hloc hg')
      (convex_measure_eq_lem_3636 _ _ _ hg fun β v => φ' v β)
  · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
          rw [mul_smul]; exact dist_triangle _ _ _
      _ ≤ δ + δ' := by rw [_root_.dist_smul]; linarith

theorem CoreArithmeticNs650.core_arithmetic_prop_lem_1400 {φ : (σ → ℤ) → σ → ℤ} {p δ : ℝ} (mvpoly_poly_eq_zero_lem_82 : A.X q)
    (hφ : CoreArithmeticNs650 Z pt φ p δ) : CoreArithmeticNs650 Z mvpoly_poly_eq_zero_lem_82 φ p (δ + 2 * dist pt mvpoly_poly_eq_zero_lem_82) := by
  obtain ⟨g, hg, hd⟩ := hφ
  refine ⟨g, hg, ?_⟩
  calc dist (g • mvpoly_poly_eq_zero_lem_82) mvpoly_poly_eq_zero_lem_82 ≤ dist (g • mvpoly_poly_eq_zero_lem_82) (g • pt) + dist (g • pt) pt + dist pt mvpoly_poly_eq_zero_lem_82 :=
        dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * dist pt mvpoly_poly_eq_zero_lem_82 := by rw [_root_.dist_smul, dist_comm mvpoly_poly_eq_zero_lem_82]; linarith

end

section
variable {A : MatrixLinearNs110}

private theorem core_arithmetic_le_of_prime_lem_60 (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).nu_2 ((m : ℝ≥0) • x)) ((A.pl q).nu_2 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).abs_eq_zero_lem_218 _ _).1.trans ?_
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1176 (A.pl q).convex_measure_eq_lem_1214 x y) (Nat.cast_nonneg m)

private theorem core_arithmetic_le_lem_3558 {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) :
    dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk' : (k : ℝ≥0) ≠ 0 := by positivity
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul schemes_curves_mem_lem_272 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

end

namespace CombinatoricsGraphNs514
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CombinatoricsGraphNs514 d n}

theorem CombinatoricsGraphNs192.log_le_lem_1264 (h : K.CombinatoricsGraphNs192) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → ExplicitBounds.convexMeasureDef_228} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F}
    (hc : K.CoreArithmeticStruct166 Z z α γ a y) :
    K.level.CoreArithmeticNs3990 K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.val_fld_3760 ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → CoreArithmeticNs650 (A := A) (q := q) Z
        ((A.pl q).nu_2 ((m : ℝ≥0) • y)) (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.mvpolyPolyFinrankDef 59) := by
  have hb := h.core_arithmetic_eq_lem_8706
  obtain ⟨f, hf, B, hB, core_arithmetic_exists_lem_630⟩ := h.witt_subspace_prop_lem_460 Z z α γ a y hc
  refine ⟨B, hB, fun q hqW h_step_hyp_45578 m val_fld_2332 matrix_eq_zero_lem_168 => ?_⟩
  have core_arithmetic_exists_lem_630 := core_arithmetic_exists_lem_630 q hqW h_step_hyp_45578 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have h_log_exp_eq_hyp_2 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have h_step_hyp_47216 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.val_fld_3760) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), h_log_exp_eq_hyp_2, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.val_fld_3760) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.core_arithmetic_le_lem_914 60), mul_comm]
      exact hb.normDef_24.2.1
    have h3 := hb.core_arithmetic_le_lem_2876 hb.normDef_24.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.normDef_24.1.le (hb.core_arithmetic_le_lem_914 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := convex_measure_eq_lem_3284 Z (convexMeasureDef_582 Z α γ 1 (u : ℤ))
    z 0 _ hc.val_fld_160
    (convex_measure_eq_lem_6908 Z z 0 hc.val_fld_160 α γ hc.ne (u : ℤ))
  have zmodZmodDef_144 : ExplicitBounds.IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) (convexMeasureDef_582 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have h_step_hyp_20312 : ExplicitBounds.IsConvexMeasureExistsPred96 (convexMeasureDef_894 g Z) (convexMeasureDef_582 Z α γ 1 (u : ℤ)) K.π :=
    le_trans zmodZmodDef_144 (div_le_self hb.normDef_24.1.le (hb.core_arithmetic_le_lem_3050 20))
  have happ : coreArithmeticDef_2882 (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      convexMeasureDef_582 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [coreArithmeticDef_2882, convexMeasureDef_582, hu]
    · simp [coreArithmeticDef_2882, convexMeasureDef_582, hβ]
  refine ⟨g, happ ▸ zmodZmodDef_144, ?_⟩
  have schemes_curves_mem_lem_272 : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.mvpolyPolyFinrankDef 60 := hb.core_arithmetic_le_lem_5662 le_rfl
  have matrix_linear_le_lem_2438 := core_arithmetic_prop_of_card_lem_42 hb (Z' := convexMeasureDef_582 Z α γ 1 (u : ℤ)) g hc.val_fld_160 hc.matrix_linear_mem_of_mvpoly_poly_lem_134 hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (hb.core_arithmetic_le_lem_5590 (show 0 < 59 by norm_num))
  have hy := CoreArithmeticNs3568.core_arithmetic_prop_lem_442 hb hc.card_eq_lem_318 hc.rep
  have h_step_hyp_28404 : convexMeasureDef_582 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [convexMeasureDef_582]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [h_step_hyp_28404] at h0
  have d0 := CoreArithmeticNs3568.abs_le_lem_2208 hb matrix_linear_le_lem_2438.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have PolynomialRingsNs498 : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.mvpolyPolyFinrankDef 60 :=
    core_arithmetic_le_lem_3558 schemes_curves_mem_lem_272 he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.CoreArithmeticNs3568 (convexMeasureDef_582 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.mvpolyPolyFinrankDef 60) 99 1 :=
    CoreArithmeticNs3568.matrix_linear_eq_lem_8810 hb h_step_hyp_20312 (CoreArithmeticNs3568.smul hb g hc.val_fld_160.1 hy)
  have hU := hf u (by rw [h_log_exp_eq_hyp_2]; exact Real.exp_le_exp.2 matrix_eq_zero_lem_168)
  have d1 := CoreArithmeticNs3568.abs_le_lem_2208 hb (matrix_linear_le_lem_2438.2.2 h_step_hyp_20312) hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.convex_measure_eq_lem_4068 g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.mvpolyPolyFinrankDef 60 :=
    core_arithmetic_le_lem_3558 schemes_curves_mem_lem_272 he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have h_eq_hyp_2426 : g • (A.pl q).nu_2 ((m : ℝ≥0) • y) = (A.pl q).nu_2 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.convex_measure_eq_lem_3856 q g ((m : ℝ≥0) • y) 0 ((A.pl q).nu_2 0)).1]
    exact congrArg _ (A.convex_measure_eq_lem_4068 g _ y)
  have e1 := (core_arithmetic_le_of_prime_lem_60 q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have matrix_linear_eq_lem_9940 := (core_arithmetic_le_of_prime_lem_60 q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left PolynomialRingsNs498 (Nat.cast_nonneg m))
  rw [dist_comm] at matrix_linear_eq_lem_9940 core_arithmetic_exists_lem_630
  have h_lt_hyp_1430 := mul_le_mul_of_nonneg_left (hb.core_arithmetic_le_lem_548 (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have h_step_hyp_3144 : 0 ≤ (m : ℝ) * K.mvpolyPolyFinrankDef 60 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.core_arithmetic_le_lem_6698 60).le
  rw [h_eq_hyp_2426]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).nu_2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.mvpolyPolyFinrankDef 60) + m * K.mvpolyPolyFinrankDef 60 + m * (4 * K.mvpolyPolyFinrankDef 60) := by gcongr
    _ ≤ m * K.mvpolyPolyFinrankDef 59 := by linarith

end CombinatoricsGraphNs514

end ExplicitBounds.CoreArithmeticNs3364
