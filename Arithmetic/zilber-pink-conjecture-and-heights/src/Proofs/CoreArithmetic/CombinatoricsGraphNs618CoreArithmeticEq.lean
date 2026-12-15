module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem core_arithmetic_eq_lem_8030 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W) {σ : Type} (s : Finset σ)
    (u : σ → c.W'.M.F) : c.convexMeasureDef_4 (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => c.convexMeasureDef_4 (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simpa using c.convex_measure_eq_zero_lem_332
  | cons x l ih => simp only [List.map_cons, List.foldr_cons, c.convex_measure_eq_lem_510, ih]

theorem core_arithmetic_prop_lem_2494 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W) {x : c.W'.M.F} (h : ConvexMeasureExactNs2 x) :
    ConvexMeasureExactNs2 (c.convexMeasureDef_4 x) := by
  intro k
  rw [(c.convex_measure_eq_lem_6380 x).1, (c.convex_measure_eq_lem_6734 x x).2]
  exact h k

theorem core_arithmetic_le_lem_2574 {A T : ℝ} (hA : 0 < A) (hT : 100 ≤ T) :
    (A * T ^ 4) ^ 2 * (2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2) ^ 100 ≤ (A / T ^ 200) ^ 2 := by
  have val_fld_2864 : 0 < T := by linarith
  have core_arithmetic_prop_lem_2620 : 2 * ((100 : ℕ) : ℝ) * (A * T) ^ 2 / (A * T ^ 4) ^ 2 = 200 / T ^ 6 := by
    field_simp
    ring
  rw [core_arithmetic_prop_lem_2620]
  have h2 : 200 / T ^ 6 ≤ 2 / T ^ 5 := by
    have e : 200 / T ^ 6 = (200 / T) / T ^ 5 := by field_simp
    rw [e]
    gcongr
    rw [div_le_iff₀ val_fld_2864]
    linarith
  have h3 : (200 / T ^ 6) ^ 100 ≤ (2 / T ^ 5) ^ 100 := by gcongr
  have h4 : (2 : ℝ) ^ 100 ≤ T ^ 92 := by
    calc (2 : ℝ) ^ 100 ≤ 100 ^ 92 := by norm_num
      _ ≤ T ^ 92 := by gcongr
  calc (A * T ^ 4) ^ 2 * (200 / T ^ 6) ^ 100 ≤ (A * T ^ 4) ^ 2 * (2 / T ^ 5) ^ 100 := by gcongr
    _ = A ^ 2 * 2 ^ 100 / T ^ 492 := by field_simp
    _ ≤ A ^ 2 * T ^ 92 / T ^ 492 := by gcongr
    _ = (A / T ^ 200) ^ 2 := by field_simp

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232)

theorem core_arithmetic_prop_of_zmod_lem_56 {σ : Type} [Fintype σ] [DecidableEq σ] {ω : ConvexMeasureNs10} {n : ℕ} {b : σ → ℕ → ℝ → ℝ≥0}
    (hb : ∀ α, ConvexMeasureNs1910 n (b α)) {V : σ → towerBound → ℤ} {ε e τ R B A T ζ : ℝ} {y : w.A.M.F} (hy : IsRat w.d y R B)
    (matrix_linear_mem_lem_1702 : w.SchemesCurvesNs116 ω n ε e τ b V y) (hε : ε < 1)
    (hE : ∀ P ∈ ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (fun o α => E α o) ∧
      ∀ α, card_abs_prod_le_lem (fun o => E α o ≠ matrixLinearDef_666 _ (V α) o) ≤ τ)
    (h_step_hyp_16176 : ∀ P ∈ ω.S, ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), MatrixLinearNs1134 (fun o α => E α o) →
      norm_integral_eq_of_measurable_lem (w.ideal_mem_of_mvpoly_poly_lem P n b E) ≤ A * ζ)
    (hA : 1 ≤ A) (hT : 100 ≤ T) (hζ : 0 ≤ ζ) (h_step_hyp_31648 : ζ ≤ T) (he : 0 ≤ e) (h_step_hyp_44916 : e ≤ A) :
    ∃ z : w.A.M.F, w.A.ConvexMeasureReductionNs2 z ∧ ConvexMeasureNs836 z (⌈2 * A * T ^ 4⌉₊ + 4) ∧ w.d.D z ≤ w.d.D y ∧ |z.integrable_integral_eq_of_tendsto_lem| ≤ 2 ∧
      dist z y ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
  classical
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_1368 : 0 < A := by linarith
  have hm1 : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  obtain ⟨P, hP, hQ⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω matrix_linear_mem_lem_1702 hε
  obtain ⟨E, h_step_hyp_57612, h_mem_hyp_1912⟩ := hE P hP
  have hm : dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P n b E) ≤ e := hQ E h_step_hyp_57612 h_mem_hyp_1912
  have hnm : norm_integral_eq_of_measurable_lem (w.ideal_mem_of_mvpoly_poly_lem P n b E) ≤ A * T :=
    (h_step_hyp_16176 P hP E h_step_hyp_57612).trans (mul_le_mul_of_nonneg_left h_step_hyp_31648 h_ne_zero_hyp_1368.le)
  have h7 : 7 ≤ (P : ℕ) := ω.prop_fld_2172 P hP
  have h_ncard_lt_hyp : w.ideal_mem_of_mvpoly_poly_lem P n b E = (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P h7) n b fun o α => E α o) := by
    unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem Cone.ideal_mem_of_mvpoly_poly_lem
    rw [core_arithmetic_eq_lem_8030]
    congr 1
    funext α
    simp [CombinatoricsGraphNs232.cone_2, h7]
  have hsub : ConvexMeasureExactNs2 (w.ideal_mem_of_mvpoly_poly_lem P n b E) := by
    rw [h_ncard_lt_hyp]
    exact core_arithmetic_prop_lem_2494 _ fun k => Cone.convex_measure_eq_lem_4126 (w.sys P h7) hb h_step_hyp_57612 k
  set a : ℝ≥0 := ⟨A * T ^ 4, by positivity⟩ with h_step_hyp_7092
  have ha : (a : ℝ) = A * T ^ 4 := rfl
  have ha0 : (0 : ℝ≥0) < a := by
    rw [← NNReal.coe_lt_coe, ha, NNReal.coe_zero]
    positivity
  have htail : dist (w.ideal_mem_of_mvpoly_poly_lem P n b E) ((w.ideal_mem_of_mvpoly_poly_lem P n b E).convex_measure_le_lem_8 a) ≤ A / T ^ 200 := by
    have h1 := hsub.convex_measure_le_lem_1708 hnm ha0 (k := 100) (by norm_num)
    rw [ha] at h1
    have h2 := core_arithmetic_le_lem_2574 h_ne_zero_hyp_1368 hT
    have hd := dist_nonneg (x := w.ideal_mem_of_mvpoly_poly_lem P n b E) (y := (w.ideal_mem_of_mvpoly_poly_lem P n b E).convex_measure_le_lem_8 a)
    have hc : 0 ≤ A / T ^ 200 := by positivity
    nlinarith [h1.trans h2]
  have h_step_hyp_28838 : dist y (y.convex_measure_le_lem_8 a) = dist (w.A.primeDef_126 P y) ((w.A.primeDef_126 P y).convex_measure_le_lem_8 a) := by
    have h1 := FilteredRingGrading.measurable_abs_integral_le_lem_2 a y
    have h2 := FilteredRingGrading.measurable_abs_integral_le_lem_2 a (w.A.primeDef_126 P y)
    rw [MatrixLinearNs110.convex_measure_eq_lem_7070] at h2
    have hsq : dist y (y.convex_measure_le_lem_8 a) ^ 2 = dist (w.A.primeDef_126 P y) ((w.A.primeDef_126 P y).convex_measure_le_lem_8 a) ^ 2 := by rw [h1, h2]
    have d1 := dist_nonneg (x := y) (y := y.convex_measure_le_lem_8 a)
    have d2 := dist_nonneg (x := w.A.primeDef_126 P y) (y := (w.A.primeDef_126 P y).convex_measure_le_lem_8 a)
    apply le_antisymm <;> nlinarith
  have h_step_hyp_26082 : dist y (y.convex_measure_le_lem_8 a) ≤ 2 * e + A / T ^ 200 := by
    rw [h_step_hyp_28838]
    have hl : dist ((w.ideal_mem_of_mvpoly_poly_lem P n b E).convex_measure_le_lem_8 a) ((w.A.primeDef_126 P y).convex_measure_le_lem_8 a) ≤ e := by
      have := (FilteredRingGrading.abs_integral_eq_lem_10 a).dist_le_mul (w.ideal_mem_of_mvpoly_poly_lem P n b E) (w.A.primeDef_126 P y)
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans (by rw [dist_comm]; exact hm)
    calc dist (w.A.primeDef_126 P y) ((w.A.primeDef_126 P y).convex_measure_le_lem_8 a)
        ≤ dist (w.A.primeDef_126 P y) (w.ideal_mem_of_mvpoly_poly_lem P n b E) + dist (w.ideal_mem_of_mvpoly_poly_lem P n b E) ((w.ideal_mem_of_mvpoly_poly_lem P n b E).convex_measure_le_lem_8 a) +
            dist ((w.ideal_mem_of_mvpoly_poly_lem P n b E).convex_measure_le_lem_8 a) ((w.A.primeDef_126 P y).convex_measure_le_lem_8 a) := dist_triangle4 _ _ _ _
      _ ≤ e + A / T ^ 200 + e := by gcongr
      _ = 2 * e + A / T ^ 200 := by ring
  have h_eq_hyp_8354 : |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem| ≤ dist y (y.convex_measure_le_lem_8 a) := by
    have hpy := FilteredRingGrading.convex_measure_le_lem_2794 hm1 (y.convex_measure_le_lem_8 a) y
    rw [hy.mean, sub_zero] at hpy
    have hsq : (y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem ^ 2 ≤ dist y (y.convex_measure_le_lem_8 a) ^ 2 := by
      rw [dist_comm, hpy]
      nlinarith [sq_nonneg (dist (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 y.matrix_linear_eq_lem_3254)]
    have d1 := dist_nonneg (x := y) (y := y.convex_measure_le_lem_8 a)
    rw [abs_le]
    constructor <;> nlinarith
  have h_mem_hyp_3636 : dist (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a) ≤ |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem| := by
    have h := FilteredRingGrading.convex_measure_le_lem_2794 hm1 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a)
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hm1, dist_self, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm1] at h
    have hsq : dist (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a) ^ 2 = |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem| ^ 2 := by
      rw [h, sq_abs]
      ring
    have d1 := dist_nonneg (x := (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254) (y := y.convex_measure_le_lem_8 a)
    have d2 := abs_nonneg (y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem
    nlinarith
  have hy' : IsRat w.d y R (w.d.D y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  have hc := hy'.convex_measure_le_lem_8 w.witt_subspace_eq_of_mvpoly_poly_lem_350 a
  have h_step_hyp_47216 : A / T ^ 200 ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have val_fld_1524 : 3 ≤ T ^ 4 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hR' : (a : ℝ) + |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem| + 2 * 1 ≤ ((⌈2 * A * T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil (2 * A * T ^ 4)
    push_cast
    rw [ha]
    nlinarith [h_eq_hyp_8354, h_step_hyp_26082]
  obtain ⟨z, hzf, h_step_hyp_62768, h_step_hyp_12788, h_diff_hyp_86, h_step_hyp_19340⟩ := hc.convex_measure_prop_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 one_pos hR'
  refine ⟨z, hzf, ⟨fun x => by simpa using h_step_hyp_62768.1 x, by simpa using h_step_hyp_62768.2.1,
    h_step_hyp_62768.2.2 _ (by push_cast; linarith)⟩, h_step_hyp_12788, by simpa using h_step_hyp_19340, ?_⟩
  calc dist z y ≤ dist z (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 + dist (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a) + dist (y.convex_measure_le_lem_8 a) y :=
        dist_triangle4 _ _ _ _
    _ ≤ 2 * 1 + |(y.convex_measure_le_lem_8 a).integrable_integral_eq_of_tendsto_lem| + dist y (y.convex_measure_le_lem_8 a) := by
        rw [dist_comm (y.convex_measure_le_lem_8 a) y]
        gcongr
    _ ≤ 4 * e + 2 * A / T ^ 200 + 4 := by
        have : 2 * A / T ^ 200 = 2 * (A / T ^ 200) := by ring
        rw [this]
        linarith [h_eq_hyp_8354, h_step_hyp_26082]

end CombinatoricsGraphNs232

end AnalyticZeroFree
