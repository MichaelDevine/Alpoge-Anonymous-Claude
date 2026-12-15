module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiExpLe656
import Proofs.CoreArithmetic.CoreArithmeticNs1520MatrixEq2176

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs604

theorem tendsto_exists_of_convex_lem_2 {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have hB0 : 0 ≤ B := (hB 1 ⟨one_pos, le_rfl⟩).1.trans (hB 1 ⟨one_pos, le_rfl⟩).2
  have anti : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy1 : y < 1 := by linarith [hy.2]
    have h1 := hg.slope_mono_adjacent ⟨hx.1, (hlt.trans hy1).le⟩ ⟨one_pos, le_rfl⟩ hlt hy1
    have h2 : (g 1 - g y) / (1 - y) ≤ 2 * B := by
      rw [div_le_iff₀ (sub_pos.2 hy1)]
      nlinarith [(hB 1 ⟨one_pos, le_rfl⟩).2, (hB y ⟨hy.1, hy1.le⟩).1, hy.2]
    have h3 := (div_le_iff₀ (sub_pos.2 hlt)).1 (h1.trans h2)
    change g y - 2 * B * y ≤ g x - 2 * B * x
    linarith
  have bdd : BddAbove ((fun x => g x - 2 * B * x) '' Set.Ioo 0 (1 / 2)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := (hB x ⟨hx.1, by linarith [hx.2]⟩).2
    have := mul_nonneg hB0 hx.1.le
    change g x - 2 * B * x ≤ B
    linarith
  have h1 := anti.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 one_half_pos) bdd
  have h2 : Tendsto (fun x : ℝ => 2 * B * x) (𝓝[>] 0) (𝓝 (2 * B * 0)) :=
    (tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds
  exact ⟨_, (h1.add h2).congr fun x => sub_add_cancel _ _⟩

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → TensorLiouvilleTellNs A) (β : κ → ℝ) (a : ι → TensorLiouvilleTellNs A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def convexMeasureDef_234 (η : ℝ) : CoreArithmeticNs3752 := poly_exists_lem_16 1 (fun k => ((b k).tensorLiouvilleDef_6 η).up (-β k)) (fun i => ((a i).tensorLiouvilleDef_6 η).up (α i)) m

def IsConvexMeasureEqPred168 (η : ℝ) : (poly_exists_lem_16 1 b a m).V → EuclideanPlaneR2 := (convexMeasureDef_234 b β a α m η).y

def IsConvexMeasureEqPred130 (η : ℝ) : ∀ v, (poly_exists_lem_16 1 b a m).X v → ℝ := (convexMeasureDef_234 b β a α m η).wt

theorem convex_measure_eq_lem_272 (η : ℝ) :
    convexMeasureDef_234 b β a α m η = (poly_exists_lem_16 1 b a m).core_arithmetic_mem_lem_676 (IsConvexMeasureEqPred168 b β a α m η) (IsConvexMeasureEqPred130 b β a α m η) (poly_exists_lem_16 1 b a m).polynomial_rings_lt_lem_158 := rfl

theorem convex_measure_eq_lem_4026 (x y θ : ℝ) :
    IsConvexMeasureEqPred168 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • IsConvexMeasureEqPred168 b β a α m x + θ • IsConvexMeasureEqPred168 b β a α m y := by
  funext v
  rcases v with (_ | l) | (_ | l)
  · change (0 : EuclideanPlaneR2) + !₂[0, 1] = (1 - θ) • ((0 : EuclideanPlaneR2) + !₂[0, 1]) + θ • ((0 : EuclideanPlaneR2) + !₂[0, 1])
    module
  · change ((1 - θ) * x + θ * y) • (b l.1).d l.2 + !₂[0, 1] =
      (1 - θ) • (x • (b l.1).d l.2 + !₂[0, 1]) + θ • (y • (b l.1).d l.2 + !₂[0, 1])
    module
  · change (0 : EuclideanPlaneR2) = (1 - θ) • (0 : EuclideanPlaneR2) + θ • (0 : EuclideanPlaneR2)
    module
  · change ((1 - θ) * x + θ * y) • (a l.1).d l.2 = (1 - θ) • (x • (a l.1).d l.2) + θ • (y • (a l.1).d l.2)
    module

theorem convex_measure_eq_lem_596 (x y θ : ℝ) :
    IsConvexMeasureEqPred130 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • IsConvexMeasureEqPred130 b β a α m x + θ • IsConvexMeasureEqPred130 b β a α m y := by
  have hw (p q : ℝ) : ((1 - θ) * x + θ * y) * p + q = (1 - θ) * (x * p + q) + θ * (y * p + q) := by ring
  have hw' (p : ℝ) : ((1 - θ) * x + θ * y) * p = (1 - θ) * (x * p) + θ * (y * p) := by ring
  have h0 : (0 : ℝ) = (1 - θ) * 0 + θ * 0 := by ring
  funext v
  rcases v with (_ | l) | (_ | l)
  · exact funext fun k => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _
  · exact funext fun i => hw _ _
  · exact funext fun o => o.rec h0 fun _ => hw' _

theorem convex_measure_le_lem_1536 (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (convexMeasureDef_234 b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (convexMeasureDef_234 b β a α m x).ex F 1 + θ * (convexMeasureDef_234 b β a α m y).ex F 1 := by
  have h := CoreArithmeticNs3752.combinatorics_graph_le_lem_906 F (poly_exists_lem_16 1 b a m) (IsConvexMeasureEqPred168 b β a α m x) (IsConvexMeasureEqPred168 b β a α m y) (IsConvexMeasureEqPred130 b β a α m x)
    (IsConvexMeasureEqPred130 b β a α m y) (poly_exists_lem_16 1 b a m).polynomial_rings_lt_lem_158 (poly_exists_lem_16 1 b a m).polynomial_rings_lt_lem_158 hθ one_pos
  rw [← convex_measure_eq_lem_4026, ← convex_measure_eq_lem_596, ← add_mul, sub_add_cancel, one_mul, ← convex_measure_eq_lem_272, ← convex_measure_eq_lem_272, ← convex_measure_eq_lem_272] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..)
    (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (sub_add_cancel ..))

theorem convex_measure_eq_lem_3172 (hF : F.WittSubspaceNs908) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (poly_exists_lem_16 s (fun k => ((b k).tensorLiouvilleDef_6 δ).up (-(s * β k))) (fun i => ((a i).tensorLiouvilleDef_6 δ).up (s * α i)) m).ex F s =
      (convexMeasureDef_234 b β a α m (δ / s)).ex F 1 := by
  rw [convexMeasureDef_234, ← tensor_liouville_eq_of_matrix_lem_44 F hF hs 1 1]
  simp only [CoreArithmeticNs1520.core_arithmetic_eq_lem_13962, CoreArithmeticNs1520.core_arithmetic_eq_lem_11424, mul_div_cancel₀ δ hs.ne', mul_one, mul_neg]

theorem exp_eq_lem_140 (s G c d : ℝ) (t u : TensorLiouvilleTellNs A) :
    (mvpoly_poly_eq_lem_28 s (t.up d) (u.up c)).ex F G = Real.exp ((c + d) / G) * (mvpoly_poly_eq_lem_28 s t u).ex F G := by
  rw [← tensor_liouville_eq_lem_484, ← tensor_liouville_eq_lem_484, exp_eq_of_matrix_lem_16]

theorem exp_sum_le_lem_42 {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).sum_mem_of_ideal_lem_10 ≤ R)
    (ha : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R) (hB : ∀ k i, (mvpoly_poly_eq_lem_28 1 ((b k).tensorLiouvilleDef_6 η) ((a i).tensorLiouvilleDef_6 η)).ex F 1 ≤ B) :
    (convexMeasureDef_234 b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  have h_integral_hyp_2 (e : TensorLiouvilleTellNs A) (he : e.sum_mem_of_ideal_lem_10 ≤ R) (c : ℝ) : ((e.tensorLiouvilleDef_6 η).up c).sum_mem_of_ideal_lem_10 ≤ R :=
    (e.tensor_liouville_eq_lem_278 hη.1.le).trans_le ((mul_le_of_le_one_left e.norm_le_lem_1004 hη.2).trans he)
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_2 F hG one_pos, div_one]
  refine Real.rpow_le_rpow (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) ?_ hG.le
  refine (sum_le_of_matrix_lem_16 F zero_le_one _ _ m (fun k => h_integral_hyp_2 _ (hb k) _) (fun i => h_integral_hyp_2 _ (ha i) _) hR le_rfl hG).trans
    (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  rw [exp_eq_lem_140, CoreArithmeticNs3752.exp_eq_zero_lem_2 F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (hB k i) (by positivity)) (Real.exp_pos _).le

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs604
