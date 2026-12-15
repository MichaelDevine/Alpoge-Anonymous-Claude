module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004Part2
import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticMatrix
import Proofs.CoreArithmetic.CoreArithmeticNs1520MatrixEq2176Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs604

theorem tendsto_exists_of_convex_lem_2 {g : ℝ → ℝ} {B : ℝ} (hg : ConvexOn ℝ (Set.Ioc 0 1) g)
    (hB : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x ∧ g x ≤ B) : ∃ L, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  have h1 := hB 1 ⟨one_pos, le_rfl⟩
  have hB0 : 0 ≤ B := h1.1.trans h1.2
  have hA : AntitoneOn (fun x => g x - 2 * B * x) (Set.Ioo 0 (1 / 2)) := by
    intro x hx y hy hxy
    show g y - 2 * B * y ≤ g x - 2 * B * x
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    have hs := hg.slope_mono_adjacent ⟨hx.1, by linarith [hx.2]⟩ ⟨one_pos, le_rfl⟩ hlt
      (by linarith [hy.2])
    rw [div_le_div_iff₀ (by linarith) (by linarith [hy.2])] at hs
    have hy' := hB y ⟨hy.1, by linarith [hy.2]⟩
    by_contra hc
    have hd : 0 < g y - g x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - y by linarith [hy.2]) hd.le,
      mul_le_mul_of_nonneg_right (show g 1 - g y ≤ B by linarith) (sub_nonneg.2 hlt.le)]
  refine ⟨_, ((hA.tendsto_nhdsWithin_Ioo_right ⟨1 / 4, by norm_num, by norm_num⟩ ⟨B, ?_⟩).add
    ((tendsto_id.const_mul (2 * B)).mono_left nhdsWithin_le_nhds)).congr fun x => by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  nlinarith [hB x ⟨hx.1, by linarith [hx.2]⟩, mul_nonneg hB0 hx.1.le]

variable {A ι κ : Type} [Fintype A] [Fintype ι] [Fintype κ] (F : Flat)
  (b : κ → TensorLiouvilleTellNs A) (β : κ → ℝ) (a : ι → TensorLiouvilleTellNs A) (α : ι → ℝ) (m : Matrix κ ι ℚ)

def convexMeasureDef_234 (η : ℝ) : CoreArithmeticNs3752 :=
  poly_exists_lem_16 1 (fun k => ((b k).tensorLiouvilleDef_6 η).up (-β k)) (fun i => ((a i).tensorLiouvilleDef_6 η).up (α i)) m

def IsConvexMeasureEqPred168 (η : ℝ) : (poly_exists_lem_16 1 b a m).V → EuclideanPlaneR2 := (convexMeasureDef_234 b β a α m η).y

def IsConvexMeasureEqPred130 (η : ℝ) : ∀ v, (poly_exists_lem_16 1 b a m).X v → ℝ := (convexMeasureDef_234 b β a α m η).wt

theorem convex_measure_eq_lem_272 (η : ℝ) :
    convexMeasureDef_234 b β a α m η =
      (poly_exists_lem_16 1 b a m).core_arithmetic_mem_lem_676 (IsConvexMeasureEqPred168 b β a α m η) (IsConvexMeasureEqPred130 b β a α m η) (poly_exists_lem_16 1 b a m).polynomial_rings_lt_lem_158 := rfl

theorem convex_measure_eq_lem_4026 (x y θ : ℝ) :
    IsConvexMeasureEqPred168 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • IsConvexMeasureEqPred168 b β a α m x + θ • IsConvexMeasureEqPred168 b β a α m y := by
  funext v
  change IsConvexMeasureEqPred168 b β a α m _ v = (1 - θ) • IsConvexMeasureEqPred168 b β a α m x v + θ • IsConvexMeasureEqPred168 b β a α m y v
  rcases v with (_ | _) | (_ | _) <;>
    simp only [IsConvexMeasureEqPred168, convexMeasureDef_234, poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.tensorLiouvilleDef_6, Option.elim,
      Pi.add_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr] <;> module

theorem convex_measure_eq_lem_596 (x y θ : ℝ) :
    IsConvexMeasureEqPred130 b β a α m ((1 - θ) * x + θ * y) = (1 - θ) • IsConvexMeasureEqPred130 b β a α m x + θ • IsConvexMeasureEqPred130 b β a α m y := by
  funext v o
  change IsConvexMeasureEqPred130 b β a α m _ v o = (1 - θ) * IsConvexMeasureEqPred130 b β a α m x v o + θ * IsConvexMeasureEqPred130 b β a α m y v o
  rcases v with (_ | _) | (_ | _) <;> (try cases o) <;>
    simp only [IsConvexMeasureEqPred130, convexMeasureDef_234, poly_exists_lem_16, core_arithmetic_eq_of_matrix_zmod_lem, CoreArithmeticNs3752.up, TensorLiouvilleTellNs.core_arithmetic_eq_lem_17920, TensorLiouvilleTellNs.up, TensorLiouvilleTellNs.tensorLiouvilleDef_6, Option.elim,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem convex_measure_le_lem_1536 (x y : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (convexMeasureDef_234 b β a α m ((1 - θ) * x + θ * y)).ex F 1 ≤
      (1 - θ) * (convexMeasureDef_234 b β a α m x).ex F 1 + θ * (convexMeasureDef_234 b β a α m y).ex F 1 := by
  have h := CoreArithmeticNs3752.combinatorics_graph_le_lem_906 F (poly_exists_lem_16 1 b a m) (IsConvexMeasureEqPred168 b β a α m x) (IsConvexMeasureEqPred168 b β a α m y)
    (IsConvexMeasureEqPred130 b β a α m x) (IsConvexMeasureEqPred130 b β a α m y) (poly_exists_lem_16 1 b a m).polynomial_rings_lt_lem_158 (poly_exists_lem_16 1 b a m).polynomial_rings_lt_lem_158 hθ one_pos
  rw [← convex_measure_eq_lem_4026, ← convex_measure_eq_lem_596, ← add_mul, sub_add_cancel, one_mul] at h
  exact h.trans (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hθ.2) hθ.1 (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..)
    (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (sub_add_cancel 1 θ))

theorem convex_measure_eq_lem_3172 (hF : F.WittSubspaceNs908) {s : ℝ} (hs : 0 < s) (δ : ℝ) :
    (poly_exists_lem_16 s (fun k => ((b k).tensorLiouvilleDef_6 δ).up (-(s * β k)))
      (fun i => ((a i).tensorLiouvilleDef_6 δ).up (s * α i)) m).ex F s =
      (convexMeasureDef_234 b β a α m (δ / s)).ex F 1 := by
  have h := tensor_liouville_eq_of_matrix_lem_44 F hF hs 1 1 (fun k => ((b k).tensorLiouvilleDef_6 (δ / s)).up (-β k))
    (fun i => ((a i).tensorLiouvilleDef_6 (δ / s)).up (α i)) m
  simp only [CoreArithmeticNs1520.core_arithmetic_eq_lem_13962, CoreArithmeticNs1520.core_arithmetic_eq_lem_11424, mul_div_cancel₀ _ hs.ne', mul_one, mul_neg] at h
  exact h

theorem exp_sum_le_lem_42 {η R B : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) (hR : 0 ≤ R) (hb : ∀ k, (b k).sum_mem_of_ideal_lem_10 ≤ R)
    (ha : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R) (hB : ∀ k i, (mvpoly_poly_eq_lem_28 1 ((b k).tensorLiouvilleDef_6 η) ((a i).tensorLiouvilleDef_6 η)).ex F 1 ≤ B) :
    (convexMeasureDef_234 b β a α m η).ex F 1 ≤
      (∑ k, ∑ i, Real.exp ((α i + -β k) / (1 + 4 * R)) * B ^ (1 / (1 + 4 * R))) ^ (1 + 4 * R) := by
  have hG : 0 < 1 + 4 * R := by positivity
  rw [CoreArithmeticNs3752.exp_eq_zero_lem_2 F hG one_pos, div_one]
  refine Real.rpow_le_rpow (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) ((sum_le_of_matrix_lem_16 F zero_le_one
    (fun k => ((b k).tensorLiouvilleDef_6 η).up (-β k)) (fun i => ((a i).tensorLiouvilleDef_6 η).up (α i)) m
    (fun k => (TensorLiouvilleTellNs.tensor_liouville_eq_lem_278 _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (TensorLiouvilleTellNs.norm_le_lem_1004 _) hη.2).trans (hb k)))
    (fun i => (TensorLiouvilleTellNs.tensor_liouville_eq_lem_278 _ hη.1.le).trans_le
      ((mul_le_of_le_one_left (TensorLiouvilleTellNs.norm_le_lem_1004 _) hη.2).trans (ha i)))
    hR le_rfl hG).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)) hG.le
  rw [← tensor_liouville_eq_lem_484, exp_eq_of_matrix_lem_16, tensor_liouville_eq_lem_484, CoreArithmeticNs3752.exp_eq_zero_lem_2 F one_pos hG]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (hB k i) (by positivity))
    (Real.exp_pos _).le

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs604
