module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureCoprime
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs512
public import Proofs.TensorLiouville.MatrixLinearNs370UltraSumLe942
import Proofs.CoreArithmetic.CoreArithmeticNs298CoreArithmeticNe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

theorem ConvexMeasureNs906.core_arithmetic_eq_lem_10490 (S : ConvexMeasureNs906 M) {m : ℕ} (hS : S.toCoreArithmeticNs506.ConvexMeasureCalculusNs m) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → CoreArithmeticNs2402 M) (hy : ∀ v ∈ C, ∀ a, S.CoreArithmeticNs50 ((y (linear_recurrence_le_lem p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s) =
      zmodZmodDef_106 C ω • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s) :=
  CoreArithmeticNs298.core_arithmetic_eq_lem_10490 p hS C hy hw s

omit [IsAlgClosed K] in
private theorem tendsto_eq_lem_232 {O : ℕ → AbelianHeightsNs22 M} (hO : Tendsto (fun n => ConvexMeasureNs826.matrixLinearDef_900 (O n)) atTop (𝓝 0)) {F : AbelianHeightsNs22 M → ℝ}
    (h₀ : ∀ O, 0 ≤ F O) (h : ∀ {ε : ℝ}, 0 < ε → ∃ δ > 0, ∀ O, ConvexMeasureNs826.matrixLinearDef_900 O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _), fun ε hε => ?_⟩
  obtain ⟨δ, hδ, small⟩ := h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)

theorem ConvexMeasureNs906.convex_measure_eq_of_prime_lem_8 (S : ConvexMeasureNs906 M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → CoreArithmeticNs2402 M) (hy : ∀ v ∈ C, ∀ a, S.CoreArithmeticNs50 ((y (linear_recurrence_le_lem p v)).step a)) (ω : OnePoint (ZMod p) → ℝ≥0)
    (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (linear_recurrence_le_lem p v) = ω v) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v) (linear_recurrence_le_lem p s) =
      zmodZmodDef_106 C ω • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) y (linear_recurrence_le_lem p s) := by
  choose O m schemes_curves_eq_lem_248 short h₁ h₂ using fun n : ℕ => S.convex_measure_exists_lem_116 (Nat.one_div_pos_of_nat (n := n))
  have hO : Tendsto (fun n => ConvexMeasureNs826.matrixLinearDef_900 (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => ConvexMeasureNs826.matrix_le_lem_220 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x, hx⟩ : ∃ x, x = zmodZmodDef_106 C ω • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p (zmodZmodDef_230 C ω s)) := ⟨_, rfl⟩
  have quot : ∀ n, convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p))
      (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (w v • S.mvpoly_poly_weighted_homog_le_lem_2 v) ⊞₂ poly_coeff_mem_lem_8 ⊤ (O n) le_top (y v)) (linear_recurrence_le_lem p s) =
      poly_coeff_mem_lem_8 ⊤ (O n) le_top x ⊞₂ convexMeasureDef_844 p (C.map (linear_recurrence_le_lem p)) (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (y v)) (linear_recurrence_le_lem p s) := fun n => by
    obtain ⟨S', bdd, mvpoly_poly_weighted_homog_le_lem_2, keep⟩ := S.convex_measure_eq_lem_2444 (schemes_curves_eq_lem_248 n) (h₁ n) (h₂ n)
    simp only [hx, tensor_liouville_exists_lem_72, ← mvpoly_poly_weighted_homog_le_lem_2]
    exact S'.core_arithmetic_eq_lem_10490 p bdd C _ (fun v core_arithmetic_eq_lem_15176 a => keep _ (hy v core_arithmetic_eq_lem_15176 a)) ω w hw s
  rw [← hx]
  generalize C.map (linear_recurrence_le_lem (K := K) p) = N, linear_recurrence_le_lem (K := K) p s = t at quot ⊢
  obtain ⟨z, hz⟩ : ∃ z, z = fun v => w v • S.mvpoly_poly_weighted_homog_le_lem_2 v ⊞₂ y v := ⟨_, rfl⟩
  rw [← hz]
  have e₀ := tendsto_eq_lem_232 hO (F := fun O => dist (convexMeasureDef_844 p N z t) (x ⊞₂ convexMeasureDef_844 p N y t) -
    dist (poly_coeff_mem_lem_8 ⊤ O le_top (convexMeasureDef_844 p N z t)) (poly_coeff_mem_lem_8 ⊤ O le_top (x ⊞₂ convexMeasureDef_844 p N y t)))
    (fun O => sub_nonneg.2 (tensor_liouville_le_lem_182 _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using tensor_liouville_le_lem_140 _ _ hε
  have e₁ := tendsto_eq_lem_232 hO (fun _ => dist_nonneg) (tensor_liouville_le_lem_218 p N z t)
  have e₂ := tendsto_finsetSum N fun v _ =>
    tendsto_eq_lem_232 hO (fun _ => dist_nonneg) (tensor_liouville_le_lem_146 (w v • S.mvpoly_poly_weighted_homog_le_lem_2 v) (y v))
  have e₃ := tendsto_eq_lem_232 hO (fun _ => dist_nonneg) (tensor_liouville_le_lem_218 p N y t)
  have e₄ := tendsto_eq_lem_232 hO (fun _ => dist_nonneg) (tensor_liouville_le_lem_146 x (convexMeasureDef_844 p N y t))
  have all := (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero, add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have IsSumZmodLePred8 := sum_eq_zero_lem_60 p N (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (z v))
    (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (w v • S.mvpoly_poly_weighted_homog_le_lem_2 v) ⊞₂ poly_coeff_mem_lem_8 ⊤ (O n) le_top (y v)) t
  have box := CoreArithmeticNs298.core_arithmetic_ne_zero_lem_660 (poly_coeff_mem_lem_8 ⊤ (O n) le_top x) (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (y v)) t)
    (poly_coeff_mem_lem_8 ⊤ (O n) le_top (convexMeasureDef_844 p N y t))
  rw [quot] at IsSumZmodLePred8
  have t₁ := dist_triangle_left (poly_coeff_mem_lem_8 ⊤ (O n) le_top (convexMeasureDef_844 p N z t)) (poly_coeff_mem_lem_8 ⊤ (O n) le_top (x ⊞₂ convexMeasureDef_844 p N y t))
    (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (z v)) t)
  have t₂ := dist_triangle_right (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (z v)) t)
    (poly_coeff_mem_lem_8 ⊤ (O n) le_top (x ⊞₂ convexMeasureDef_844 p N y t)) (poly_coeff_mem_lem_8 ⊤ (O n) le_top x ⊞₂ poly_coeff_mem_lem_8 ⊤ (O n) le_top (convexMeasureDef_844 p N y t))
  have t₃ := dist_triangle (convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (z v)) t)
    (poly_coeff_mem_lem_8 ⊤ (O n) le_top x ⊞₂ convexMeasureDef_844 p N (fun v => poly_coeff_mem_lem_8 ⊤ (O n) le_top (y v)) t)
    (poly_coeff_mem_lem_8 ⊤ (O n) le_top x ⊞₂ poly_coeff_mem_lem_8 ⊤ (O n) le_top (convexMeasureDef_844 p N y t))
  subst hz
  linarith
end PlacedTensorLiouville.MatrixLinearNs370
