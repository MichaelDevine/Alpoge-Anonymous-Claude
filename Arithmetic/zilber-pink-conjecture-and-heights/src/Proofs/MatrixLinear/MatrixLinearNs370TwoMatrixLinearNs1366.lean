module
public import Proofs.ConvexMeasure.MatrixLinearNs370SumEq2062Part2
import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMemZmodPart2

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace CoreArithmeticContinuityNs
open CoreArithmeticNs3666 ConvexMeasureNs2026 Classical
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

abbrev MatrixLinearNs1366 (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section h_step_hyp_48266
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem core_arithmetic_eq_lem_4666 (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N w s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p N z s) := by
  have core_arithmetic_eq_lem_15176 : ∀ v ∈ N, w v = z (γ⁻¹ • v) := by
    intro v core_arithmetic_eq_lem_15176
    rw [← hN] at core_arithmetic_eq_lem_15176
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
    rw [inv_smul_smul, h u hu]
  have e := convex_measure_eq_lem_5206 p N z s γ
  rw [hN] at e
  rw [convex_measure_le_lem_3820 p N w s (γ • s), convex_measure_eq_zero_lem_892 p N w _ _ core_arithmetic_eq_lem_15176, e]

variable {z w : OnePoint K → M.F}

theorem core_arithmetic_eq_lem_10136 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (MatrixLinearNs1366 K) w s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (MatrixLinearNs1366 K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧ γ • (∞ : OnePoint K) = ∞ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine core_arithmetic_eq_lem_4666 γ ?_ ?_ s
  · simp only [MatrixLinearNs1366, Finset.image_insert, Finset.image_singleton, h0, h1, hi]
    exact Finset.insert_comm _ _ _
  · intro v core_arithmetic_eq_lem_15176
    simp only [MatrixLinearNs1366, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]

theorem core_arithmetic_eq_lem_13662 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (MatrixLinearNs1366 K) w s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (MatrixLinearNs1366 K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ∞ ∧ γ • (∞ : OnePoint K) = ((1 : K) : OnePoint K) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine core_arithmetic_eq_lem_4666 γ ?_ ?_ s
  · ext v
    simp only [MatrixLinearNs1366, Finset.image_insert, Finset.image_singleton, h0, h1, hi, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · intro v core_arithmetic_eq_lem_15176
    simp only [MatrixLinearNs1366, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]
end h_step_hyp_48266

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem zmod_eq_lem_472 : linear_recurrence_le_lem 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    linear_recurrence_le_lem 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ linear_recurrence_le_lem (K := K) 2 ∞ = ∞ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [linear_recurrence_le_lem]

omit [Infinite K] in
theorem zmod_eq_lem_308 : zmodZmodDef_272 2 K = MatrixLinearNs1366 K := by
  obtain ⟨e0, e1, matrixLinearDef_166⟩ := zmod_eq_lem_472 (K := K)
  ext v
  simp only [zmodZmodDef_272, MatrixLinearNs1366, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using OnePoint.rec with
    | infty => exact Or.inr (Or.inr matrixLinearDef_166)
    | coe a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      exacts [Or.inl e0, Or.inr (Or.inl e1)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, e0⟩, ⟨_, e1⟩, ⟨_, matrixLinearDef_166⟩]

variable [CharP K 2] [PerfectRing K 2]

theorem core_arithmetic_eq_of_zmod_lem_132 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    convexMeasureDef_844 2 (zmodZmodDef_272 2 K) (zmodZmodDef_100 2 y) s = convexMeasureDef_844 2 (MatrixLinearNs1366 K) w s := by
  obtain ⟨e0, e1, matrixLinearDef_166⟩ := zmod_eq_lem_472 (K := K)
  rw [zmod_eq_lem_308]
  refine convex_measure_eq_zero_lem_892 2 _ _ _ s fun v core_arithmetic_eq_lem_15176 => ?_
  simp only [MatrixLinearNs1366, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
  rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
  exacts [by rw [h₀, ← e0, sum_mem_of_zmod_lem_28], by rw [h₁, ← e1, sum_mem_of_zmod_lem_28], by rw [h, ← matrixLinearDef_166, sum_mem_of_zmod_lem_28]]

theorem core_arithmetic_eq_of_zmod_lem_186 (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    convexMeasureDef_844 2 (zmodZmodDef_272 2 K) (zmodZmodDef_222 0 z j) s = z j 0 ⊞₂ z j 1 := by
  obtain ⟨e0, e1, matrixLinearDef_166⟩ := zmod_eq_lem_472 (K := K)
  have convexMeasureDef_462 (t : OnePoint (ZMod 2)) : zmodZmodDef_222 (K := K) 0 z j (linear_recurrence_le_lem 2 t) = t.elim 0 (z j) := sum_mem_of_zmod_lem_28 _ t
  have matrix_linear_le_lem_662 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  rw [zmod_eq_lem_308, convex_measure_eq_lem_1262 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}), inj_eq_lem_210 2 _ s matrix_linear_le_lem_662,
    ← e0, ← e1, convexMeasureDef_462, convexMeasureDef_462]
  · rfl
  · intro v
    simp only [MatrixLinearNs1366, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro v core_arithmetic_eq_lem_15176 hv'
    simp only [MatrixLinearNs1366, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176 hv'
    obtain rfl : v = ∞ := by tauto
    rw [← matrixLinearDef_166, convexMeasureDef_462]
    rfl

theorem sum_zmod_le_lem_12 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = convexMeasureDef_844 2 (MatrixLinearNs1366 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, norm_integral_eq_of_measurable_lem (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (z j a) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have key (y : OnePoint (ZMod 2) → M.F) :
      convexMeasureDef_844 2 (zmodZmodDef_272 2 K) (zmodZmodDef_100 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := by
    obtain ⟨w, h0, h1, hi, hw⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [hw, core_arithmetic_eq_of_zmod_lem_132 h0 h1 hi]
  obtain ⟨c, hc, hc'⟩ : ∃ c : ConvexMeasureNs20 M, c.z = 0 ∧ c.z' = 0 := ⟨⟨0, 0, 0, convex_measure_eq_lem_2852 0, ConvexMeasureNs836.mvpoly_poly_eq_lem_20⟩, rfl, rfl⟩
  have hp := CombinatoricsGraphNs350 0 c z ∞
  simp only [hc, hc', CoreArithmeticNs3666.convex_measure_eq_zero_lem_2] at hp
  have star (j : OnePoint (ZMod 2)) : (submoduleDef 2 (zmodZmodDef_272 2 K) (zmodZmodDef_222 0 z j)).convexMeasureDef_436 0 ∞ c = z j 0 ⊞₂ z j 1 := by
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_6418 (hz := hc), convex_measure_eq_lem_6696, core_arithmetic_eq_of_zmod_lem_186]
  simp only [star, convex_measure_ne_lem_92 _ _ _ ∞, core_arithmetic_eq_of_zmod_lem_186, convex_measure_eq_lem_2852, convex_measure_iff_lem_362] at hp
  rw [key] at hp
  have off (a b : ZMod 2) : norm_integral_eq_of_measurable_lem (convexMeasureDef_844 2 (zmodZmodDef_272 2 K) (zmodDef_70 z a b) ∞) =
      norm_integral_eq_of_measurable_lem (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) := by
    rw [zmodDef_70, key]
    simp
  simp only [off] at hp
  simpa using hp
end Two

end CoreArithmeticContinuityNs
end PlacedTensorLiouville.MatrixLinearNs370
