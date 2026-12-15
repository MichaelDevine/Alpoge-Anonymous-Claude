module

public import Proofs.ConvexMeasure.MatrixLinearNs370SumEq2062
import Proofs.CombinatoricsGraph.MatrixLinearNs370SumMemZmod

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
  rw [← convex_measure_eq_lem_5206 p N z s γ, convex_measure_le_lem_3820 p N w s (γ • s), hN]
  refine congrArg norm_integral_eq_of_measurable_lem (convex_measure_eq_zero_lem_892 p N _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ core_arithmetic_eq_lem_15176)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem core_arithmetic_eq_lem_10136 (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (MatrixLinearNs1366 K) w s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (MatrixLinearNs1366 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine core_arithmetic_eq_lem_4666 γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem core_arithmetic_eq_lem_13662 (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (MatrixLinearNs1366 K) w s) = norm_integral_eq_of_measurable_lem (convexMeasureDef_844 p (MatrixLinearNs1366 K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine core_arithmetic_eq_lem_4666 γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end h_step_hyp_48266

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem zmod_eq_lem_472 : linear_recurrence_le_lem 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    linear_recurrence_le_lem 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ linear_recurrence_le_lem (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem zmod_eq_lem_308 : zmodZmodDef_272 2 K = MatrixLinearNs1366 K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [zmodZmodDef_272, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, zmod_eq_lem_472.1, zmod_eq_lem_472.2.1, zmod_eq_lem_472.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem core_arithmetic_eq_of_zmod_lem_132 {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    convexMeasureDef_844 2 (zmodZmodDef_272 2 K) (zmodZmodDef_100 2 y) s = convexMeasureDef_844 2 (MatrixLinearNs1366 K) w s := by
  rw [zmod_eq_lem_308]
  refine convex_measure_eq_zero_lem_892 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨zmod_eq_lem_472 (K := K).1 ▸ sum_mem_of_zmod_lem_28 y _, zmod_eq_lem_472 (K := K).2.1 ▸ sum_mem_of_zmod_lem_28 y _, sum_mem_of_zmod_lem_28 y ∞⟩

theorem core_arithmetic_eq_of_zmod_lem_186 (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    convexMeasureDef_844 2 (zmodZmodDef_272 2 K) (zmodZmodDef_222 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [zmodZmodDef_222, core_arithmetic_eq_of_zmod_lem_132 (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    convex_measure_eq_lem_1262 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), inj_eq_lem_210 2 _ s ne]
  simp

theorem sum_zmod_le_lem_12 (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = convexMeasureDef_844 2 (MatrixLinearNs1366 K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, norm_integral_eq_of_measurable_lem (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, norm_integral_eq_of_measurable_lem (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, norm_integral_eq_of_measurable_lem (z j a) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      convexMeasureDef_844 2 (zmodZmodDef_272 2 K) (zmodZmodDef_100 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, core_arithmetic_eq_of_zmod_lem_132 h₀ h₁ h]
  let c : ConvexMeasureNs20 M := ⟨0, 0, 0, convex_measure_eq_lem_2852 0, ConvexMeasureNs836.mvpoly_poly_eq_lem_20⟩
  have count := CombinatoricsGraphNs350 (p := 2) 0 c z ∞
  simp only [c, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2852, convex_measure_iff_lem_362, ConvexMeasureNs1422.convex_measure_eq_lem_6418 _ _ _ c rfl, convex_measure_eq_lem_6696, convex_measure_ne_lem_92 2 _ _ ∞, core_arithmetic_eq_of_zmod_lem_186,
    zmodDef_70, three] at count
  simpa using count
end Two

end CoreArithmeticContinuityNs
end PlacedTensorLiouville.MatrixLinearNs370
