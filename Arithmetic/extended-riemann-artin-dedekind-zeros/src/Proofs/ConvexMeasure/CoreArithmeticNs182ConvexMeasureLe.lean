module

public import Proofs.CoreArithmetic.CoreArithmeticNs182CoreArithmeticLt
public import Proofs.MatrixLinear.CoreArithmeticNs908MatrixLinearEqPart2
public import Proofs.MatrixLinear.CoreArithmeticNs908MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1916ConvexMeasureIff

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 MeasureTheory

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1538

theorem convex_measure_le_lem_3654 {L : Type*} [CoreArithmeticExtendNs4 L] {S Y Z : L} (hS : S ≤ Y) :
    val S - val (S ⊓ Z) ≤ ConvexMeasureNs2062.convexMeasureDef_34 Z Y := by
  have m := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S Z
  have h1 : val (S ⊔ Z) ≤ val (Z ⊔ Y) := ConvexMeasureNs2062.strict.monotone (sup_le (le_sup_right.trans' hS) le_sup_left)
  have h2 : val (Z ⊓ Y) ≤ val Z := ConvexMeasureNs2062.strict.monotone inf_le_left
  unfold ConvexMeasureNs2062.convexMeasureDef_34
  linarith

theorem convex_measure_eq_lem_2702 {m n : ℕ} {a : ℝ} (hm : a ∈ Set.Ioc ((m : ℝ) - 1) m) (hn : a ∈ Set.Ioc ((n : ℝ) - 1) n) :
    m = n := by
  have h1 : ⌈a⌉ = (m : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hm.1], by push_cast; exact hm.2⟩
  have h2 : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [hn.1], by push_cast; exact hn.2⟩
  exact_mod_cast h1.symm.trans h2

end ConvexMeasureNs1538

open ConvexMeasureNs1538 CoreArithmeticNs908 in
theorem convex_measure_le_of_matrix_det_lem_4 (hM : M.mass_2 = 1) (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b)
    (htop : ∀ x ≤ -κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊤)
    (hbot : ∀ x > κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊥) {z : M.F} (hz : ConvexMeasureNs836 z MatrixLinearNs1918) {q : ℕ} (hq : 2 * MatrixLinearNs1918 ≤ q) :
    ((q : ℝ) - (2 * MatrixLinearNs1918 : ℕ)) * matrixDef_506 g MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) z ≤
      √(q : ℝ) * dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) := by
  classical
  have h_step_hyp_24042 : ∀ n : ℕ, 2 * MatrixLinearNs1918 ≤ n → n ≤ q →
      matrixDef_506 g MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) z ≤
        ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) := by
    intro n hn hnq
    have h := convex_measure_le_lem_3654 (Z := (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ))
      (core_arithmetic_le_of_matrix_det_lem_6 c hg hκ hb h_step_hyp_29220 hθ h_step_hyp_32730 htop hn hnq)
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920] at h
    have hc := matrix_linear_eq_lem_5808 (M := M) (k := n - 2 * MatrixLinearNs1918) (q := q) (by omega)
      (polyMatrixMatrixDef g MatrixLinearNs1918 b fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) (matrixDef_52 z MatrixLinearNs1918)
    rw [← matrix_linear_eq_lem_314 hz hn hnq] at hc
    unfold matrixDef_506
    linarith
  have hint := FilteredRingGrading.integrable_integral_le_lem_10 (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q)
  have hconst : ∀ n : ℕ, ∀ a ∈ Set.Ioc ((n : ℝ) - 1) n,
      ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step a) =
        ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) := by
    intro n a ha
    have hc : ⌈a⌉ = (n : ℤ) := Int.ceil_eq_iff.2 ⟨by push_cast; linarith [ha.1], by push_cast; exact ha.2⟩
    rw [matrix_linear_eq_lem_8556 hz q a, core_arithmetic_eq_of_matrix_det_lem c hg hκ b MatrixLinearNs1918 θ q a, hc, Int.cast_natCast]
  have h_step_hyp_22144 : ∀ n : ℕ, ∫ a in Set.Ioc ((n : ℝ) - 1) n,
      ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step a) =
        ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (hconst n), setIntegral_const]
    simp [Measure.real, Real.volume_Ioc]
  have hnn : ∀ a, 0 ≤ ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step a) :=
    fun a => sub_nonneg.2 (ConvexMeasureNs2062.strict.monotone inf_le_sup)
  have hdisj : Set.Pairwise (↑(Finset.Ioc (2 * MatrixLinearNs1918) q) : Set ℕ)
      (Function.onFun Disjoint fun n : ℕ => Set.Ioc ((n : ℝ) - 1) n) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro a ha hb
    exact hmn (convex_measure_eq_lem_2702 ha hb)
  have hsum : ∑ n ∈ Finset.Ioc (2 * MatrixLinearNs1918) q,
      ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) ≤
        ∫ a, ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step a) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step a) := by
    rw [← Finset.sum_congr rfl fun n _ => h_step_hyp_22144 n,
      ← integral_biUnion_finset _ (fun n _ => measurableSet_Ioc) hdisj fun n _ => hint.1.integrableOn]
    exact setIntegral_le_integral hint.1 (ae_of_all _ hnn)
  have hcard : (((Finset.Ioc (2 * MatrixLinearNs1918) q).card : ℕ) : ℝ) = (q : ℝ) - (2 * MatrixLinearNs1918 : ℕ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hq]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((q : ℝ) - (2 * MatrixLinearNs1918 : ℕ)) * matrixDef_506 g MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) z ≤
      ∑ n ∈ Finset.Ioc (2 * MatrixLinearNs1918) q,
        ConvexMeasureNs2062.convexMeasureDef_34 ((convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q).step (n : ℝ)) ((val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q).step (n : ℝ)) := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    exact h_step_hyp_24042 n (by omega) hn.2
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (M.Sub (Fin q)) = q := by
    rw [ConvexMeasureNs826.card_lt_lem_30, hM]
    simp
  calc _ ≤ _ := polynomial_rings_le_of_mvpoly_poly_lem_152
    _ ≤ _ := hsum
    _ ≤ √(PlacedTensorLiouville.mass_2 (M.Sub (Fin q))) * dist (convexMeasureDef_428 (z.convex_measure_eq_lem_126 MatrixLinearNs1918) q) (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) := hint.2
    _ = _ := by rw [h_sum_hyp_258]

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182
