module
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs16SitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart10
public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart5

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
variable [Arithmetic2.ConvexMeasureNs16.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
theorem _root_.Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_58 (c : ℕ)
    (h_le_hyp_4588 : 4 * c + 1 ≤ Arithmetic2.ConvexMeasureNs16.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, s.lam ^ c * ackermannBound s ≤ s.convexMeasureDef_126 c := by
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_1010 c (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_42 0 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num))] with s h h0
  clear h_le_hyp_4588
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3576 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureNs16.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureNs16.val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, CombinatoricsGraphNs s n C₀ p.1 := by
  filter_upwards [Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_42 10 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_10 (n + 1) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_4334 n),
    Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3816 1 2 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_58 3 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_46 16 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_2348 n (by omega : 1 ≤ C₀),
    Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3816 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_866 n C₀) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureNs16.convex_measure_eventually_lem_10 ((n + 4) * C₀ + 21) (Arithmetic2.ConvexMeasureNs16.convex_measure_le_lem_3858 n C₀)]
    with s matrix_eq_zero_lem_168 ⟨ht, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ hn hsq hκ h_norm_lt_hyp_22 ⟨_, h_step_hyp_62018, hbase⟩ diff_on_diff_exists_lem_8 hc p
  set b : ℝ := (s.ArtinGaloisStruct12 n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have h_step_hyp_44514 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    h_step_hyp_44514.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have log_height_finrank_log_le_lem_8 : ∀ k, (s.matrix_linear_le_lem_4 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.matrix_linear_le_lem_4, hb]
  have h_le_hyp_774 : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨matrix_eq_zero_lem_168, ht, hn, core_arithmetic_prop_lem_1342, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.convexMeasureDef_126 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * ackermannBound s ≤ s.lam * s.lam ^ 2 * ackermannBound s := by gcongr; exact sqrt_le_lem_72 s
      _ = s.lam ^ 3 * ackermannBound s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.matrix_linear_le_lem_4 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [log_height_finrank_log_le_lem_8]; positivity) (by rw [log_height_finrank_log_le_lem_8, pow_succ]; nlinarith [h_le_hyp_774 k])
      _ = (k + 1) * s.CoreArithmeticNs2686 n C₀ := by rw [Real.log_pow, Sc.CoreArithmeticNs2686]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.CoreArithmeticNs2686 n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [log_height_finrank_log_le_lem_8, log_height_finrank_log_le_lem_8, pow_succ b]
    nlinarith [h_le_hyp_774 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h_le_hyp_774 k))]
  · rw [log_height_finrank_log_le_lem_8, pow_succ b]
    nlinarith [h_le_hyp_774 k]
namespace CombinatoricsGraphNs
variable {s : Sc} {n C₀ p : ℕ} (h : CombinatoricsGraphNs s n C₀ p)
include h
end CombinatoricsGraphNs
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
