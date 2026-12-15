module
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSites
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart12
public import Proofs.ConvexMeasure.ConvexMeasureNs506CombinatoricsGraphNsPart5

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
structure _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs (s : Sc) (n C₀ p : ℕ) : Prop where
  combinatorics_graph_le_lem_480 : 10 ≤ s.J
  prop_fld_270 : 2 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)
  inj_le_lem_42 : (n : ℝ) + 1 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)
  convex_measure_le_lem_2478 : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ≤ s.lam
  sq_le : (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 ≤ s.J
  artin_galois_le_lem_42 : 16 * s.lam ^ 2 * ackermannBound s ≤ 1
  log_le_fld_42 : ∀ k ≤ 2 * n + 51, Real.log (s.matrix_linear_le_lem_4 n C₀ k) ≤ s.J
  log_le_fld_20 : Real.log (p ^ n : ℕ) ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2
  ratio : ∀ k, 2 * (s.matrix_linear_le_lem_4 n C₀ k : ℝ) * s.J ^ 5 ≤ s.matrix_linear_le_lem_4 n C₀ (k + 1)
  submodule_le_lem_94 : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.matrix_linear_le_lem_4 n C₀ (k + 1)
  prop_fld_670 : 1 ≤ p
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_58 (c : ℕ)
    (h_le_hyp_4588 : 4 * c + 1 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, s.lam ^ c * ackermannBound s ≤ s.convexMeasureDef_126 c := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1010 c (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 0 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s h h0
  clear h_le_hyp_4588
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3576 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (n : ℝ)] [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs s n C₀ p.1 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 10 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2518,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 (n + 1) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_4334 n),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 1 2 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_58 3 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 16 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_2348 n (by omega : 1 ≤ C₀),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3816 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_866 n C₀) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_10 ((n + 4) * C₀ + 21) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3858 n C₀)]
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
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.CoreArithmeticNs2686 n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ 2 := by nlinarith
  · rw [log_height_finrank_log_le_lem_8, log_height_finrank_log_le_lem_8, pow_succ b]
    nlinarith [h_le_hyp_774 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h_le_hyp_774 k))]
  · rw [log_height_finrank_log_le_lem_8, pow_succ b]
    nlinarith [h_le_hyp_774 k]
namespace CombinatoricsGraphNs
variable {s : Sc} {n C₀ p : ℕ} (h : Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs s n C₀ p)
include h
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.convex_measure_le_lem_854 : 2 ≤ s.J := by linarith [h.combinatorics_graph_le_lem_480]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.tendsto_eventually_lem_46 : 0 < s.lam := by linarith [h.prop_fld_270, h.convex_measure_le_lem_2478]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.convex_measure_le_lem_82 : (s.idealNormIdealDiscrDef_2 : ℝ) = s.lam := Real.coe_toNNReal _ h.tendsto_eventually_lem_46.le
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.log_le_lem_1144 : 0 ≤ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ∧ (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 := by
  have ht : 2 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) := h.prop_fld_270
  exact ⟨by unfold Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.convex_measure_le_lem_3926 : s.lam ≤ convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam ∧ (convexMeasureDef_912 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.log_le_lem_1144
  have := h.tendsto_eventually_lem_46
  rw [convexMeasureDef_912, Real.coe_toNNReal _ (by unfold polynomial_rings_prop_lem_12; positivity), polynomial_rings_prop_lem_12]
  constructor <;> nlinarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.core_arithmetic_le_lem_3084 : absDef_16 (Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred s) ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.log_le_lem_1144
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.convex_measure_le_lem_3906 (r : ℕ) : 1 ≤ (Arithmetic2.ConvexMeasureBoxNs.rho s) r ∧ ((Arithmetic2.ConvexMeasureBoxNs.rho s) r : ℝ) = (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r := by
  have : 1 ≤ (Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s) ^ r := one_le_pow₀ (by linarith [h.prop_fld_270])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.convex_measure_le_lem_1106 {ϱ : ℝ} (h_lt_hyp_82 : ϱ ≤ 2 * s.lam) : 4 * ϱ * ackermannBound s ≤ 1 := by
  have := sqrt_le_lem_72 s
  have h1 : 1 ≤ s.lam := by linarith [h.prop_fld_270, h.convex_measure_le_lem_2478]
  have : ϱ * ackermannBound s ≤ 2 * s.lam ^ 2 * ackermannBound s := by gcongr; nlinarith
  nlinarith [h.artin_galois_le_lem_42, mul_nonneg (sq_nonneg s.lam) (sqrt_le_lem_72 s)]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.log_card_zmod_le_lem_14 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.log_le_fld_20.trans h.sq_le
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.log_card_zmod_le_lem_6 {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.matrix_linear_le_lem_4 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.log_le_fld_42 k hk
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.combinatorics_graph_le_lem_12 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.combinatorics_graph_le_lem_480]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.tendstoCardNcardDef (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have matrix_eq_zero_lem_168 : 0 < s.J := by linarith [h.combinatorics_graph_le_lem_480]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one matrix_eq_zero_lem_168]; exact h.combinatorics_graph_le_lem_480)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.convex_measure_le_lem_4378 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.prop_fld_670) (by omega)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.convex_measure_le_lem_326 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.matrix_linear_le_lem_4 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.combinatorics_graph_le_lem_480]))).trans (h.submodule_le_lem_94 k)
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.CombinatoricsGraphNs.convex_measure_le_lem_3118 (k : ℕ) : (p : ℝ) ^ n / s.matrix_linear_le_lem_4 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.combinatorics_graph_le_lem_12 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.submodule_le_lem_94 k))
  have := h.convex_measure_le_lem_4378
  have : 0 < s.J := by linarith [h.combinatorics_graph_le_lem_480]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end CombinatoricsGraphNs
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506
