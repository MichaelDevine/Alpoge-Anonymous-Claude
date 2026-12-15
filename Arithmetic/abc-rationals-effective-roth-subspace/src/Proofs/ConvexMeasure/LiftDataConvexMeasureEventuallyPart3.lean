import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.ConvexMeasureBoxNsSitesConvexMeasureSitesPart2
import Proofs.ConvexMeasure.ConvexMeasureNs1908ConvexMeasureLePart3
import Proofs.ConvexMeasure.LiftDataInj48
import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Lift
variable [Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs]
open CoreArithmeticNs3666
section Data
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
variable {hc : Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ}
end Data
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v))
end Exact
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_136 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 7 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num))] with s matrix_eq_zero_lem_168 p
  exact_mod_cast (matrix_eq_zero_lem_168.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.Arithmetic2.ConvexMeasureBoxNs.sum_eventually_lem_10 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic2.ConvexMeasureBoxNs.AbelianHeightsNs314 (C : ℝ)] (h_le_hyp_4588 : 3 * c + 8 ≤ Arithmetic2.ConvexMeasureBoxNs.ConvexMeasureSitesNs.be) : ∃ C' : ℕ, C' = 3 * c + 4 ∧ (∀ᶠ s : Sc in Arithmetic2.ConvexMeasureBoxNs.val_eq_lem_8, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm_integral_eq_of_measurable_lem w ≤ ∑ v, norm_integral_eq_of_measurable_lem (y v) + 6 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.primeDef_126 p.1 w) (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (convexMeasureDef_106 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.primeDef_126 p.1 (y v)) (yb v) + 13) := by
  refine ⟨3 * (c + 1) + 1, by omega, ?_⟩
  filter_upwards [Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_of_log_sum_lem hA h₀ (c + 2) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_54 (by intro _ _; omega)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_136 h₀,
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 18 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_46 (6 + 6 * C) (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1014 C),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_eventually_lem_42 3 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 (by norm_num)),
    Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_288]
    with s fib computable_eq_lem_80 hl h_ne_zero_hyp_908 matrix_eq_zero_lem_168 ⟨_, _, _, anti⟩ y R D hy hR hD
  clear h_le_hyp_4588
  have MatrixLinearNs1918 : 0 ≤ R := (convex_measure_eq_zero_lem_728 _).trans ((hy 0).range.abs_le_lem_2132 A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_le_hyp_14944 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one MatrixLinearNs1918]
  choose z fin IsConvexMeasureLePred64 ht sum_ne_zero_of_abs_lem mean using fun v => (hy v).convex_measure_prop_lem hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ := fun v => convex_measure_iff_lem_166.1 (IsConvexMeasureLePred64 v)
  obtain ⟨range, h_step_hyp_16764, h_step_hyp_29548⟩ := sum_le_lem_1540 int fin
  have PolynomialRingsNs1248 := convex_measure_eq_lem_5570 int fin
  have h_le_hyp_108 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have h_sum_hyp_298 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have h_mem_hyp_104 := sum_le_lem_1320 hA int fin (one_le_pow₀ (by linarith)) h_le_hyp_108
  set E := IsConvexMeasureEqPred144 z ρ int fin
  have h_eq_hyp_8354 : |(E.convex_measure_eq_lem_120 (primeDef (6, 1))).integrable_integral_eq_of_tendsto_lem| ≤ 6 := by
    rw [h_step_hyp_16764]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.matrix_linear_eq_lem_3254 hA (MatrixLinearNs110.witt_subspace_eq_lem_3204 E.toData2 fin (primeDef (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (h_mem_hyp_104.trans (add_le_add h_sum_hyp_298 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass _).trans (h_step_hyp_29548.trans ?_)
    have : ∀ v, norm_integral_eq_of_measurable_lem (z v) ≤ norm_integral_eq_of_measurable_lem (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, sum_ne_zero_of_abs_lem v, show norm_integral_eq_of_measurable_lem (z v) = dist (z v) 0 from rfl,
        show norm_integral_eq_of_measurable_lem (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sum_exists_of_norm_lem_2 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [PolynomialRingsNs1248, show E.H = 3 from rfl]
      push_cast at h_le_hyp_108 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := h_sum_hyp_298.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) matrix_eq_zero_lem_168 3])
    refine (fib E (by rw [PolynomialRingsNs1248]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, h_ne_zero_hyp_1162, e⟩ := convex_measure_eq_of_prime_lem_60 p.1 (computable_eq_lem_80 p) int fin
    have h₁ : dist (A.primeDef_126 p.1 (E.convex_measure_eq_lem_120 (primeDef (6, 1))).matrix_linear_eq_lem_3254) (A.primeDef_126 p.1 (E.convex_measure_eq_lem_120 (primeDef (6, 1)))) ≤ 6 :=
      (convex_measure_le_lem_2554 _ _ _).trans ((abs_le_lem_2408 (L := A.M.Sub Unit) A.mass _).trans_le h_eq_hyp_8354)
    have h₂ := (hp E' red (6, 1) h_ne_zero_hyp_1162).trans (anti (Nat.zero_le _))
    have h₃ := sum_le_lem_792 p.1 (inj_zmod_mem_lem (computable_eq_lem_80 p)) (fun v => A.primeDef_126 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.primeDef_126 p.1 (z v)) (yb v) ≤ 2 + dist (A.primeDef_126 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.primeDef_126 p.1 (y v)) _).trans (by linarith [convex_measure_le_lem_2554 p.1 (z v) (y v), sum_ne_zero_of_abs_lem v])
    rw [e, Sc.convexMeasureDef_126, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end PlacedTensorLiouville.MatrixLinearNs370.Lift
