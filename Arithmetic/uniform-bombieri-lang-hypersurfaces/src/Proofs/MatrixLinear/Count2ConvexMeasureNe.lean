import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs2874

lemma convex_measure_ne_zero_lem_140 {m : ℕ} (ξ : Space2 m) : 0 ≤ matrixNormSumDef ξ :=
  Finset.sum_nonneg fun j _ => by positivity

lemma sum_le_lem_1390 {m : ℕ} (ξ : Space2 m) (i : Fin m) : ‖ξ i‖ ≤ 1 + matrixNormSumDef ξ := by
  have h1 : ‖ξ i‖ ^ 2 ≤ matrixNormSumDef ξ :=
    Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ξ i), sq_nonneg (‖ξ i‖ - 1)]

lemma mvpoly_poly_norm_exists_lem_30 {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) : ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧
    ∀ (ξ ζ : Space2 m) (d : ℝ), 0 ≤ d → d ≤ 1 → (∀ i, ‖ζ i - ξ i‖ ≤ d) →
      ‖MvPolynomial.eval ζ Q‖ ≤ K * (1 + matrixNormSumDef ξ) ^ N ∧
      ‖MvPolynomial.eval ζ Q - MvPolynomial.eval ξ Q‖ ≤ K * (1 + matrixNormSumDef ξ) ^ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖ + 1, 0, by linarith [norm_nonneg a], fun ξ ζ d hd _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, sub_self, norm_zero, pow_zero, mul_one]
    exact ⟨by linarith, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K1, WittSubspaceWeightNs10, hK1, h1⟩ := hp
    obtain ⟨K2, N2, hK2, h2⟩ := hq
    refine ⟨K1 + K2, WittSubspaceWeightNs10 + N2, by linarith, fun ξ ζ d hd core_arithmetic_eq_lem_3242 hζ => ?_⟩
    obtain ⟨a1, mvpoly_poly_eq_lem_1986⟩ := h1 ξ ζ d hd core_arithmetic_eq_lem_3242 hζ
    obtain ⟨a2, polynomial_rings_eq_lem_4406⟩ := h2 ξ ζ d hd core_arithmetic_eq_lem_3242 hζ
    have ht : 1 ≤ 1 + matrixNormSumDef ξ := by linarith [convex_measure_ne_zero_lem_140 ξ]
    have e1 : (1 + matrixNormSumDef ξ) ^ WittSubspaceWeightNs10 ≤ (1 + matrixNormSumDef ξ) ^ (WittSubspaceWeightNs10 + N2) := pow_le_pow_right₀ ht (by omega)
    have e2 : (1 + matrixNormSumDef ξ) ^ N2 ≤ (1 + matrixNormSumDef ξ) ^ (WittSubspaceWeightNs10 + N2) := pow_le_pow_right₀ ht (by omega)
    have n1 : 0 ≤ (1 + matrixNormSumDef ξ) ^ WittSubspaceWeightNs10 := by positivity
    have polynomial_rings_not_lem_24 : 0 ≤ (1 + matrixNormSumDef ξ) ^ N2 := by positivity
    simp only [map_add]
    constructor
    · calc _ ≤ ‖MvPolynomial.eval ζ p‖ + ‖MvPolynomial.eval ζ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + matrixNormSumDef ξ) ^ (WittSubspaceWeightNs10 + N2) + K2 * (1 + matrixNormSumDef ξ) ^ (WittSubspaceWeightNs10 + N2) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
        _ = _ := by ring
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) +
            (MvPolynomial.eval ζ q - MvPolynomial.eval ξ q)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ +
            ‖MvPolynomial.eval ζ q - MvPolynomial.eval ξ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + matrixNormSumDef ξ) ^ (WittSubspaceWeightNs10 + N2) * d + K2 * (1 + matrixNormSumDef ξ) ^ (WittSubspaceWeightNs10 + N2) * d := by
          gcongr
          · exact mvpoly_poly_eq_lem_1986.trans (by gcongr)
          · exact polynomial_rings_eq_lem_4406.trans (by gcongr)
        _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨K1, WittSubspaceWeightNs10, hK1, h1⟩ := hp
    refine ⟨3 * K1, WittSubspaceWeightNs10 + 1, by linarith, fun ξ ζ d hd core_arithmetic_eq_lem_3242 hζ => ?_⟩
    obtain ⟨a1, mvpoly_poly_eq_lem_1986⟩ := h1 ξ ζ d hd core_arithmetic_eq_lem_3242 hζ
    obtain ⟨a0, -⟩ := h1 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)
    have ht : 1 ≤ 1 + matrixNormSumDef ξ := by linarith [convex_measure_ne_zero_lem_140 ξ]
    have hi : ‖ζ i‖ ≤ 2 * (1 + matrixNormSumDef ξ) := by
      have := norm_sub_norm_le (ζ i) (ξ i)
      linarith [sum_le_lem_1390 ξ i, hζ i]
    have hu : 0 ≤ (1 + matrixNormSumDef ξ) ^ WittSubspaceWeightNs10 := by positivity
    simp only [map_mul, MvPolynomial.eval_X, pow_succ]
    constructor
    · rw [norm_mul]
      calc _ ≤ (K1 * (1 + matrixNormSumDef ξ) ^ WittSubspaceWeightNs10) * (2 * (1 + matrixNormSumDef ξ)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + matrixNormSumDef ξ) ^ WittSubspaceWeightNs10 * (1 + matrixNormSumDef ξ) := by positivity
          nlinarith
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) * ζ i +
            MvPolynomial.eval ξ p * (ζ i - ξ i)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ * ‖ζ i‖ +
            ‖MvPolynomial.eval ξ p‖ * ‖ζ i - ξ i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        _ ≤ (K1 * (1 + matrixNormSumDef ξ) ^ WittSubspaceWeightNs10 * d) * (2 * (1 + matrixNormSumDef ξ)) +
            (K1 * (1 + matrixNormSumDef ξ) ^ WittSubspaceWeightNs10) * d := by
          gcongr
          exact hζ i
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + matrixNormSumDef ξ) ^ WittSubspaceWeightNs10 * d := by positivity
          nlinarith

def shift {n : ℕ} (ξ : Space2 (n + 1)) (w : ℂ) : Space2 (n + 1) := ξ + w • Pi.single 0 1

lemma matrix_linear_eq_lem_2604 {n : ℕ} (ξ : Space2 (n + 1)) (w : ℂ) : shift ξ w 0 = ξ 0 + w := by
  simp [shift]

lemma matrix_linear_eq_of_submodule_lem_122 {n : ℕ} (ξ : Space2 (n + 1)) (w : ℂ) (j : Fin n) : shift ξ w j.succ = ξ j.succ := by
  simp [shift, Fin.succ_ne_zero]

lemma norm_eq_lem_136 {n : ℕ} (ξ : Space2 (n + 1)) : shift ξ 0 = ξ := by
  simp [shift]

lemma diff_norm_eq_lem_2 {n : ℕ} (ξ : Space2 (n + 1)) (w : ℂ) : ‖shift ξ w - ξ‖ = ‖w‖ := by
  simp [shift, norm_smul, Pi.norm_single]

lemma diff_norm_le_lem_2 {n : ℕ} (ξ : Space2 (n + 1)) : Differentiable ℂ (shift ξ) :=
  (differentiable_id.smul_const _).const_add ξ

lemma matrix_linear_le_of_norm_lem_4 {n : ℕ} (ξ : Space2 (n + 1)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 + matrixNormSumDef (shift ξ w) ≤ 3 * (1 + matrixNormSumDef ξ) := by
  unfold matrixNormSumDef
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [matrix_linear_eq_lem_2604, matrix_linear_eq_of_submodule_lem_122]
  have hs : 0 ≤ ∑ j : Fin n, ‖ξ j.succ‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have h1 := norm_add_le (ξ 0) w
  have h2 : ‖ξ 0 + w‖ ^ 2 ≤ 2 * ‖ξ 0‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg (ξ 0 + w), norm_nonneg (ξ 0), norm_nonneg w, sq_nonneg (‖ξ 0‖ - ‖w‖)]
  nlinarith

def mvpolyPolyLogDef_2 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (x : X) : ℝ :=
  Real.log (Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem (fun (_ : Fin 1) (y : X) => MvPolynomial.eval (U.p y) U.Δ) x)

lemma mvpoly_poly_log_eq_lem_8 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (x : X) :
    mvpolyPolyLogDef_2 U x = 2 * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  simp only [mvpolyPolyLogDef_2, Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, Finset.univ_unique, Finset.sum_singleton,
    Real.log_pow]
  push_cast
  ring

lemma matrix_linear_prop_of_mvpoly_poly_lem_506 {X : Type} [TopologicalSpace X] {n : ℕ} (U : MatrixLinearNs626 X n) (hU : U.IsMvpolyPolyAbsNeZeroPred2)
    (hQ : U.MatrixLinearNs1264 fun x => MvPolynomial.eval (U.p x) U.Δ) : U.MatrixLinearNs220 (mvpolyPolyLogDef_2 U) := by
  refine ⟨1, fun _ y => MvPolynomial.eval (U.p y) U.Δ, fun _ => hQ, fun x hx => ⟨?_, rfl⟩⟩
  simp only [Arithmetic2.MilnorWood.cont_measurable_norm_eq_lem, matrixNormSumDef, Finset.univ_unique, Finset.sum_singleton]
  exact pow_pos (norm_pos_iff.2 (hU.2.1 x hx)) 2

end MatrixLinearNs2874

theorem MatrixLinearNs2874 : IsMatrixLinearEqPred298 := by
  intro L n X _ U φ hU hφ
  obtain ⟨E, c, hE⟩ := L.pointwise (n + 1) X U Unit (fun _ => φ) hU (fun _ => hφ)
  have h_surj_hyp_32 : φ ∈ Submodule.span ℝ (range fun _ : Unit => φ) := Submodule.subset_span ⟨(), rfl⟩
  obtain ⟨hQ, -, -, -, -, -, hα, -, hT⟩ := L.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU
  obtain ⟨-, A, ArtinGaloisNs674, hA⟩ := hT φ hφ
  obtain ⟨-, -, h_exists_hyp_148, -⟩ := L.deriv_sum_eq_of_analytic_lem (n + 1) X U hU
  obtain ⟨K, N, hK, matrix_linear_eq_of_mvpoly_poly_lem_444⟩ := MatrixLinearNs2874.mvpoly_poly_norm_exists_lem_30 U.Δ
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (U.Δ.totalDegree : ℝ) + 1 := ⟨_, rfl⟩
  have h_le_hyp_900 : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * N + A * K0 + c := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = A + 2 * E + 2 := ⟨_, rfl⟩
  refine ⟨M • U.α + (-Lr / 2) • MatrixLinearNs2874.mvpolyPolyLogDef_2 U, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
      (Submodule.smul_mem _ _ (Submodule.subset_span (MatrixLinearNs2874.matrix_linear_prop_of_mvpoly_poly_lem_506 U hU (hQ U.Δ))))
  intro a g hg hg0 hfg
  obtain ⟨-, -, C1, val_fld_5610⟩ := hE φ h_surj_hyp_32 (U.sum_eq_lem_32 a * g) hfg
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (A * K0 + c) * Real.log 3 + (A + 2 * E) * Real.log 2 + ArtinGaloisNs674 +
      2 * Real.log 16 + 2 * Real.log K := ⟨_, rfl⟩
  refine ⟨hg, hg0, max C1 1 * Real.exp K1, fun x hx => ?_⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = U.p x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + matrixNormSumDef ξ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖MvPolynomial.eval ξ U.Δ‖ := ⟨_, rfl⟩
  have h_lt_hyp_178 : 0 < δ := by rw [hδ, hξ]; exact norm_pos_iff.2 (hU.2.1 x hx)
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by rw [ht]; linarith [MatrixLinearNs2874.convex_measure_ne_zero_lem_140 ξ]
  have h_lt_hyp_462 : 0 < t := by linarith
  have h_eq_hyp_1834 : 1 ≤ t ^ N := one_le_pow₀ core_arithmetic_eq_lem_1284
  have h_le_hyp_10266 : δ ≤ K * t ^ N := by
    rw [hδ, ht]; exact (matrix_linear_eq_of_mvpoly_poly_lem_444 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)).1
  obtain ⟨R, hR⟩ : ∃ R, R = δ / (2 * K * t ^ N) := ⟨_, rfl⟩
  have h_lt_hyp_346 : 0 < R := by rw [hR]; positivity
  have h_step_hyp_35234 : R ≤ 1 / 2 := by
    rw [hR, div_le_iff₀ (by positivity)]; nlinarith
  have prop_fld_2140 : ∀ ζ ∈ ball ξ R, δ / 2 ≤ ‖MvPolynomial.eval ζ U.Δ‖ := by
    intro ζ hζ
    have hd : ∀ i, ‖ζ i - ξ i‖ ≤ R := fun i => by
      have := norm_le_pi_norm (ζ - ξ) i
      rw [mem_ball, dist_eq_norm] at hζ
      simp only [Pi.sub_apply] at this
      linarith
    have h1 := (matrix_linear_eq_of_mvpoly_poly_lem_444 ξ ζ R h_lt_hyp_346.le (by linarith) hd).2
    have h_le_hyp_3118 : K * (1 + matrixNormSumDef ξ) ^ N * R = δ / 2 := by
      rw [hR, ← ht]; field_simp
    have h2 := norm_sub_norm_le (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    have h3 := norm_sub_rev (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    rw [← hδ] at h2
    linarith
  obtain ⟨σ, hσ, hbij⟩ := h_exists_hyp_148 (ball ξ R) isOpen_ball (convex_ball ξ R)
    (fun ζ hζ => norm_pos_iff.1 (by linarith [prop_fld_2140 ζ hζ]))
  have hxf : x ∈ U.abs_le_lem_6 ξ := ⟨hx, hξ.symm⟩
  obtain ⟨i, -, hi⟩ := (hbij ξ (mem_ball_self h_lt_hyp_346)).surjOn hxf
  have hs := hσ i
  have hgd : DifferentiableOn ℂ (g ∘ σ i) (ball ξ R) := hg _ _ hs
  have hmaps : ∀ w : ℂ, ‖w‖ < R → MatrixLinearNs2874.shift ξ w ∈ ball ξ R := fun w hw => by
    rw [mem_ball, dist_eq_norm, MatrixLinearNs2874.diff_norm_eq_lem_2]; exact hw
  have hdiff : DifferentiableOn ℂ (fun w => g (σ i (MatrixLinearNs2874.shift ξ w))) (ball 0 R) := by
    refine hgd.comp (MatrixLinearNs2874.diff_norm_le_lem_2 ξ).differentiableOn ?_
    intro w hw; exact hmaps w (by simpa using hw)
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = a 0 + ∑ j : Fin n, a j.succ * ξ j.succ - ξ 0 := ⟨_, rfl⟩
  obtain ⟨ρ, h_lt_hyp_184, h_le_hyp_13792, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ w : ℂ, ‖w‖ = ρ → R / 8 ≤ ‖w - cc‖ := by
    by_cases hc : ‖cc‖ ≤ 3 * R / 8
    · refine ⟨R / 2, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le w cc; linarith
    · refine ⟨R / 4, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le cc w; rw [norm_sub_rev] at this; linarith
  obtain ⟨h_step_hyp_58256, h_step_hyp_34876⟩ : ∃ h_step_hyp_58256 : ℝ, h_step_hyp_58256 = M * Real.log t - Lr * Real.log δ := ⟨_, rfl⟩
  have h_step_hyp_16512 : 0 < max C1 1 * Real.exp (K1 + h_step_hyp_58256) :=
    mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _)
  have h_step_hyp_52550 : ∀ w : ℂ, ‖w‖ = ρ →
      ‖g (σ i (MatrixLinearNs2874.shift ξ w))‖ ^ 2 ≤ max C1 1 * Real.exp (K1 + h_step_hyp_58256) := by
    intro w hw
    have h_mem_hyp_3624 : MatrixLinearNs2874.shift ξ w ∈ ball ξ R := hmaps w (by linarith)
    obtain ⟨h_mem_hyp_2760, hpy⟩ := hs.2.2 _ h_mem_hyp_3624
    have sumDef_264 : U.sum_eq_lem_32 a (σ i (MatrixLinearNs2874.shift ξ w)) = w - cc := by
      simp only [MatrixLinearNs626.sum_eq_lem_32, hpy, MatrixLinearNs2874.matrix_linear_eq_lem_2604, MatrixLinearNs2874.matrix_linear_eq_of_submodule_lem_122, hcc]
      ring
    have hDz := prop_fld_2140 _ h_mem_hyp_3624
    have h_step_hyp_10432 : R / 8 ≤ ‖U.sum_eq_lem_32 a (σ i (MatrixLinearNs2874.shift ξ w))‖ := by rw [sumDef_264]; exact hρ w hw
    have h_step_hyp_14290 : U.α (σ i (MatrixLinearNs2874.shift ξ w)) ≤ Real.log 3 + Real.log t := by
      have h3 := MatrixLinearNs2874.matrix_linear_le_of_norm_lem_4 ξ w (by linarith)
      rw [← Real.log_mul (by norm_num) (by linarith)]
      show Real.log (1 + matrixNormSumDef (U.p (σ i (MatrixLinearNs2874.shift ξ w)))) ≤ _
      rw [hpy, ht]
      exact Real.log_le_log
        (by linarith [MatrixLinearNs2874.convex_measure_ne_zero_lem_140 (MatrixLinearNs2874.shift ξ w)]) h3
    have h_step_hyp_10300 := hA _ h_mem_hyp_2760
    simp only at h_step_hyp_10300
    rw [hpy, ← hK0] at h_step_hyp_10300
    have h_eq_hyp_934 := val_fld_5610 _ h_mem_hyp_2760
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, norm_mul, norm_pow,
      hpy] at h_eq_hyp_934
    set CombinatoricsGraphNs140 := ‖MvPolynomial.eval (MatrixLinearNs2874.shift ξ w) U.Δ‖ with h_step_hyp_15462
    set F := ‖U.sum_eq_lem_32 a (σ i (MatrixLinearNs2874.shift ξ w))‖ with h_step_hyp_33128
    set G := ‖g (σ i (MatrixLinearNs2874.shift ξ w))‖ with h_step_hyp_17858
    set h_eq_hyp_824 := U.α (σ i (MatrixLinearNs2874.shift ξ w)) with h_step_hyp_36084
    set h_step_hyp_25554 := φ (σ i (MatrixLinearNs2874.shift ξ w)) with h_step_hyp_54568
    have val_fld_1682 : Real.log (δ / 2) ≤ Real.log CombinatoricsGraphNs140 := Real.log_le_log (by positivity) hDz
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log (δ / 2) = Real.log δ - Real.log 2 := Real.log_div h_lt_hyp_178.ne' two_ne_zero
    have h_log_le_hyp_540 : Real.log (R / 8) = Real.log δ - Real.log 16 - Real.log K - N * Real.log t := by
      have : R / 8 = δ / (16 * K * t ^ N) := by rw [hR]; field_simp; ring
      rw [this, Real.log_div h_lt_hyp_178.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) h_ideal_norm_ideal_lt_hyp_12.ne', Real.log_pow]
      ring
    have hp1 : (A : ℝ) * (K0 * h_eq_hyp_824) ≤ A * (K0 * (Real.log 3 + Real.log t)) := by gcongr
    have hp2 : (c : ℝ) * h_eq_hyp_824 ≤ c * (Real.log 3 + Real.log t) := by gcongr
    have hp3 : (A : ℝ) * Real.log (δ / 2) ≤ A * Real.log CombinatoricsGraphNs140 := by gcongr
    have key : h_step_hyp_25554 + c * h_eq_hyp_824 ≤ K1 + h_step_hyp_58256 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) := by
      rw [hK1, h_step_hyp_34876, hM, hLr, h_log_le_hyp_540]
      rw [polynomial_rings_mem_of_mvpoly_poly_lem_170] at hp3 ⊢
      nlinarith
    have e1 : Real.exp (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) =
        (δ / 2) ^ (2 * E) * (R / 8) ^ 2 := by
      rw [Real.exp_add,
        show (2 : ℝ) * E * Real.log (δ / 2) = ((2 * E : ℕ) : ℝ) * Real.log (δ / 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log (R / 8) = ((2 : ℕ) : ℝ) * Real.log (R / 8) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (δ / 2) ^ (2 * E) * (R / 8) ^ 2 ≤ CombinatoricsGraphNs140 ^ (2 * E) * F ^ 2 := by gcongr
    have matrix_linear_eq_lem_9940 : C1 * Real.exp (h_step_hyp_25554 + c * h_eq_hyp_824) ≤
        max C1 1 * Real.exp (K1 + h_step_hyp_58256 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 key) (Real.exp_pos _).le
        (lt_max_of_lt_right one_pos).le
    rw [Real.exp_add (K1 + h_step_hyp_58256), e1] at matrix_linear_eq_lem_9940
    have hP : 0 < CombinatoricsGraphNs140 ^ (2 * E) * F ^ 2 := by
      have : 0 < F := by linarith
      have : 0 < CombinatoricsGraphNs140 := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hP
    calc G ^ 2 * (CombinatoricsGraphNs140 ^ (2 * E) * F ^ 2) = (CombinatoricsGraphNs140 ^ E * (F * G)) ^ 2 := by ring
      _ ≤ C1 * Real.exp (h_step_hyp_25554 + c * h_eq_hyp_824) := h_eq_hyp_934
      _ ≤ _ := matrix_linear_eq_lem_9940
      _ ≤ max C1 1 * Real.exp (K1 + h_step_hyp_58256) * (CombinatoricsGraphNs140 ^ (2 * E) * F ^ 2) := by
        rw [mul_assoc]; gcongr
  have h_lt_hyp_894 : ρ ≠ 0 := h_lt_hyp_184.ne'
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => g (σ i (MatrixLinearNs2874.shift ξ w)))
    (U := ball (0 : ℂ) ρ) isBounded_ball
    (DifferentiableOn.diffContOnCl (hdiff.mono (by
      rw [closure_ball _ h_lt_hyp_894]; exact closedBall_subset_ball h_le_hyp_13792)))
    (C := Real.sqrt (max C1 1 * Real.exp (K1 + h_step_hyp_58256))) (fun z hz => by
      rw [frontier_ball _ h_lt_hyp_894, mem_sphere_zero_iff_norm] at hz
      exact (Real.le_sqrt (norm_nonneg _) h_step_hyp_16512.le).2 (h_step_hyp_52550 z hz))
    (subset_closure (mem_ball_self h_lt_hyp_184))
  simp only [MatrixLinearNs2874.norm_eq_lem_136, hi] at hm
  have hfin := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [Real.sq_sqrt h_step_hyp_16512.le] at hfin
  have hχ : (M • U.α + (-Lr / 2) • MatrixLinearNs2874.mvpolyPolyLogDef_2 U) x = h_step_hyp_58256 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MatrixLinearNs2874.mvpoly_poly_log_eq_lem_8, h_step_hyp_34876, ht, hδ,
      hξ]
    unfold MatrixLinearNs626.α
    ring
  rw [hχ, mul_assoc, ← Real.exp_add]
  exact hfin

end Arithmetic2.MilnorWood.Count2
